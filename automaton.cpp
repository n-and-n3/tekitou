#include <iostream>
#include <map>
#include <string>
#include <vector>
#include <algorithm>
#include <queue>
#include <set>
#include <cassert>
#include <regex>
#include <boost/regex.hpp>
#include <random>

using namespace std;

enum RegType {
    EMPTY,       // φ
    EPSILON,     // ε
    UNIT,        // a, (a+bc), etc.
    UNIT_STAR,   // x*
    TERM,        // ab, a*(b+c)d
    POLYTERM     // ac+b, a(b+c)*+d
};

struct RegExp {
    RegType type;
    string expr;

    RegExp() : type(RegType::EMPTY), expr("") {}
    RegExp(RegType t, const string& s) : type(t), expr(s) {}


    static RegExp Empty() { return RegExp(EMPTY, "φ"); }
    static RegExp Epsilon() { return RegExp(EPSILON, "ε"); }
    static RegExp Unit(const string& s) { return RegExp(UNIT, s); }

    // Kleene star
    RegExp star() const {
        if (type == EMPTY || type == EPSILON) return RegExp(EPSILON, "ε");
        if (type == UNIT) return RegExp(UNIT_STAR, expr + "*");
        if (type == UNIT_STAR) return *this; // idempotent
        return RegExp(UNIT_STAR, "(" + expr + ")*");
    }

    // Concatenation
    RegExp concat(const RegExp& other) const {
        if (type == EMPTY || other.type == EMPTY) return Empty();
        if (type == EPSILON) return other;
        if (other.type == EPSILON) return *this;

        string left = (type == POLYTERM) ? "(" + expr + ")" : expr;
        string right = (other.type == POLYTERM) ? "(" + other.expr + ")" : other.expr;

        return RegExp(TERM, left + right);
    }

    // Union
    RegExp plus(const RegExp& other) const {
        if (type == EMPTY) return other;
        if (other.type == EMPTY) return *this;
        if (expr == other.expr) return *this;

        return RegExp(POLYTERM, expr + "+" + other.expr);
    }

    string str() const { return expr; }
};

struct NFA;

struct DFA {
    vector<string> Q;
    vector<char> S;
    map<pair<string, char>, string> delta;
    string q0;
    vector<string> F;

    void print() const {
        cout << "States: ";
        for (auto& q : Q) cout << q << " ";
        cout << "\nAlphabet: ";
        for (auto c : S) cout << c << " ";
        cout << "\nStart: " << q0;
        cout << "\nAccept: ";
        for (auto& f : F) cout << f << " ";
        cout << "\nTransitions:\n";
        for (auto& d : delta) {
            cout << "  δ(" << d.first.first << ", " << d.first.second << ") = " << d.second << "\n";
        }
        cout << "------------------------\n";
    }


    bool exe(string text) const {
        string q = q0;
        for (char c : text) {
            q = delta.at(make_pair(q, c));
        }
        return find(F.begin(), F.end(), q) != F.end();
    }

    NFA reverse() const;

    DFA cut_unreachable() const {
        vector<string> reachable;
        queue<string> q;
        q.push(q0);
        reachable.push_back(q0);

        while (!q.empty()) {
            string current = q.front();
            q.pop();
            for (char s : S) {
                auto it = delta.find({current, s});
                if (it != delta.end()) {
                    string next = it->second;
                    if (find(reachable.begin(), reachable.end(), next) == reachable.end()) {
                        reachable.push_back(next);
                        q.push(next);
                    }
                }
            }
        }

        map<pair<string, char>, string> delta_;
        for (auto& d : delta) {
            if (find(reachable.begin(), reachable.end(), d.first.first) != reachable.end() &&
                find(reachable.begin(), reachable.end(), d.second) != reachable.end()) {
                delta_[d.first] = d.second;
            }
        }

        vector<string> F_;
        for (const string& f : F) {
            if (find(reachable.begin(), reachable.end(), f) != reachable.end()) {
                F_.push_back(f);
            }
        }

        return DFA{reachable, S, delta_, q0, F_};
    }

    DFA simplify() const {
        DFA trimmed = cut_unreachable();

        vector<vector<string>> P = {trimmed.F};
        vector<string> nonF;
        for (const string& q : trimmed.Q) {
            if (find(trimmed.F.begin(), trimmed.F.end(), q) == trimmed.F.end()) {
                nonF.push_back(q);
            }
        }
        if (!nonF.empty()) P.push_back(nonF);

        bool updated;
        do {
            updated = false;
            vector<vector<string>> newP;
            for (auto& group : P) {
                map<string, vector<string>> buckets;
                for (const string& q : group) {
                    string key = "";
                    for (char s : trimmed.S) {
                        string t = trimmed.delta.count({q, s}) ? trimmed.delta.at({q, s}) : "";
                        for (int i = 0; i < P.size(); ++i) {
                            if (find(P[i].begin(), P[i].end(), t) != P[i].end()) {
                                key += to_string(i) + ",";
                                break;
                            }
                        }
                    }
                    buckets[key].push_back(q);
                }

                for (auto& kv : buckets) {
                    newP.push_back(kv.second);
                }
                if (buckets.size() > 1) updated = true;
            }
            P = newP;
        } while (updated);

        vector<string> Q_;
        vector<string> F_;
        map<pair<string, char>, string> delta_;
        string q0_;
        map<string, string> repr;

        for (auto& group : P) {
            string name = "(";
            for (const string& q : group) name += q + ",";
            name.pop_back(); name += ")";
            Q_.push_back(name);
            for (const string& q : group) repr[q] = name;
            if (find(group.begin(), group.end(), trimmed.q0) != group.end()) q0_ = name;
            for (const string& q : group) {
                if (find(trimmed.F.begin(), trimmed.F.end(), q) != trimmed.F.end()) {
                    F_.push_back(name);
                    break;
                }
            }
        }

        for (auto& group : P) {
            string name = repr[group[0]];
            for (char s : trimmed.S) {
                string next = trimmed.delta.count({group[0], s}) ? trimmed.delta.at({group[0], s}) : "";
                if (!next.empty())
                    delta_[{name, s}] = repr[next];
            }
        }

        return DFA{Q_, trimmed.S, delta_, q0_, F_};
    }

    DFA clone() const {
        map<string, string> rename;
        vector<string> Q_;
        map<pair<string, char>, string> delta_;
        vector<string> F_;
        string q0_;
        
        for (int i = 0; i < Q.size(); ++i) {
            rename[Q[i]] = "q" + to_string(i);
            Q_.push_back(rename[Q[i]]);
        }

        for (auto& d : delta) {
            string from = rename[d.first.first];
            char c = d.first.second;
            string to = rename[d.second];
            delta_[{from, c}] = to;
        }

        q0_ = rename[q0];

        for (const string& f : F) {
            F_.push_back(rename[f]);
        }

        return DFA{Q_, S, delta_, q0_, F_};
    }

    RegExp dfatoreg() const {
        int n = Q.size();
        auto Q_extened = Q;
        Q_extened.push_back("q_inital");
        Q_extened.push_back("q_end");
        map<pair<string,string>,RegExp> table;
        for (string q:Q_extened){
            for (string q_:Q_extened){
                table[{q,q_}] = RegExp::Empty();
            }
        }

        for (string q:Q){
            for (char c:S){
                string q_ = delta.at({q, c});
                    table[{q,q_}] = table[{q,q_}].plus(RegExp::Unit(string(1, c)));
            }
        }

        table[{"q_inital",q0}] = RegExp::Epsilon();


        for (string q:Q){
            if (find(F.begin(), F.end(), q) != F.end()){
              table[{q,"q_end"}] = RegExp::Epsilon();
            }
        }


        auto Q_extened_ = Q_extened;

        for (int i=0;i<n;i++){
            string q_trim = Q.at(i);
            Q_extened_.erase(Q_extened_.begin());
            for (string q1:Q_extened_){
                for (string q2:Q_extened_){
                    if (q_trim != q1 && q2 != q_trim){
                        RegExp x = table[{q1,q_trim}].concat(table[{q_trim,q_trim}].star()).concat(table[{q_trim,q2}]);
                        table[{q1,q2}] = table[{q1,q2}].plus(x);
                    }
                }
            }
            for (string q1:Q_extened_){
                table[{q1,q_trim}] = RegExp::Empty();
            }
            for (string q2:Q_extened_){
                table[{q_trim,q2}] = RegExp::Empty();
            }

            table[{q_trim,q_trim}] = RegExp::Empty();


            
        }

        return table[{"q_inital","q_end"}];

    };

};


struct NFA {
    vector<string> Q;
    vector<char> S;
    map<pair<string, char>, vector<string>> delta;
    vector<string> Q0;
    vector<string> F;

    void print() const {
        cout << "States: ";
        for (auto& q : Q) cout << q << " ";
        cout << "\nAlphabet: ";
        for (auto c : S) cout << c << " ";
        cout << "\nStart: " ;
        for (auto& q0 : Q0) cout << q0 << " ";
        cout << "\nAccept: ";
        for (auto& f : F) cout << f << " ";
        cout << "\nTransitions:\n";
        for (auto& d : delta) {
            cout << "  δ(" << d.first.first << ", " << d.first.second << ") = ";
            for (auto& dto : d.second) cout << dto << ",";
             cout << "\n";
        }
        cout << "------------------------\n";
    }

    bool exe(string text) const {
        vector<string> qs = Q0;
        for (char c : text) {
            vector<string> qs_;
            for (const string& q : qs) {
                auto it = delta.find({q, c});
                if (it != delta.end()) {
                    for (const string& q_ : it->second) {
                        if (find(qs_.begin(), qs_.end(), q_) == qs_.end()) {
                            qs_.push_back(q_);
                        }
                    }
                }
            }
            qs = qs_;
        }
        for (const string& q : qs) {
            if (find(F.begin(), F.end(), q) != F.end()) return true;
        }
        return false;
    }

    DFA NtoD() const {
        vector<string> Q_ = {};
        vector<char> S_ = S;
        vector<string> F_ = {};
        map<pair<string, char>, string> delta_;

        queue<vector<string>> active;
        vector<vector<string>> checked;
        
        vector<string> Q0_copy = Q0;
        sort(Q0_copy.begin(), Q0_copy.end());
        active.push(Q0_copy);
        checked.push_back(Q0_copy);

        while (!active.empty()) {
            vector<string> qs = active.front();
            active.pop();
            for (char c : S) {
                vector<string> qs_;
                for (const string& q : qs) {
                    auto it = delta.find({q, c});
                    if (it != delta.end()) {
                        for (const string& q_ : it->second) {
                            if (find(qs_.begin(), qs_.end(), q_) == qs_.end()) {
                                qs_.push_back(q_);
                            }
                        }
                    }
                }
                sort(qs_.begin(), qs_.end());
                if (find(checked.begin(), checked.end(), qs_) == checked.end()) {
                    active.push(qs_);
                    checked.push_back(qs_);
                }
            }
        }

        string Q_str;
        for (const vector<string>& Q_it : checked) {
            if (!Q_it.empty()) {
                Q_str = "(";
                for (const string& q : Q_it) Q_str += q + ",";
                Q_str.pop_back(); Q_str += ")";
            } else {
                Q_str = "()";
            }
            Q_.push_back(Q_str);

            bool flag = false;
            for (const string& q : Q_it) {
                if (find(F.begin(), F.end(), q) != F.end()) {
                    flag = true; break;
                }
            }
            if (flag) F_.push_back(Q_str);

            for (char c : S) {
                vector<string> qs_;
                for (const string& q : Q_it) {
                    auto it = delta.find({q, c});
                    if (it != delta.end()) {
                        for (const string& q_ : it->second) {
                            if (find(qs_.begin(), qs_.end(), q_) == qs_.end()) {
                                qs_.push_back(q_);
                            }
                        }
                    }
                }
                string Q_str_;
                sort(qs_.begin(), qs_.end());
                if (!qs_.empty()) {
                    Q_str_ = "(";
                    for (const string& q : qs_) Q_str_ += q + ",";
                    Q_str_.pop_back(); Q_str_ += ")";
                } else {
                    Q_str_ = "()";
                }
                delta_[{Q_str, c}] = Q_str_;
            }
        }

        string q0_;
        if (!Q0_copy.empty()) {
            q0_ = "(";
            for (const string& q : Q0_copy) q0_ += q + ",";
            q0_.pop_back(); q0_ += ")";
        } else {
            q0_ = "()";
        }

        return DFA{Q_, S_, delta_, q0_, F_};
    }
};

NFA DFA::reverse() const {
    vector<string> F_ = {q0};
    vector<string> Q0_ = F;
    vector<string> Q_ = Q;
    vector<char> S_ = S;
    map<pair<string, char>, vector<string>> delta_;

    for (char s : S) {
        for (const string& q : Q_) {
            delta_[make_pair(q, s)] = {};
        }
    }

    for (char s : S) {
        for (const string& q : Q_) {
            auto it = delta.find({q, s});
            if (it != delta.end()) {
                delta_[make_pair(it->second, s)].push_back(q);
            }
        }
    }

    return NFA{Q_, S_, delta_, Q0_, F_};
}

struct Mealy {
    vector<string> Q;
    vector<char> S;
    map<pair<string, char>, string> delta;
    vector<char> L;
    map<pair<string, char>, char> lamda;
    string q0;

    string exe(string text) const {
        string q = q0;
        string res;
        for (char c : text) {
            res += lamda.at({q, c});
            q = delta.at({q, c});
        }
        return res;
    }

    string exe_final(string text) const {
        string q = q0;
        for (char c : text) {
            q = delta.at({q, c});
        }
        return q;
    }

    void print() const {
        cout << "States: ";
        for (auto& q : Q) cout << q << " ";
        cout << "\nAlphabet: ";
        for (auto c : S) cout << c << " ";
        cout << "\nStart: " << q0;
        cout << "\nOutput: ";
        for (auto& l : L) cout << l << " ";
        cout << "\nTransitions:\n";
        for (auto& d : delta) {
            cout << "  δ(" << d.first.first << ", " << d.first.second << ") = " << d.second << "\n";
        }
        cout << "\nReturn:\n";
        for (auto& lam : lamda) {
            cout << "  λ(" << lam.first.first << ", " << lam.first.second << ") = " << lam.second << "\n";
        }
        cout << "------------------------\n";
    }

};


DFA make_bit_dfa(int a,int b, int c, int d){  // (a*x+b)&(cx+d) == 0 と同値
    vector<char> S = {'0','1'};
    /* python
    Q_ = set()
    for i in range(max((a*m)//c-1,(a*(m-1)+b)//c)+1):
    for j in range(max((d*m)//f-1,(d*(m-1)+e)//f)+1):
        Q_.add((i,j))
    #Q_.add("reject")
    */
    vector<string> Q = {"reject"};
    vector<string> F = {};
    map<pair<string, char>, string> delta;
    for (char c:S){
        delta[{"reject",c}] = "reject";
    }

    /*
    def f_(q,s):
        if q == "reject":
        return "reject"
        if (A*int(s)+q[0])%2 == 0 or (B*int(s)+q[1])%2== 0:
        return ((A*int(s)+q[0])//2,(B*int(s)+q[1])//2)
        else:
        return "reject"
    */


    int fro = max(a-1,b);
    int bac = max(c-1,d);
    for (int i = 0; i <= fro;i++){
        for (int j = 0; j <= bac;j++){
            string s = "(" + to_string(i) + "," + to_string(j) + ")";
            Q.push_back(s);
            for (char c_:S){
                if ((a*int(c_-'0')+i)%2 == 0 || (c*int(c_-'0')+j)%2 == 0){
                    delta[{s,c_}] = "(" + to_string((a*int(c_-'0')+i)/2) + "," + to_string((c*int(c_-'0')+j)/2) + ")";
                } else {
                    delta[{s,c_}] = "reject";
                }
            }
            if ((i & j) == 0){
                F.push_back(s);
            }
        }
    }

    string q0 = {"(" + to_string(b) + "," + to_string(d) + ")"};

    DFA M{Q,S,delta,q0,F};
    return M;
}

string bin(int x){
    if (x == 0){
        return "0";
    } else if(x > 0) {
        string res = "";
        while (x != 0){
            res = to_string(x%2)+res;
            x /= 2;
        }
        return res;
    }
    return "";
}

string bin_rev(int x){
    if (x == 0){
        return "0";
    } else if(x > 0) {
        string res = "";
        while (x != 0){
            res = res + to_string(x%2);
            x /= 2;
        }
        return res;
    }
    return "";
}

Mealy devisor(int m){
    /*
    Q = set(range(m))
    Sigma = {"0","1"}
    delta = lambda q,s:(2*q+int(s))%m
    Lam = {"0","1"}
    lam = lambda q,s:(2*q+int(s))//m
    q0 = 0
    */

    vector<string> Q = {};
    for (int i = 0;i<m;i++){
        Q.push_back(to_string(i));
    }
    vector<char> S = {'0','1'};
    vector<char> L = {'0','1'};
    string q0 = "0";

    map<pair<string,char>,string> delta = {};
    map<pair<string,char>,char> lamda = {};
    for (int q = 0;q < m;q++){
        for (char c:S){
            delta[{to_string(q),c}] = to_string((2*q+int(c-'0'))%m);
            lamda[{to_string(q),c}] = (char) (48 + (2*q+int(c-'0'))/m);
            //cout << q << "," << c << " " << lamda[{to_string(q),c}] << endl;
        }
    }

    Mealy M{Q,S,delta,L,lamda,q0};
    return M;

}

int gcd(int a, int b){
  if(a%b == 0){
    return b;
  }else{
    return gcd(b, a%b);
  }
}

int lcm(int a, int b){
  return a*b / gcd(a, b);
}

vector<string> split_top_level_commas(const string& input) {
vector<string> result;
if (input == "()"){
    return result;
}

if (input.size() < 2 || input.front() != '(' || input.back() != ')') {
    return result; // 不正な形式
}

string inner = input.substr(1, input.size() - 2); // 最外の括弧を除く
int depth = 0;
size_t start = 0;

for (size_t i = 0; i < inner.size(); ++i) {
    char c = inner[i];
    if (c == '(') {
        depth++;
    } else if (c == ')') {
        depth--;
    } else if (c == ',' && depth == 0) {
        result.push_back(inner.substr(start, i - start));
        start = i + 1;
    }
}

// 最後の要素を追加
if (start < inner.size()) {
    result.push_back(inner.substr(start));
}

return result;
}

void remove_epsilon(string& x) {
string::size_type pos;
while ((pos = x.find("ε")) != string::npos) {
x.erase(pos, 2); // 2バイト (UTF-8 で ε は 0xCE 0xB5)
}
}

string solve_bit_eqation(int a,int b,int c,int d,int e, int f){
    
    int m = lcm(c/gcd(a,c),f/gcd(d,f));  //余りの分類

    int A = (a*m)/c;
    int B = (a*(m-1)+b)/c;
    int C = (d*m)/f;
    int D = (d*(m-1)+e)/f;

    DFA M_and = make_bit_dfa(A,B,C,D).reverse().NtoD();
    Mealy M_div = devisor(m);
    M_and.print();
    M_div.print();

    vector<char> S_all = M_and.S;
    string q0_all = "(" + M_and.q0 + "," + M_div.q0 + ")";

    vector<string> Q_all;
    map<pair<string, char>, string> delta_all;
    vector<string> F_all;

    for (string q_and:M_and.Q){
        for (string q_div:M_div.Q){
            string q_all = "(" + q_and + "," + q_div + ")";
            Q_all.push_back(q_all);

            for (char s:M_div.S){
                string q_all_ = "(" + M_and.delta[make_pair(q_and,M_div.lamda[make_pair(q_div,s)])] + "," + M_div.delta[make_pair(q_div,s)] + ")";
                delta_all[{q_all,s}] = q_all_;
            }
            //find(F.begin(), F.end(), q) != F.end()

            vector<string> q_tuple = split_top_level_commas(q_and);
            int k = stoi(q_div);
            string q_k = "(" + to_string((a*k+b)/c) + "," + to_string((d*k+e)/f) + ")";
            if (find(q_tuple.begin(), q_tuple.end(), q_k) != q_tuple.end()){
                F_all.push_back(q_all);
            }
        }
    }
    
    DFA M_all{Q_all,S_all,delta_all,q0_all,F_all};

    M_all.print();

    DFA M_all_simplified = M_all.simplify();
    cout << "Size : " << M_all_simplified.Q.size() << endl;

    //cout << M_all_simplified.dfatoreg().str() << endl;
 
    cout << "(" << a << "x+" << b << ")/" << c << " & (" << d << "x+" << e << ")/" << f << " == 0" << endl;
    string x = M_all_simplified.dfatoreg().str();
    cout << "RegulerExpression : " << x << endl;
    replace(x.begin(), x.end(), '+', '|');
    remove_epsilon(x);
    
    bool flag = true;
    boost::regex pattern(x);

    for (int i=0;i<65535;i++){
        if (boost::regex_match(bin(i),pattern) != ((((a*i+b)/c)&((d*i+e)/f)) == 0)){
            cout << i << "ERROR" <<endl;
            flag = false;
        }
    }
    if (flag){cout << "AllCorrect!" << endl;}
    return x;
}


int solve_bit_eqation_size(int a,int b,int c,int d,int e, int f){
    
    int m = lcm(c/gcd(a,c),f/gcd(d,f));  //余りの分類

    int A = (a*m)/c;
    int B = (a*(m-1)+b)/c;
    int C = (d*m)/f;
    int D = (d*(m-1)+e)/f;

    DFA M_and = make_bit_dfa(A,B,C,D).reverse().NtoD();
    Mealy M_div = devisor(m);
    //M_and.print();
    //M_div.print();

    vector<char> S_all = M_and.S;
    string q0_all = "(" + M_and.q0 + "," + M_div.q0 + ")";

    vector<string> Q_all;
    map<pair<string, char>, string> delta_all;
    vector<string> F_all;

    for (string q_and:M_and.Q){
        for (string q_div:M_div.Q){
            string q_all = "(" + q_and + "," + q_div + ")";
            Q_all.push_back(q_all);

            for (char s:M_div.S){
                string q_all_ = "(" + M_and.delta[make_pair(q_and,M_div.lamda[make_pair(q_div,s)])] + "," + M_div.delta[make_pair(q_div,s)] + ")";
                delta_all[{q_all,s}] = q_all_;
            }
            //find(F.begin(), F.end(), q) != F.end()

            vector<string> q_tuple = split_top_level_commas(q_and);
            int k = stoi(q_div);
            string q_k = "(" + to_string((a*k+b)/c) + "," + to_string((d*k+e)/f) + ")";
            if (find(q_tuple.begin(), q_tuple.end(), q_k) != q_tuple.end()){
                F_all.push_back(q_all);
            }
        }
    }
    
    DFA M_all{Q_all,S_all,delta_all,q0_all,F_all};

    //M_all.print();

    DFA M_all_simplified = M_all.simplify();
    cout << "Size : " << M_all_simplified.Q.size() << endl;

    //cout << M_all_simplified.dfatoreg().str() << endl;
 
    cout << "(" << a << "x+" << b << ")/" << c << " & (" << d << "x+" << e << ")/" << f << " == 0" << endl << endl;
    //string x = M_all_simplified.dfatoreg().str();
    //cout << "RegulerExpression : " << x << endl;
    //replace(x.begin(), x.end(), '+', '|');
    //remove_epsilon(x);
    
    return M_all_simplified.Q.size();
}

int get_rand_range(int min_val, int max_val) {
    // 乱数生成器
    static std::mt19937_64 mt64(0);

    // [min_val, max_val] の一様分布整数 (int) の分布生成器
    std::uniform_int_distribution<uint64_t> get_rand_uni_int(min_val, max_val);

    // 乱数を生成
    return get_rand_uni_int(mt64);
}


int main() {

    // DFA example:
    /*
    cout << "DFA example" << endl;
    map<pair<string, char>, string> delta;
    delta[make_pair("0", '0')] = "2";
    delta[make_pair("0", '1')] = "1";
    delta[make_pair("1", '0')] = "0";
    delta[make_pair("1", '1')] = "3";
    delta[make_pair("2", '0')] = "0";
    delta[make_pair("2", '1')] = "1";
    delta[make_pair("3", '0')] = "3";
    delta[make_pair("3", '1')] = "1";

    vector<string> Q = {"0", "1", "2", "R"};
    vector<char> S = {'0', '1'};
    string q0 = "0";
    vector<string> F = {"1","3"};

    DFA pow2{Q, S, delta, q0, F};

    cout << "simplify" << endl;
    cout << pow2.simplify().Q.size() << endl;

    string text;
    cin >> text;
    cout << pow2.exe(text) << endl;
    cout << "reverse test" << endl;
    DFA pow2_rev = pow2.reverse().NtoD();
    //NFA pow2_rev = pow2.reverse();
    cout << "states : " << pow2_rev.Q.size() << endl;
    DFA pow2_rev_sim = pow2.reverse().NtoD().simplify();
    cout << "states : " << pow2_rev_sim.Q.size() << endl;
    //cout << pow2_rev.Q.at(0) << endl;
    //cout << "finit : " << pow2_rev.F.size() << endl;
    //cout << pow2_rev.F.at(0) << endl;
    //cout << "delta : " << endl;
    //for (char c:pow2_rev.S){
    //    for (string q: pow2_rev.Q) {
    //        cout << q << c << pow2_rev.delta[make_pair(q,c)] << endl;
    //    }
    //}
    cout << pow2_rev.exe(text) << endl;
    */



    // NFA example:
    /*
    cout << "NFA example" << endl;

    map<pair<string, char>, vector<string>> delta1;
    delta1[make_pair("a", '0')] = {"a"};
    delta1[make_pair("a", '1')] = {"a", "b"};
    delta1[make_pair("b", '0')] = {};
    delta1[make_pair("b", '1')] = {"c"};
    delta1[make_pair("c", '0')] = {"c"};
    delta1[make_pair("c", '1')] = {};

    vector<string> Q = {"a", "b", "c"};
    vector<char> S = {'0', '1'};
    vector<string> q0 = {"a"};
    vector<string> F = {"c"};

    NFA last11{Q, S, delta1, q0, F};

    string text;
    cin >> text;
    cout << last11.exe(text) << endl;

    cout << "NFA to DFA test" << endl;
    DFA last_11_DFA = last11.NtoD();
    cout << last11.exe(text) << endl;
    */



    // Mealy example:
    /*
    cout << "Mealy example" << endl;

    map<pair<string, char>, string> delta2;
    map<pair<string, char>, char> lamda2;

    delta2[make_pair("0", '0')] = "0";
    delta2[make_pair("0", '1')] = "1";
    delta2[make_pair("1", '0')] = "2";
    delta2[make_pair("1", '1')] = "0";
    delta2[make_pair("2", '0')] = "1";
    delta2[make_pair("2", '1')] = "2";

    lamda2[make_pair("0", '0')] = '0';
    lamda2[make_pair("0", '1')] = '0';
    lamda2[make_pair("1", '0')] = '0';
    lamda2[make_pair("1", '1')] = '1';
    lamda2[make_pair("2", '0')] = '1';
    lamda2[make_pair("2", '1')] = '1';

    vector<string> Q = {"0", "1", "2"};
    vector<char> S = {'0', '1'};
    vector<char> L = {'0', '1'};
    string q0 = "0";

    Mealy M{Q, S, delta2, L, lamda2, q0};

    string text;
    cin >> text;
    cout << M.exe(text) << endl;
    cout << M.exe_final(text) << endl;
    */

    //int n;
    //cin >> n;
    //cout << bin(n) << endl;
    //cout << bin_rev(n) << endl;

    /*
    RegExp a = RegExp::Unit("a");
    cout << a.str() << endl;
    RegExp b = RegExp::Unit("b");
    cout << b.str() << endl;
    RegExp ab = a.concat(b);         // ab
    cout << ab.str() << endl;
    RegExp a_or_b = a.plus(b);       // a+b
    cout << a_or_b.str() << endl;
    RegExp a_star = a.star();        // a*
    cout << a_star.str() << endl;
    RegExp term = a_star.concat(b);  // a*b
    cout << term.str() << endl;
    RegExp full = term.plus(RegExp::Unit("d"));  // a*b+d
    cout << full.str() << endl;
    RegExp x = full.concat(a_star).concat(full);
    cout << x.str() << endl;
    */

    /*
    int a,b,c,d;
    cin >> a >> b >> c >> d;
    DFA M = make_bit_dfa(a,b,c,d).reverse().NtoD().simplify().clone();
    M.print();
    cout << "states : " << M.Q.size() << endl;

    bool flag = true;

    for (int i=0;i<1024;i++){
        if (M.exe(bin(i)) != (((a*i+b)&(c*i+d)) == 0)){
            cout << i << "ERROR" <<endl;
            flag = false;
        }
    }
    if (flag){cout << "AllCorrect!" << endl;}
    */
    
    /*
    int m;
    cin >> m;
    Mealy M_ = devisor(m);
    //M_.print();
    int n;
    cin >> n;
    cout << M_.exe(bin(n)) << endl;
    cout << M_.exe_final(bin(n)) << endl;
    */

    /*
    string x = M.dfatoreg().str();
    cout << "RegulerExpression : " << x << endl;
    replace(x.begin(), x.end(), '+', '|');

    flag = true;
    boost::regex pattern(x);

    for (int i=0;i<1024;i++){
        if (boost::regex_match(bin(i),pattern) != (((a*i+b)&(c*i+d)) == 0)){
            cout << i << "ERROR" <<endl;
            flag = false;
        }
    }
    if (flag){cout << "AllCorrect!" << endl;}
    return 0;
    */


    
    int a,b,c,e,d,f;
    int how_size = 100;
    while (true)
    {
        a = get_rand_range(1,7);
        b = get_rand_range(0,7);
        c = get_rand_range(1,7);
        d = get_rand_range(1,7);
        e = get_rand_range(0,7);
        f = get_rand_range(1,7);
        how_size = solve_bit_eqation_size(a,b,c,d,e,f);

    }

    cout << solve_bit_eqation(a,b,c,d,e,f) << endl;

    

    

    

}