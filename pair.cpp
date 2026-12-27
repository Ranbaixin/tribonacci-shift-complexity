// Finite validation of the three-partition update in aiXiv 2612.10209v2.
// Fixed experiments only. No external data or optional dependencies.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <utility>
#include <vector>

namespace {
using Mask = unsigned;
using Key = std::uint64_t;
using Raw = std::array<Mask, 4>;  // 00, 10, 01, 11
using Ends = std::array<int, 6>;  // a, b, a+n, b+n, a+n+1, b+n+1
struct Part {
    Mask inner, left, right;
    Ends ends;
    bool operator==(const Part&) const = default;
};

void require(bool pass, const char* message) {
    if (!pass) throw std::logic_error(message);
}

struct Experiment {
    const int k, m;
    int step[3][3]{};
    Mask connected[512]{}, images[3][3][512]{};

    Mask edge(int a, int b) const { return 1u << (m*a + b); }

    // Encode a bipartite partition by completing each nontrivial
    // component to a biclique. Absent vertices remain singletons.
    Mask close(Mask edges) const {
        int component[6]{0,1,2,3,4,5};
        for (int i = 0; i < m; ++i)
            for (int j = 0; j < m; ++j) if (edges & edge(i,j)) {
                int old = component[m+j], next = component[i];
                for (int& c : component) if (c == old) c = next;
            }
        Mask result = 0;
        for (int i = 0; i < m; ++i)
            for (int j = 0; j < m; ++j)
                if (component[i] == component[m+j]) result |= edge(i,j);
        return result;
    }

    Experiment(int base, int size, int table) : k(base), m(size) {
        for (int pos = 1; pos < k*m; ++pos) {
            step[pos/k][pos%k] = table % m;
            table /= m;
        }
        require(table == 0, "table range");
        for (Mask e = 0; e < (1u << (m*m)); ++e) {
            connected[e] = close(e);
            for (int r = 0; r < k; ++r) for (int s = 0; s < k; ++s)
                for (int i = 0; i < m; ++i) for (int j = 0; j < m; ++j)
                    if (edge(i,j) & e)
                        images[r][s][e] |= edge(step[i][r],step[j][s]);
        }
    }

    Raw recover(Part p) const {
        auto [a,b,c,d,e,f] = p.ends;
        if (p.left == 0) {
            require(p.inner == 0 && p.right == 0, "empty length");
            return {};
        }
        return {connected[p.inner | edge(a,b)], p.left, p.right,
                connected[p.inner | edge(c,d)]};
    }

    Part update(const Part& p, int x, int y, int z) const {
        Raw old = recover(p);
        auto [a,b,c,d,e,f] = p.ends;
        auto mapped = [&](int u, int v, bool interior) {
            Mask joins = 0;
            for (int j = 0; j < k; ++j) {
                int s = x + j + u, t = y + j + v;
                int index = s/k + 2*(t/k);
                bool skip = interior && j == 0;
                Mask classes = skip ? p.inner : old[index];
                joins |= images[s%k][t%k][classes];
                if (j < z && !(skip && !p.left))
                    joins |= edge(step[s < k ? c : e][s%k], step[t < k ? d : f][t%k]);
            }
            return connected[joins];
        };
        auto end = [&](int s, int l, int r) { return step[s < k ? l : r][s%k]; };
        return {mapped(0,0,true), mapped(1,0,false), mapped(0,1,false),
                {step[a][x],step[b][y],end(x+z,c,e),end(y+z,d,f),
                 end(x+z+1,c,e),end(y+z+1,d,f)}};
    }

    // Reference using four exact edge sets, with no partition update.
    // Explicitly append the digit at each offset, without the image table.
    std::pair<Raw,Ends> reference(const Raw& sets, const Ends& q, int x, int y, int z) const {
        Raw next{};
        auto child = [&](int side, int digit) {
            int parent = q[side + 2 + 2*(digit >= k)];
            return step[parent][digit % k];
        };
        for (int r = 0; r < 4; ++r) {
            for (int j = 0; j < k; ++j) {
                int l = x + (r & 1) + j, h = y + (r >> 1) + j;
                Mask edges = sets[(l >= k) + 2*(h >= k)];
                while (edges) {
                    int bit = std::countr_zero(edges);
                    edges &= edges - 1;
                    next[r] |= edge(step[bit/m][l%k], step[bit%m][h%k]);
                }
                if (j < z) next[r] |= edge(child(0,l),child(1,h));
            }
        }
        Ends labels{step[q[0]][x],step[q[1]][y],child(0,x+z),child(1,y+z),
                    child(0,x+z+1),child(1,y+z+1)};
        return {next, labels};
    }

    // Independent direct evaluation at short depths.
    int state(int n) const {
        return n == 0 ? 0 : step[state(n/k)][n%k];
    }

    std::pair<Raw,Part> direct(int a, int b, int n) const {
        Raw graphs{};
        Mask inner = 0;
        for (int i = 0; i < n; ++i) {
            for (int v = 0; v <= 1; ++v)
                for (int u = 0; u <= 1; ++u)
                    graphs[u+2*v] |= edge(state(a+i+u),state(b+i+v));
            if (i > 0) inner |= edge(state(a+i),state(b+i));
        }
        Part exact{close(inner),close(graphs[1]),close(graphs[2]),
                   {state(a),state(b),state(a+n),state(b+n),state(a+n+1),state(b+n+1)}};
        return {graphs, exact};
    }

    Key encode(const Raw& edges, const Part& p, const Ends& labels) const {
        require(p.ends == labels, "end labels");
        Raw pi = recover(p);
        Key key = p.inner;
        for (int r = 0; r < 4; ++r) {
            require(connected[edges[r]] == pi[r], "partition mismatch");
            key = (key << 9) | edges[r];
        }
        for (int a : labels) key = (key << 2) | unsigned(a);
        return key;
    }

    std::pair<Raw,Part> decode(Key key) const {
        Ends q;
        Raw e;
        for (int i = 5; i >= 0; --i) {
            q[i] = key & 3;
            key >>= 2;
        }
        for (int r = 3; r >= 0; --r) {
            e[r] = key & 511u;
            key >>= 9;
        }
        return {e, Part{Mask(key),connected[e[1]],connected[e[2]],q}};
    }

    int two_columns() const {
        int tests = 0;
        for (int a = 0; a < k*k; ++a) for (int b = 0; b < k*k; ++b)
            for (int n = 0; n < k*k; ++n) {
                auto [edges,p] = direct(0,0,0);
                Ends q = p.ends;
                for (int r : {k,1}) {
                    int x = a/r%k, y = b/r%k, z = n/r%k;
                    p = update(p,x,y,z);
                    auto [next,out] = reference(edges,q,x,y,z);
                    edges = next;
                    q = out;
                    encode(edges,p,q);
                }
                auto [sets,parts] = direct(a,b,n);
                require(edges == sets && p == parts, "direct graphs");
                ++tests;
            }
        return tests;
    }

    std::size_t reachable() const {
        auto [sets,p0] = direct(0,0,0);
        Key start = encode(sets,p0,p0.ends);
        std::vector<Key> stack{start};
        std::unordered_set<Key> seen{start};
        while (!stack.empty()) {
            const Key key = stack.back();
            stack.pop_back();
            auto [edges,p] = decode(key);
            require(encode(edges,p,p.ends) == key, "key round trip");
            for (int x = 0; x < k; ++x) for (int y = 0; y < k; ++y)
                for (int z = 0; z < k; ++z) {
                    auto [next,q] = reference(edges,p.ends,x,y,z);
                    Key target = encode(next,update(p,x,y,z),q);
                    if (seen.insert(target).second) stack.push_back(target);
                }
        }
        return seen.size();
    }
};
} // namespace

int main() {
    std::size_t short_checks = 0, total = 0, tables = 0;
    std::cout << "base,states,table,short_checks,reachable,arcs\n";
    for (int k : {2,3}) for (int m = 1; m <= 5-k; ++m) {
        int count = 1;
        for (int i = 1; i < m*k; ++i) count *= m;
        for (int i = 0; i < count; ++i) {
            const Experiment trial(k,m,i);
            int small = m > 1 ? trial.two_columns() : 0;
            auto n = trial.reachable();
            ++tables;
            short_checks += small;
            total += n;
            std::cout << k << ',' << m << ',' << i << ',' << small
                      << ',' << n << ',' << (n*k*k*k) << '\n';
        }
    }
    require(tables == 285 && short_checks == 39392, "coverage");
    std::cerr << "checked " << tables << " tables, " << short_checks
              << " direct cases, " << total << " reachable pairs\n";
}
