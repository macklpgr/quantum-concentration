// Finite part of the ten-copy obstruction. C++17, no external dependencies.
// Search for a totally isotropic subspace B of 1^perp in F_p^10 having
// zero sum on every tested symmetric polynomial of degree (p-1) dim B.
// The paper proves that each possible counterexample has a representative
// in this search. Counts are matrices, not equivalence classes of codes.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error This check requires assertions.
#endif
static_assert(sizeof(int) >= 4);

template<int p, int r>
class Search {
    static_assert((p == 11 || p == 13) && 2 <= r && r <= 4);
    static constexpr int k = 10, h = p - 1;
    using Row = std::array<int, k>;
    using Term = std::vector<int>;
    Row rows[r]{};                 // systematic generator [I | A]
    int inverse[p]{}, power[p][p]{};
    std::vector<int> roots[p];
    std::vector<Term> tests;
    int weight = 0;                // weight of the proposed minimum word
    long long prefixes[r + 1]{}, divisible = 0, minimal = 0, failures = 0;
    int lastTest = 0;

    static int mod(int x) { return (x % p + p) % p; }

    // Products of power sums with parts h down to 3, larger parts first.
    void partitions(Term &term, int left, int top) {
        if (left == 0) tests.push_back(term);
        for (int j = std::min(left, top); j >= 3; --j) {
            term.push_back(j);
            partitions(term, left - j, j);
            term.pop_back();
        }
    }

    // The first word has minimum weight. Among its scalar multiples use
    // the one with the lexicographically smallest sorted multiset.
    void firstRow(int col) {
        Row &a = rows[0];
        if (col < k) {
            for (int t = (col == r ? 0 : a[col-1]); t < p; ++t) {
                a[col] = t;
                firstRow(col + 1);
            }
            return;
        }
        int s = 0, n = 0;
        for (int x : a) { s += x; n += x*x; }
        if (s % p || n % p) return;

        Row ordered = a;
        std::sort(ordered.begin(), ordered.end());
        for (int t = 2; t < p; ++t) {
            Row b = a;
            for (int &x : b) x = x*t % p;
            std::sort(b.begin(), b.end());
            if (b < ordered) return;
        }
        weight = k - int(std::count(a.begin(), a.end(), 0));
        ++prefixes[1];
        nextRow(1);
    }

    // d rows chosen. Solve sum(A_d)=-1 and A_i dot A_d=0 for i<d.
    // The earlier tails have Gram -I. The all-ones tail has residual
    // norm k-r+d, nonzero in each instance. Thus the rank is d+1.
    void nextRow(int d) {
        int matrix[r][k + 1]{}, pivot[r]{}, freeCol[k]{};
        for (int j = r; j < k; ++j) {
            matrix[0][j] = 1;
            for (int i = 1; i <= d; ++i) matrix[i][j] = rows[i-1][j];
        }
        matrix[0][k] = p - 1;
        int q = 0, m = 0;
        for (int j = k-1; j >= r; --j) {
            int i = q;
            while (i <= d && !matrix[i][j]) ++i;
            if (i > d) { freeCol[m++] = j; continue; }
            if (i != q) std::swap(matrix[q], matrix[i]);
            int t = inverse[matrix[q][j]];
            for (int &x : matrix[q]) x = x*t % p;
            for (int l = 0; l <= d; ++l) if (l != q) {
                int u = p - matrix[l][j];
                for (int a = r; a <= k; ++a)
                    matrix[l][a] = (matrix[l][a] + u*matrix[q][a]) % p;
            }
            pivot[q++] = j;
        }
        assert(q == d + 1 && m >= 1);
        Row offset{}, basis[k]{};
        for (int i = 0; i < q; ++i) offset[pivot[i]] = matrix[i][k];
        for (int j = 0; j < m; ++j) {
            basis[j][freeCol[j]] = 1;
            for (int i = 0; i < q; ++i)
                basis[j][pivot[i]] = mod(-matrix[i][freeCol[j]]);
        }
        complete(d, m, offset, basis);
    }

    // Exhaust all free coordinates except one. Solve the last quadratic
    // even if its quadratic and/or linear coefficients vanish.
    void complete(int d, int m, Row x, const Row *basis) {
        const Row &v = basis[m-1];
        if (m > 1) {
            for (int t = 0; t < p; ++t) {
                complete(d, m-1, x, basis);
                for (int j = r; j < k; ++j) x[j] = (x[j] + v[j]) % p;
            }
            return;
        }
        int a = 0, b = 0, c = 1;
        for (int j = r; j < k; ++j) {
            a += v[j]*v[j];
            b += 2*x[j]*v[j];
            c += x[j]*x[j];
        }
        a %= p; b %= p; c %= p;
        if (a) {
            for (int z : roots[mod(b*b - 4*a*c)])
                candidate(d, x, v, mod((z-b)*inverse[2*a % p]));
        } else if (b) {
            candidate(d, x, v, mod(-c*inverse[b]));
        } else if (!c) {
            for (int t = 0; t < p; ++t) candidate(d, x, v, t);
        }
    }

    // A lexicographically least tail in row-major order has ordered
    // columns and ordered rows after the first. The second row also has
    // a minimum-weight test against the first row.
    void candidate(int d, const Row &x, const Row &v, int t) {
        Row &b = rows[d];
        int nz = 1;
        for (int j = r; j < k; ++j) {
            b[j] = (x[j] + t*v[j]) % p;
            nz += b[j] != 0;
            if (j > r && b[j] < b[j-1]) {
                int i = 0;
                while (i < d && rows[i][j] == rows[i][j-1]) ++i;
                if (i == d) return;
            }
        }
        if (nz < weight) return;
        if (d > 1 && std::lexicographical_compare(
                b.begin()+r, b.end(), rows[d-1].begin()+r, rows[d-1].end())) return;
        if (d == 1 && !secondRow()) return;
        ++prefixes[d+1];
        if (d+1 < r) nextRow(d+1);
        else test();
    }

    bool secondRow() const {
        const Row &a = rows[0], &b = rows[1];
        // Count the zeros of each b - t a.
        int freq[p]{}, common = 0;
        for (int j = 0; j < k; ++j) {
            if (a[j]) ++freq[b[j]*inverse[a[j]] % p];
            else common += !b[j];
        }
        for (int z : freq) if (common + z > k-weight) return false;
        return true;
    }

    // Laplace expansion by columns. Even before reduction the largest
    // determinant has modulus at most 4! * 12^4. The first witness
    // (sum_i x_i^h)^r works if the number of bases is nonzero mod p.
    int bases() const {
        const auto &a = rows;
        int count = 0;
        for (int i = 0; i < k; ++i) for (int j = i+1; j < k; ++j) {
            auto minor = [&](int u, int v) {
                return a[u][i]*a[v][j] - a[u][j]*a[v][i];
            };
            if constexpr (r == 2) {
                count += minor(0,1) % p != 0;
            } else for (int l = j+1; l < k; ++l) {
                auto triple = [&](int u, int v, int w) {
                    return minor(u,v)*a[w][l] - minor(u,w)*a[v][l] + minor(v,w)*a[u][l];
                };
                if constexpr (r == 3) {
                    count += triple(0,1,2) % p != 0;
                } else for (int m = l+1; m < k; ++m) {
                    int det = triple(0,1,2)*a[3][m] - triple(0,1,3)*a[2][m]
                            + triple(0,2,3)*a[1][m] - triple(1,2,3)*a[0][m];
                    count += det % p != 0;
                }
            }
        }
        return count;
    }

    void test() {
        if (bases() % p) return;
        ++divisible;
        constexpr int np = [] { int n = 0; for (int i = 0; i < r; ++i) n = p*n+1; return n; }();
        int moments[p][np];
        // Coefficient vectors with highest nonzero base-p digit 1 give
        // one representative per projective point. A degree rh product
        // is constant on each of the p-1 nonzero multiples.
        int idx = 0;
        for (int m = 1; idx < np; m *= p) {
            for (int z = m; z < 2*m; ++z, ++idx) {
                Row b{};
                for (int i = 0, u = z; u; ++i, u /= p)
                    for (int j = 0; j < k; ++j) b[j] += (u % p)*rows[i][j];
                int nz = 0;
                for (int &x : b) { x %= p; nz += x != 0; }
                if (nz < weight) return;
                for (int i = 3; i <= h; ++i) {
                    int sum = 0;
                    for (int x : b) sum += power[x][i];
                    moments[i][idx] = sum % p;
                }
            }
        }
        assert(idx == np);
        ++minimal;
        int index = 0;
        for (const auto &term : tests) {
            int sum = 0;
            for (int i = 0; i < np; ++i) {
                int value = 1;
                for (int d : term) value = value*moments[d][i] % p;
                sum += value;
            }
            if (++index == 1) assert(sum % p == 0);
            if (sum % p) { lastTest = std::max(lastTest, index); return; }
        }
        ++failures;
    }

public:
    void run() {
        for (int x = 0; x < p; ++x) {
            roots[x*x % p].push_back(x);
            power[x][0] = 1;
            for (int i = 1; i < p; ++i) power[x][i] = power[x][i-1]*x % p;
            if (x) inverse[x] = power[x][p-2];
        }
        Term term;
        partitions(term, r*h, h);
        for (int i = 0; i < r; ++i) rows[i][i] = 1;
        firstRow(r);
        std::printf("p=%d r=%d prefixes", p, r);
        for (int i = 1; i <= r; ++i) std::printf(" %lld", prefixes[i]);
        std::printf(" divisible=%lld minimal=%lld last=%d failures=%lld\n",
                    divisible, minimal, lastTest, failures);
        std::fflush(stdout);
        assert(prefixes[r] && minimal && failures == 0 && lastTest <= 7);
    }
};

int main() {
    Search<11, 2>().run();
    Search<11, 3>().run();
    Search<11, 4>().run();
    Search<13, 2>().run();
    Search<13, 3>().run();
    Search<13, 4>().run();
}
