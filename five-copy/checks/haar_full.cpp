// Enumerate all 10! permutations for the two-block Haar moment.
// Compile with c++ -std=c++17 -O3 haar_full.cpp -o haar_full
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <utility>
#include <stdexcept>
using Row = std::array<int,10>;
using Matrix = std::array<Row,10>;

int nullity(const Row& perm) {
    Matrix a{};
    for(int i=0;i<10;i++) {
        for(int j=i/5*5;j<i/5*5+5;j++)
            a[i][j]=(5+(i==j)+i-j)%5;
    }
    for(int i=0;i<10;i++) {
        a[perm[i]][i]=(a[perm[i]][i]+4)%5;
    }
    for(const auto& row:a) if(std::accumulate(row.begin(),row.end(),0)%5) throw std::logic_error("Constant vector must be fixed");
    // Eliminate by multiplying each row by the nonzero pivot.
    int r=0;
    for(int j=0;j<10;++j) {
        int i=r;
        while(i<10 && !a[i][j]) ++i;
        if(i==10) continue;
        if(i!=r) std::swap(a[i],a[r]);
        for(int t=r+1;t<10;t++) {
            const int x=a[t][j];
            if(!x) continue;
            for(int k=j+1;k<10;k++)
                a[t][k]=(a[t][k]*a[r][j]+(5-x)*a[r][k])%5;
            a[t][j]=0;
        }
        ++r;
    }
    return 10-r;
}

int main() {
    Row perm{};
    std::iota(perm.begin(),perm.end(),0);
    std::array<long long,11> hist{};
    do {++hist[nullity(perm)];} while(std::next_permutation(perm.begin(),perm.end()));
    for(int i=0;i<=10;i++) if(hist[i]) std::cout<<i<<" "<<hist[i]<<"\n";
    const std::array<long long,11> expected{0, 1258880, 1744301, 551020, 69978, 4500, 121};
    return hist == expected ? 0 : 1;
}
