// Second implementation: generate full list of admissible individual
// tail rows, then intersect lists by dot products; no elimination and
// no square roots. Count bases by square minors of the tail instead.
// Match canonical prefix counts and a separate power-sum evaluation.
#include <algorithm>
#include <array>
#include <vector>
#include <cassert>
#include <cstdio>
#include <cstdint>
using namespace std;
template<int P, int R>
struct Independent {
  static constexpr int K=10,L=K-R;
  using Vec=array<unsigned char,L>;
  using Full=array<int,K>;
  vector<Vec> list;
  Vec row[R];
  int wt=0, inv[P]={};
  long long nr[R]={},divisible=0,full=0,zero=0;
  int f(int x){return (x%P+P)%P;}
  void gen(Vec a,int j,int s,int n){
    if(j==L-1){
      a[j]=f(-s);
      if((n+a[j]*a[j])%P==0) list.push_back(a);
      return;
    }
    for(int x=0;x<P;x++){a[j]=x;gen(a,j+1,s+x,n+x*x);}
  }
  bool ortho(const Vec &x,const Vec &y){
    int t=0;
    for(int i=0;i<L;i++)t+=x[i]*y[i];
    return t%P==0;
  }
  Full extend(int d){
    Full v={};
    v[d]=1;
    for(int j=0;j<L;j++)v[j+R]=row[d][j];
    return v;
  }
  bool scale(){
    auto v=extend(0);sort(v.begin(),v.end());
    for(int u=1;u<P;u++){
      auto b=v;for(auto &x:b)x=(u*x)%P;
      sort(b.begin(),b.end());if(b<v)return false;
    }
    wt=K-count(v.begin(),v.end(),0);return true;
  }
  bool weight_ok(){
    Full x=extend(0),y=extend(1);
    for(int t=0;t<P;t++){
      int zeros=0;
      for(int i=0;i<K;i++) zeros+=((y[i]+t*x[i])%P==0);
      if(zeros>K-wt)return false;
    }
    return true;
  }
  void search(int d,const vector<Vec> &space){
    vector<Vec> shorter;
    for(const auto &a:space){
      if(d>1 && a<row[d-1])continue;
      if(d && !ortho(a,row[d-1]))continue;
      if(d<R-1)shorter.push_back(a);
    }
    // For the next call every potential row must be at least as large
    // as row[d-1] and orthogonal to all previous rows.
    for(const auto &a:(d<R-1?shorter:space)){
      if(d==R-1 && !ortho(a,row[d-1]))continue;
      if(d>1 && a<row[d-1])continue;
      if(d>0 && count(a.begin(),a.end(),0)>L+1-wt)continue;
      row[d]=a;
      bool ordered=true;
      for(int j=1;j<L;j++)if(a[j]<a[j-1]){
        bool tied=true;
        for(int i=0;i<d;i++)tied &=row[i][j-1]==row[i][j];
        if(tied){ordered=false;break;}
      }
      if(!ordered||(!d&&!scale())||(d==1&&!weight_ok()))continue;
      nr[d]++;
      if(d+1<R)search(d+1,shorter);
      else verify();
    }
  }
  int minors(){
    int tot=1;
    for(auto &v:row)for(auto x:v)tot+=x!=0;
    for(int a=0;a<R;a++)for(int b=a+1;b<R;b++)
      for(int i=0;i<L;i++)for(int j=i+1;j<L;j++){
        auto two=[&](int u,int v){return row[u][i]*row[v][j]-row[u][j]*row[v][i];};
        tot+=two(a,b)%P!=0;
        for(int c=b+1;c<R;c++)for(int k=j+1;k<L;k++){
          auto three=[&](int x,int y,int z){
            return row[x][k]*two(y,z)+row[y][k]*two(z,x)+row[z][k]*two(x,y);
          };
          tot+=three(a,b,c)%P!=0;
          for(int d=c+1;d<R;d++)for(int l=k+1;l<L;l++)
            tot+=(row[a][l]*three(b,c,d)-row[b][l]*three(a,c,d)+
                  row[c][l]*three(a,b,d)-row[d][l]*three(a,b,c))%P!=0;
        }
      }
    return tot;
  }
  int table[2500][P],size=0;
  bool powerSums(Full b,int d,bool first){
    if(d<R){
      if(!powerSums(b,d+1,first))return false;
      for(int z=1;z<(first?2:P);z++){
        b[d]=z;
        for(int j=0;j<L;j++) b[R+j]=(b[R+j]+row[d][j])%P;
        if(!powerSums(b,d+1,false))return false;
      }
    }else if(!first){
      if(count(b.begin(),b.end(),0)>K-wt)return false;
      Full v=b;
      for(int j=2;j<P;j++){
        int acc=0;
        for(int i=0;i<K;i++){v[i]=v[i]*b[i]%P;acc+=v[i];}
        table[size][j]=acc%P;
      }
      size++;
    }
    return true;
  }
  bool nonzero(int degree,int max,vector<int>&parts){
    if(!degree){
      int sum=0;
      for(int i=0;i<size;i++){
        int val=1;
        for(int k:parts)val=val*table[i][k]%P;
        sum+=val;
      }
      return sum%P!=0;
    }
    for(int x=min(max,degree);x>=3;x--){
      parts.push_back(x);
      if(nonzero(degree-x,x,parts))return true;
      parts.pop_back();
    }
    return false;
  }
  void verify(){
    if(minors()%P)return;
    divisible++;
    size=0;if(!powerSums(Full{},0,true))return;
    full++;
    vector<int> parts;
    if(!nonzero((P-1)*R,P-1,parts))zero++;
  }
  void run(){
    for(int x=1;x<P;x++)for(int y=1;y<P;y++)if(x*y%P==1)inv[x]=y;
    gen(Vec{},0,1,1);
    // First row can be sorted unconditionally. Full list for row 2.
    for(auto &a:list)if(is_sorted(a.begin(),a.end())){
      row[0]=a;
      if(!scale()) continue;
      nr[0]++;
      search(1,list);
    }
    printf("p=%d r=%d list=%zu",P,R,list.size());
    for(auto n:nr)printf(" %lld",n);
    printf(" div=%lld full=%lld zero=%lld\n",divisible,full,zero);
    fflush(stdout);assert(!zero);
  }
};
int main(){
  Independent<11,2>().run();Independent<11,3>().run();Independent<11,4>().run();
  Independent<13,2>().run();Independent<13,3>().run();Independent<13,4>().run();
}
