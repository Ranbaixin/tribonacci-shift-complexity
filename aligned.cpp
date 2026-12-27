// Independent finite replay restricted to the published tables and examples.
// Build complete automata for both orders, then compare to separate K/U counts.
// This oracle covers only the aligned inputs in aiXiv 2612.10244v3.
// Every sample has fewer than 61 distinct levels. The unary projection
// uses that bound to represent each tail by the first s+d bits.
#ifdef NDEBUG
#error Assertions must remain enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using V=vector<int>;
struct Machine {
    int n,k;
    V delta,out;
    Machine(int n,int k):n(n),k(k),delta(n*k,(n-1)),out(n) {}
    int& go(int i,int d){return delta.at(i*k+d);}
    int dst(int i,int d)const{return delta[i*k+d];}
    bool full()const{
        vector<char> seen(n);
        V q{0};seen[0]=1;
        for(size_t i=0;i<q.size();++i)for(int d=0;d<k;++d){
            int x=dst(q[i],d);
            if(!seen[x]){seen[x]=1;q.push_back(x);}
        }
        return int(q.size())==n;
    }
    // Stable radix refinement by old class and the class at every successor.
    V refine()const{
        V c(n),tmp(n),order(n),b(n),counts(n+1);
        int nc=0;
        for(int bit=0;bit<=1;++bit)if(find(out.begin(),out.end(),bit)!=out.end()){
            for(int i=0;i<n;++i)if(out[i]==bit)c[i]=nc;
            ++nc;
        }
        iota(order.begin(),order.end(),0);
        while(nc<n){
            for(int d=0;d<=k;++d){
                auto part=[&](int x){return c[d==k ? x:dst(x,d)];};
                fill(counts.begin(),counts.begin()+nc+1,0);
                for(int x:order)++counts[part(x)+1];
                for(int y=1;y<nc;++y)counts[y]+=counts[y-1];
                for(int x:order)tmp[counts[part(x)]++]=x;
                order.swap(tmp);
            }
            int nn=1;
            b[order[0]]=0;
            for(int j=1;j<n;++j){
                int x=order[j-1],y=order[j];
                bool cut=c[x]!=c[y];
                for(int d=0;!cut && d<k;++d)cut=c[dst(x,d)]!=c[dst(y,d)];
                nn+=cut;b[y]=nn-1;
            }
            c.swap(b);
            if(nn==nc)break;
            assert(nn>nc && nn<=n);
            nc=nn;
        }
        return c;
    }
    int size()const{
        auto c=refine();return 1+*max_element(c.begin(),c.end());
    }
};
using Layer=vector<char>;
struct Orbit {
    vector<Layer> rel;
    int s=0,d=0;
    int R()const{return rel.size();}
    int next(int t)const{return t+1<R()?t+1:s;}
    int level(int t)const{return t<s?t:s+(t-s)%d;}
    Orbit(const Machine& m){
        int n=m.n,k=m.k;
        Layer E(n*n);
        for(int p=0;p<n*n;++p)E[p]=m.out[p/n]==m.out[p%n];
        while(true){
            auto it=find(rel.begin(),rel.end(),E);
            if(it!=rel.end()){s=it-rel.begin();d=R()-s;break;}
            rel.push_back(E);assert(R()<=60);
            for(int p=0;p<n*n;++p){
                bool ok=true;
                for(int a=0;ok && a<k;++a)ok=rel.back()[m.dst(p/n,a)*n+m.dst(p%n,a)];
                E[p]=ok;
            }
        }
        // Explicit coded blocks, including zero level.
        vector<string> u(n),v(n);
        for(int x=0;x<n;++x)u[x]=char('0'+m.out[x]);
        for(int t=0;t<=(k<=3?4:2);++t){
            for(int p=0;p<n*n;++p)
                assert((u[p/n]==u[p%n])==bool(rel[level(t)][p]));
            if(t==(k<=3?4:2))break;
            for(int x=0;x<n;++x){
                v[x].clear();
                for(int a=0;a<k;++a)v[x]+=u[m.dst(x,a)];
            }
            u.swap(v);
        }
    }
};
struct Values {int s,d,A,B,C,H,Vv;};
Values check(const Machine& m){
    assert(m.full() && m.dst(0,0)==0);
    Orbit o(m);
    int n=m.n,k=m.k,M=n*n,b=k*k,sharp=b,z=b+1,R=o.R(),N=R*M;
    Machine pair(M,b);
    for(int p=0;p<M;++p)for(int a=0;a<b;++a)
        pair.go(p,a)=m.dst(p/n,a/k)*n+m.dst(p%n,a%k);
    assert(pair.full());
    auto total=[&](bool first){
        int pre=first?M:R;
        Machine g(pre+N+1,b+2);
        for(int i=0;i<pre;++i){
            if(first)for(int a=0;a<b;++a)g.go(i,a)=pair.dst(i,a);
            else g.go(i,z)=o.next(i);
            g.go(i,sharp)=pre+(first?i:i*M);
        }
        for(int t=0;t<R;++t)for(int p=0;p<M;++p){
            int q=pre+t*M+p;
            g.out[q]=o.rel[t][p];
            if(first)g.go(q,z)=pre+o.next(t)*M+p;
            else for(int a=0;a<b;++a)g.go(q,a)=pre+t*M+pair.dst(p,a);
        }
        assert(g.full() && !g.out[0] && g.out[g.dst(0,sharp)]);
        assert(g.dst(g.dst(0,sharp),sharp)==g.n-1);
        assert(g.dst(0,first?z:0)==g.n-1);
        return g.size();
    };
    // Complete DFAs include the dead state. The separator and level symbol
    // are distinct from every column of address digits.
    int A=total(true),B=total(false);
    // Address languages with the level fixed, plus a state for the empty language.
    Machine a(N+1,b);
    for(int t=0;t<R;++t)for(int p=0;p<M;++p){
        a.out[t*M+p]=o.rel[t][p];
        for(int y=0;y<b;++y)a.go(t*M+p,y)=t*M+pair.dst(p,y);
    }
    V c=a.refine();
    int H=*max_element(c.begin(),c.end());
    vector<char> hit(H+1);
    int C=0;
    for(int p=0;p<M;++p)if(c[p]!=c[N] && !hit[c[p]]){hit[c[p]]=1;++C;}
    // The first R bits determine a unary tail, period d from s at latest.
    map<unsigned long long,int> tails;
    vector<unsigned long long> projected(H+1,~0ULL);
    projected[c[N]]=0;
    for(int t=0;t<R;++t)for(int p=0;p<M;++p){
        unsigned long long w=0;
        int u=t;
        for(int j=0;j<R;++j){w=(w<<1)|o.rel[u][p];u=o.next(u);}
        auto &v=projected[c[t*M+p]];
        if(v==~0ULL)v=w;
        assert(v==w);
        if(w)tails[w]=1;
    }
    int Vv=tails.size();
    assert(A==1+C+Vv && B==1+R+H);
    assert(C<=H && H<=R*C && Vv<=H && A<=2*B-2*R-1 && B<=1+(C+1)*R && B<=A*R);
    return {o.s,o.d,A,B,C,H,Vv};
}
Machine cycles(int k,V lengths){
    V start(1,1); lengths.insert(lengths.begin(),1);
    int r=lengths.size();
    for(int z:lengths)start.push_back(start.back()+z);
    Machine g(start.back(),k);
    for(int a=0;a<k;++a)g.go(0,a)=a?start[1]:0;
    for(int i=0;i<r;++i)for(int j=0;j<lengths[i];++j){
        int x=start[i]+j;g.out[x]=(j==0);
        g.go(x,0)=start[i]+(j+1)%lengths[i];
        for(int a=1;a<k;++a)g.go(x,a)=start[(i+1)%r];
    }
    return g;
}
Machine split(int h){
    int D=2*h,m=1<<(h+1),even=0;
    for(int i=0;i<D;i+=2)even|=1<<i;
    V ids(1<<D,-1);int count=1;
    for(int x=0;x<(1<<D);++x)if(!(x&even) || !(x&~even))ids[x]=count++;
    assert(count==m);
    Machine g(m,m);
    for(int a=0;a<m;++a)g.go(0,a)=a;
    for(int x=0;x<(1<<D);++x)if(ids[x]>=0){
        g.out[ids[x]]=x&1;
        assert(ids[x>>1]>=0);
        for(int a=0;a<m;++a)g.go(ids[x],a)=ids[x>>1];
    }
    return g;
}
void sample(const string& name,const Machine& g,int s,int d,int a,int b,bool minimal=true){
    if(minimal)assert(g.size()==g.n);
    auto x=check(g);
    assert(x.s==s&&x.d==d&&x.A==a&&x.B==b);
    if(name=="four")assert(x.C==16&&x.H==128&&x.Vv==11);
    cout<<name<<'\t'<<g.k<<'\t'<<g.n<<'\t'<<x.s<<'\t'<<x.d<<'\t'<<x.A<<'\t'<<x.B
        <<'\t'<<x.C<<'\t'<<x.H<<'\t'<<x.Vv<<'\n';
}
int main(){
    cout<<"sample\tk\tm\ts\td\tA\tB\tC\tH\tV\n";
    sample("5,6,10",cycles(2,{5,6,10}),4,30,613,18021);
    sample("5,6,10",cycles(3,{5,6,10}),4,30,613,18021);
    sample("6,5,10",cycles(2,{6,5,10}),4,30,613,18021);
    sample("5,10,15",cycles(2,{5,10,15}),4,30,1198,34851);
    sample("6,8,12,24",cycles(2,{6,8,12,24}),5,24,3112,78446);
    sample("4,6,8",cycles(2,{4,6,8}),4,24,462,11229);
    sample("h1",split(1),2,1,17,21);
    sample("h2",split(2),4,1,49,55);
    sample("h3",split(3),6,1,161,147);
    Machine example(4,2);
    example.delta={0,2,0,1,3,1,0,0};example.out={0,1,0,0};
    sample("four",example,7,1,28,137,false);
    int earlier=0,earlyA=0,earlyB=0;
    cout<<"m\tzero_loop_tables\treachable_tables\tlabelled\tmaxA\tmaxB\tsimultaneous_at_4\n";
    for(int m=1;m<=4;++m){
        int bound=1,reach=0,labelled=0,ma=0,mb=0,both=0;
        for(int i=1;i<2*m;++i)bound*=m;
        Machine g(m,2);g.go(0,0)=0;
        for(int cod=0;cod<bound;++cod){
            int digits=cod;
            for(int i=1;i<2*m;++i){g.delta[i]=digits%m;digits/=m;}
            if(!g.full())continue;
            ++reach;
            for(int bits=0;bits<1<<m;++bits){
                for(int x=0;x<m;++x)g.out[x]=bits>>x&1;
                auto v=check(g);
                ++labelled;
                ma=max(ma,v.A);mb=max(mb,v.B);
                if(m==4 && v.A==28 && v.B==137)++both;
            }
        }
        if(m<4){earlier+=labelled;earlyA=max(earlyA,ma);earlyB=max(earlyB,mb);}
        else assert(bound==16384 && reach==4896 && labelled==78336 && ma==28 && mb==137 && both==48);
        cout<<m<<'\t'<<bound<<'\t'<<reach<<'\t'<<labelled<<'\t'<<ma<<'\t'<<mb<<'\t';
        if(m==4)cout<<both;else cout<<"-";
        cout<<"\n";
    }
    assert(earlier==738 && earlyA==14 && earlyB==41);
    return 0;
}
