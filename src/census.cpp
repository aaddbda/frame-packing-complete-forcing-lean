#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
U bit(int i){return U(1)<<i;}
int pc(U x){return __builtin_popcountll(x);}
int first(U x){return __builtin_ctzll(x);}
struct Solver{
 int t,n,m=0,clr[26]={},edge[26][26]={};
 vector<vector<int>> rot,ends;
 vector<U> inc,frames,pm,adj,faces,rows;
 U ans=0;
 int a,b,c,cl=0,fr=0,fac=0,cf=0;
 void enumerate(U left,U M){
   if(!left){pm.push_back(M);return;}
   int u=first(left);
   for(U w=inc[u];w;w&=w-1){
     int e=first(w),v=ends[e][0]^ends[e][1]^u;
     if(left&bit(v)) enumerate(left^bit(u)^bit(v),M|bit(e));
   }
 }
 int stable(U w){
   if(!w)return 0;
   int i=first(w); w^=bit(i);
   int z=1+stable(w&~adj[i]);
   return z>=pc(w)?z:max(z,stable(w));
 }
 bool solve(U S,U ban,int k,bool full){
   U used=0,B=0;
   int lb=0,best=100;
   for(U r:rows){
     if(r&S)continue;
     U x=r&~ban;
     if(!x)return false;
     if(!(x&used)){used|=x;if(++lb>k)return false;}
     if(pc(x)<best) B=x,best=pc(x);
   }
   if(!B && full){
     // Exact separation. A missed ordered difference is valid at all nodes.
     for(U M:pm){
       U r=S&M;
       for(U N:pm)if(M!=N && !(r&~N)){rows.push_back(M&~N); B=rows.back()&~ban;
         if(!B)return false;
         break;}
       if(B)break;
     }
   }
   if(!B){ans=S;return true;}
   if(!k)return false;
   for(;B;B&=B-1){
     U e=B&-B;
     if(solve(S|e,ban,k-1,full))return true;
     ban|=e;
   }
   return false;
 }
 void run(string s,int id){
   stringstream ss(s);ss>>t; n=2*t-4; assert(t<=23);
   string x; ss>>x; stringstream l(x);
   while(getline(l,x,',')){
     rot.emplace_back();
     for(char ch:x)rot.back().push_back(ch-'a');
   }
   assert(int(rot.size())==t); adj.resize(t);
   for(int i=0;i<t;i++)for(int j:rot[i])if(i<j){
     edge[i][j]=edge[j][i]=m++; adj[i]|=bit(j);adj[j]|=bit(i);
   }
   assert(m==3*n/2 && m<64);ends.resize(m);
   for(int i=0;i<t;i++){
     auto &v=rot[i];U p=0,q=0;
     for(int h=0;h<int(v.size());h++){
       int j=v[h],k=v[(h+1)%v.size()];
       (h%2?q:p)|=bit(edge[i][j]);
       if(i<min(j,k)){
          U w=bit(edge[i][j])|bit(edge[j][k])|bit(edge[k][i]);assert(pc(w)==3);
          for(U z=w;z;z&=z-1)ends[first(z)].push_back(inc.size());
          inc.push_back(w);
       }
     }
     frames.push_back(p);frames.push_back(q);faces.push_back(p|q);
   }
   assert(int(inc.size())==n);for(auto &w:ends)assert(w.size()==2);
   clr[0]=1;clr[rot[0][0]]=2;
   for(int r=0;r<t;r++)for(int i=0;i<t;i++)if(clr[i]){
     auto &v=rot[i];for(size_t h=0;h<v.size();h++){
       int j=v[h],k=v[(h+1)%v.size()];
       if(clr[j])clr[k]=6-clr[i]-clr[j];
     }
   }
   int cnt[4]={};
   for(int i=0;i<t;i++){assert(clr[i]>0);cnt[clr[i]]++;for(int j:rot[i])assert(clr[i]!=clr[j]);}
   sort(cnt+1,cnt+4); a=cnt[3];b=cnt[2];c=cnt[1];
   enumerate(bit(n)-1,0);
   for(U M:pm){
     U w=0;for(int i=0;i<t;i++)if(2*pc(M&faces[i])==pc(faces[i]))w|=bit(i);
     fr=max(fr,pc(w));if(pc(w)>cl)cl=max(cl,stable(w));
   }
   rows=frames;stable_sort(rows.begin(),rows.end(),[](U u,U v){return pc(u)<pc(v);});
   for(fac=2*a+b;!solve(0,0,fac,false);fac++);
   for(cf=fac;!solve(0,0,cf,true);cf++);
   assert(pc(ans)==cf);
   cout<<id<<","<<n<<","<<a<<","<<b<<","<<c<<","<<pm.size()<<","<<cl<<","<<fr<<","<<fac<<","<<cf<<","<<ans;
   for(int k=4;k<=8;k+=2)cout<<","<<count_if(rot.begin(),rot.end(),[k](auto &v){return (int)v.size()==k;});
   cout<<"\n";
 }
};
int main(int argc,char** argv){
 string line;int i=0;
 if(argc!=2){ cerr<<"usage: census diagnostics.csv < triangulations.txt > census.csv\n";return 2; }
 ofstream diag(argv[1]); assert(diag);
 diag<<"id,n,Cl,Fr,cf,F,Af,max_same\n";
 cout<<"id,n,a,b,c,pm,Cl,Fr,fac,cf,S,sq,hex,oct\n";
 while(getline(cin,line)){
  Solver s; s.run(line,++i);
  int f=0,af=0,faf=0;
  for(U m:s.pm){
    int g[2];
    // b=0 forces M by hitting M-N. b=1 anti-forces it by hitting N-M.
    for(int b:{0,1}){
      s.rows.clear();
      for(U a:s.pm)if(a!=m)s.rows.push_back(b?a&~m:m&~a);
      sort(s.rows.begin(),s.rows.end(),[](U x,U y){return pc(x)<pc(y);});
      int cnt=0;
      for(U x:s.rows){
        bool yes=true;
        for(int j=0;j<cnt;j++)if((x&s.rows[j])==s.rows[j]){yes=false;break;}
        if(yes)s.rows[cnt++]=x;
      }
      s.rows.resize(cnt);
      for(g[b]=0; !s.solve(0,0,g[b],false);g[b]++);
    }
    f=max(f,g[0]);af=max(af,g[1]);faf=max(faf,g[0]+g[1]);
  }
  diag<<i<<","<<s.n<<","<<s.cl<<","<<s.fr<<","<<s.cf<<","<<f<<","<<af<<","<<faf<<endl;
 }
}
