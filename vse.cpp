// VANTAGE Sovereign Engine (VSE) 0.1 -- independent bitboard chess engine. Original code.
// Features: bitboards, legal move generation, make/unmake, Zobrist hashing, UCI, iterative deepening,
// PVS alpha-beta, quiescence, transposition table, null-move, LMR, killer/history, aspiration windows,
// tapered evaluation. Not yet: MultiPV, NNUE, tablebases, WASM build (needs Emscripten).
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t U64;
enum{P,N,B,R,Q,K,NONE=6};enum{WHITE,BLACK};
static inline int popcnt(U64 b){return __builtin_popcountll(b);}
static inline int lsb(U64 b){return __builtin_ctzll(b);}
static inline int poplsb(U64&b){int s=lsb(b);b&=b-1;return s;}
static U64 knightA[64],kingA[64],pawnA[2][64],fileM[8],passM[2][64];
static const int BDR[4]={1,1,-1,-1},BDF[4]={1,-1,1,-1},RDR[4]={1,-1,0,0},RDF[4]={0,0,1,-1};
static U64 slide(int sq,U64 occ,const int*dr,const int*df){U64 a=0;for(int d=0;d<4;d++){int r=sq/8+dr[d],f=sq%8+df[d];while(r>=0&&r<8&&f>=0&&f<8){int s=r*8+f;a|=1ULL<<s;if(occ>>s&1)break;r+=dr[d];f+=df[d];}}return a;}
static inline U64 bishopA(int s,U64 o){return slide(s,o,BDR,BDF);}
static inline U64 rookA(int s,U64 o){return slide(s,o,RDR,RDF);}
static U64 zob[12][64],zSide,zCastle[16],zEp[8];
static U64 rng=0x9E3779B97F4A7C15ULL;static U64 rnd(){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;return rng;}
static void initTables(){
 for(int s=0;s<64;s++){int r=s/8,f=s%8;knightA[s]=kingA[s]=0;pawnA[0][s]=pawnA[1][s]=0;
  const int kn[8][2]={{2,1},{1,2},{-1,2},{-2,1},{-2,-1},{-1,-2},{1,-2},{2,-1}};
  for(auto&k:kn){int rr=r+k[0],ff=f+k[1];if(rr>=0&&rr<8&&ff>=0&&ff<8)knightA[s]|=1ULL<<(rr*8+ff);}
  for(int dr=-1;dr<=1;dr++)for(int df=-1;df<=1;df++){if(!dr&&!df)continue;int rr=r+dr,ff=f+df;if(rr>=0&&rr<8&&ff>=0&&ff<8)kingA[s]|=1ULL<<(rr*8+ff);}
  for(int df=-1;df<=1;df+=2){if(f+df>=0&&f+df<8){if(r<7)pawnA[WHITE][s]|=1ULL<<((r+1)*8+f+df);if(r>0)pawnA[BLACK][s]|=1ULL<<((r-1)*8+f+df);}}}
 for(int f=0;f<8;f++){fileM[f]=0;for(int r=0;r<8;r++)fileM[f]|=1ULL<<(r*8+f);}
 for(int s=0;s<64;s++){int r=s/8,f=s%8;passM[0][s]=passM[1][s]=0;for(int ff=max(0,f-1);ff<=min(7,f+1);ff++){for(int rr=r+1;rr<8;rr++)passM[0][s]|=1ULL<<(rr*8+ff);for(int rr=r-1;rr>=0;rr--)passM[1][s]|=1ULL<<(rr*8+ff);}}
 for(int p=0;p<12;p++)for(int s=0;s<64;s++)zob[p][s]=rnd();zSide=rnd();for(int i=0;i<16;i++)zCastle[i]=rnd();for(int i=0;i<8;i++)zEp[i]=rnd();}
struct Move{uint8_t from,to,promo,flag;int score;}; // flag: 1 ep, 2 castle, 4 double push
static inline bool same(const Move&a,const Move&b){return a.from==b.from&&a.to==b.to&&a.promo==b.promo;}
static const Move NOMOVE={0,0,0,0,0};
struct Undo{Move m;int cap,castle,ep,half;U64 key;};
struct Pos{U64 bb[2][6],occ[2],all;int mb[64],side,castle,ep,half,full;U64 key;vector<Undo> st;vector<U64> hist;
 void clear(){memset(bb,0,sizeof bb);occ[0]=occ[1]=all=0;for(int i=0;i<64;i++)mb[i]=12;side=WHITE;castle=0;ep=-1;half=0;full=1;key=0;st.clear();hist.clear();}
 inline void put(int pc,int s){bb[pc/6][pc%6]|=1ULL<<s;occ[pc/6]|=1ULL<<s;all|=1ULL<<s;mb[s]=pc;key^=zob[pc][s];}
 inline void rem(int s){int pc=mb[s];bb[pc/6][pc%6]&=~(1ULL<<s);occ[pc/6]&=~(1ULL<<s);all&=~(1ULL<<s);mb[s]=12;key^=zob[pc][s];}
 U64 attackers(int s,int c)const{return (pawnA[!c][s]&bb[c][P])|(knightA[s]&bb[c][N])|(kingA[s]&bb[c][K])|(bishopA(s,all)&(bb[c][B]|bb[c][Q]))|(rookA(s,all)&(bb[c][R]|bb[c][Q]));}
 bool attacked(int s,int c)const{return attackers(s,c)!=0;}
 bool inCheck(int c)const{return attacked(lsb(bb[c][K]),!c);}
 U64 computeKey()const{U64 k=0;for(int s=0;s<64;s++)if(mb[s]!=12)k^=zob[mb[s]][s];if(side)k^=zSide;k^=zCastle[castle];if(ep>=0)k^=zEp[ep%8];return k;}
 bool setFen(const string&fen){clear();istringstream is(fen);string pl,sd,ca,e;int h=0,f=1;is>>pl>>sd>>ca>>e>>h>>f;int r=7,fl=0;
  for(char ch:pl){if(ch=='/'){r--;fl=0;}else if(isdigit(ch))fl+=ch-'0';else{const string t="PNBRQK";int c=isupper(ch)?WHITE:BLACK;int t2=t.find(toupper(ch));if(t2<0||r<0||fl>7)return false;put(c*6+t2,r*8+fl);fl++;}}
  side=sd=="b"?BLACK:WHITE;castle=0;for(char ch:ca){if(ch=='K')castle|=1;if(ch=='Q')castle|=2;if(ch=='k')castle|=4;if(ch=='q')castle|=8;}
  ep=-1;if(e!="-"&&e.size()==2)ep=(e[1]-'1')*8+(e[0]-'a');half=h;full=f?f:1;if(!bb[0][K]||!bb[1][K])return false;key=computeKey();hist.push_back(key);return true;}
 string fen()const{string s;const char*pc="PNBRQKpnbrqk";for(int r=7;r>=0;r--){int e=0;for(int f=0;f<8;f++){int p=mb[r*8+f];if(p==12)e++;else{if(e){s+=char('0'+e);e=0;}s+=pc[p];}}if(e)s+=char('0'+e);if(r)s+='/';}
  s+=side?" b ":" w ";string c;if(castle&1)c+='K';if(castle&2)c+='Q';if(castle&4)c+='k';if(castle&8)c+='q';s+=c.empty()?"-":c;s+=" ";s+=ep<0?string("-"):string{char('a'+ep%8),char('1'+ep/8)};s+=" "+to_string(half)+" "+to_string(full);return s;}
 void make(const Move&m){int us=side,them=!us,pc=mb[m.from],type=pc%6,cap=mb[m.to];Undo u{m,cap,castle,ep,half,key};
  key^=zCastle[castle];if(ep>=0)key^=zEp[ep%8];half++;if(type==P)half=0;
  if(m.flag&1){int cs=m.to+(us==WHITE?-8:8);u.cap=mb[cs];rem(cs);half=0;}else if(cap!=12){rem(m.to);half=0;}
  rem(m.from);put(m.promo?us*6+m.promo:pc,m.to);
  if(m.flag&2){if(m.to==6){rem(7);put(R,5);}else if(m.to==2){rem(0);put(R,3);}else if(m.to==62){rem(63);put(6+R,61);}else if(m.to==58){rem(56);put(6+R,59);}}
  ep=-1;if(m.flag&4)ep=(m.from+m.to)/2;
  static const int cm[64]={13,15,15,15,12,15,15,14,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,7,15,15,15,3,15,15,11};
  castle&=cm[m.from]&cm[m.to];key^=zCastle[castle];if(ep>=0)key^=zEp[ep%8];side=them;key^=zSide;if(us==BLACK)full++;st.push_back(u);hist.push_back(key);}
 void unmake(){Undo u=st.back();st.pop_back();hist.pop_back();const Move&m=u.m;side^=1;int us=side;if(us==BLACK)full--;
  int moved=m.promo?us*6+P:mb[m.to];rem(m.to);put(moved,m.from);
  if(m.flag&2){if(m.to==6){rem(5);put(R,7);}else if(m.to==2){rem(3);put(R,0);}else if(m.to==62){rem(61);put(6+R,63);}else if(m.to==58){rem(59);put(6+R,56);}}
  if(m.flag&1){int cs=m.to+(us==WHITE?-8:8);put(u.cap,cs);}else if(u.cap!=12)put(u.cap,m.to);
  castle=u.castle;ep=u.ep;half=u.half;key=u.key;}
 void makeNull(){Undo u{NOMOVE,12,castle,ep,half,key};if(ep>=0)key^=zEp[ep%8];ep=-1;side^=1;key^=zSide;half++;st.push_back(u);hist.push_back(key);}
 void unmakeNull(){Undo u=st.back();st.pop_back();hist.pop_back();side^=1;castle=u.castle;ep=u.ep;half=u.half;key=u.key;}
};
static Pos pos;
static void addM(vector<Move>&v,int f,int t,int pr,int fl){v.push_back(Move{(uint8_t)f,(uint8_t)t,(uint8_t)pr,(uint8_t)fl,0});}
static void gen(vector<Move>&v,bool capsOnly){int us=pos.side,them=!us;U64 own=pos.occ[us],opp=pos.occ[them],all=pos.all;
 U64 pw=pos.bb[us][P];int up=us==WHITE?8:-8,rank7=us==WHITE?6:1,start=us==WHITE?1:6;
 while(pw){int s=poplsb(pw);int r=s/8,to=s+up;
  if(!(all>>to&1)){if(r==rank7){addM(v,s,to,Q,0);if(!capsOnly){addM(v,s,to,R,0);addM(v,s,to,B,0);addM(v,s,to,N,0);}}else if(!capsOnly){addM(v,s,to,0,0);if(r==start&&!(all>>(to+up)&1))addM(v,s,to+up,0,4);}}
  U64 ca=pawnA[us][s]&opp;while(ca){int t=poplsb(ca);if(r==rank7){addM(v,s,t,Q,0);addM(v,s,t,R,0);addM(v,s,t,B,0);addM(v,s,t,N,0);}else addM(v,s,t,0,0);}
  if(pos.ep>=0&&(pawnA[us][s]>>pos.ep&1))addM(v,s,pos.ep,0,1);}
 for(int t=N;t<=K;t++){U64 b=pos.bb[us][t];while(b){int s=poplsb(b);U64 a=t==N?knightA[s]:t==B?bishopA(s,all):t==R?rookA(s,all):t==Q?(bishopA(s,all)|rookA(s,all)):kingA[s];a&=capsOnly?opp:~own;while(a){int to=poplsb(a);addM(v,s,to,0,0);}}}
 if(!capsOnly&&!pos.inCheck(us)){if(us==WHITE){if((pos.castle&1)&&!(all&((1ULL<<5)|(1ULL<<6)))&&!pos.attacked(5,BLACK)&&!pos.attacked(6,BLACK))addM(v,4,6,0,2);
   if((pos.castle&2)&&!(all&((1ULL<<1)|(1ULL<<2)|(1ULL<<3)))&&!pos.attacked(3,BLACK)&&!pos.attacked(2,BLACK))addM(v,4,2,0,2);}
  else{if((pos.castle&4)&&!(all&((1ULL<<61)|(1ULL<<62)))&&!pos.attacked(61,WHITE)&&!pos.attacked(62,WHITE))addM(v,60,62,0,2);
   if((pos.castle&8)&&!(all&((1ULL<<57)|(1ULL<<58)|(1ULL<<59)))&&!pos.attacked(59,WHITE)&&!pos.attacked(58,WHITE))addM(v,60,58,0,2);}}}
static bool legalAfter(const Move&m){int us=pos.side;pos.make(m);bool ok=!pos.inCheck(us);pos.unmake();return ok;}
static U64 perft(int d){vector<Move> v;gen(v,false);if(d==1){U64 n=0;for(auto&m:v)if(legalAfter(m))n++;return n;}U64 n=0;for(auto&m:v){int us=pos.side;pos.make(m);if(!pos.inCheck(us))n+=perft(d-1);pos.unmake();}return n;}
// ---------------- evaluation ----------------
static const int MGV[6]={82,337,365,477,1025,0},EGV[6]={94,281,297,512,936,0},PHS[6]={0,1,1,2,4,0};
static const int PMG[6][64]={
{0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,10,10,20,30,30,20,10,10,5,5,10,25,25,10,5,5,0,0,0,20,20,0,0,0,5,-5,-10,0,0,-10,-5,5,5,10,10,-20,-20,10,10,5,0,0,0,0,0,0,0,0},
{-50,-40,-30,-30,-30,-30,-40,-50,-40,-20,0,0,0,0,-20,-40,-30,0,10,15,15,10,0,-30,-30,5,15,20,20,15,5,-30,-30,0,15,20,20,15,0,-30,-30,5,10,15,15,10,5,-30,-40,-20,0,5,5,0,-20,-40,-50,-40,-30,-30,-30,-30,-40,-50},
{-20,-10,-10,-10,-10,-10,-10,-20,-10,0,0,0,0,0,0,-10,-10,0,5,10,10,5,0,-10,-10,5,5,10,10,5,5,-10,-10,0,10,10,10,10,0,-10,-10,10,10,10,10,10,10,-10,-10,5,0,0,0,0,5,-10,-20,-10,-10,-10,-10,-10,-10,-20},
{0,0,0,0,0,0,0,0,5,10,10,10,10,10,10,5,-5,0,0,0,0,0,0,-5,-5,0,0,0,0,0,0,-5,-5,0,0,0,0,0,0,-5,-5,0,0,0,0,0,0,-5,-5,0,0,0,0,0,0,-5,0,0,0,5,5,0,0,0},
{-20,-10,-10,-5,-5,-10,-10,-20,-10,0,0,0,0,0,0,-10,-10,0,5,5,5,5,0,-10,-5,0,5,5,5,5,0,-5,0,0,5,5,5,5,0,-5,-10,5,5,5,5,5,0,-10,-10,0,5,0,0,0,0,-10,-20,-10,-10,-5,-5,-10,-10,-20},
{-30,-40,-40,-50,-50,-40,-40,-30,-30,-40,-40,-50,-50,-40,-40,-30,-30,-40,-40,-50,-50,-40,-40,-30,-30,-40,-40,-50,-50,-40,-40,-30,-20,-30,-30,-40,-40,-30,-30,-20,-10,-20,-20,-20,-20,-20,-20,-10,20,20,0,0,0,0,20,20,20,30,10,0,0,10,30,20}};
static const int PEG[6][64]={
{0,0,0,0,0,0,0,0,80,80,80,80,80,80,80,80,50,50,50,50,50,50,50,50,30,30,30,30,30,30,30,30,20,20,20,20,20,20,20,20,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,0,0,0,0,0,0,0,0},
{-50,-40,-30,-30,-30,-30,-40,-50,-40,-20,0,0,0,0,-20,-40,-30,0,10,15,15,10,0,-30,-30,5,15,20,20,15,5,-30,-30,0,15,20,20,15,0,-30,-30,5,10,15,15,10,5,-30,-40,-20,0,5,5,0,-20,-40,-50,-40,-30,-30,-30,-30,-40,-50},
{-20,-10,-10,-10,-10,-10,-10,-20,-10,0,0,0,0,0,0,-10,-10,0,5,10,10,5,0,-10,-10,5,5,10,10,5,5,-10,-10,0,10,10,10,10,0,-10,-10,10,10,10,10,10,10,-10,-10,5,0,0,0,0,5,-10,-20,-10,-10,-10,-10,-10,-10,-20},
{0,0,0,0,0,0,0,0,5,10,10,10,10,10,10,5,-5,0,0,0,0,0,0,-5,-5,0,0,0,0,0,0,-5,-5,0,0,0,0,0,0,-5,-5,0,0,0,0,0,0,-5,-5,0,0,0,0,0,0,-5,0,0,0,5,5,0,0,0},
{-20,-10,-10,-5,-5,-10,-10,-20,-10,0,0,0,0,0,0,-10,-10,0,5,5,5,5,0,-10,-5,0,5,5,5,5,0,-5,0,0,5,5,5,5,0,-5,-10,5,5,5,5,5,0,-10,-10,0,5,0,0,0,0,-10,-20,-10,-10,-5,-5,-10,-10,-20},
{-50,-40,-30,-20,-20,-30,-40,-50,-30,-20,-10,0,0,-10,-20,-30,-30,-10,20,30,30,20,-10,-30,-30,-10,30,40,40,30,-10,-30,-30,-10,30,40,40,30,-10,-30,-30,-10,20,30,30,20,-10,-30,-30,-30,0,0,0,0,-30,-30,-50,-30,-30,-30,-30,-30,-30,-50}};
static const int PASSMG[8]={0,5,10,20,35,60,90,0};
static int evaluate(){int mg=0,eg=0,ph=0;
 for(int c=0;c<2;c++){int sg=c==WHITE?1:-1;
  for(int t=0;t<6;t++){U64 b=pos.bb[c][t];ph+=popcnt(b)*PHS[t];while(b){int s=poplsb(b);int idx=c==WHITE?(7-s/8)*8+s%8:s;mg+=sg*(MGV[t]+PMG[t][idx]);eg+=sg*(EGV[t]+PEG[t][idx]);}}
  if(popcnt(pos.bb[c][B])>=2){mg+=sg*30;eg+=sg*45;}
  U64 pw=pos.bb[c][P],ep=pos.bb[!c][P],b=pw;
  for(int f=0;f<8;f++){int n=popcnt(pw&fileM[f]);if(n>1){mg-=sg*10*(n-1);eg-=sg*18*(n-1);}if(n){U64 adj=(f>0?fileM[f-1]:0)|(f<7?fileM[f+1]:0);if(!(pw&adj)){mg-=sg*10*n;eg-=sg*14*n;}}}
  while(b){int s=poplsb(b);if(!(passM[c][s]&ep)){int r=c==WHITE?s/8:7-s/8;mg+=sg*PASSMG[r];eg+=sg*(PASSMG[r]*17/10+5);}}
  U64 rk=pos.bb[c][R];while(rk){int s=poplsb(rk);U64 fm=fileM[s%8];if(!(fm&pw)){int v=(fm&ep)?10:20;mg+=sg*v;eg+=sg*(v/2);}}
  int ks=lsb(pos.bb[c][K]);int up=c==WHITE?8:-8,kr=ks/8;if(c==WHITE?kr<2:kr>5){int sh=0;for(int d=-1;d<=1;d++){int s=ks+up+d;if(s>=0&&s<64&&abs((s%8)-(ks%8))<=1&&(pw>>s&1))sh++;}mg+=sg*sh*9;}}
 if(ph>24)ph=24;int sc=(mg*ph+eg*(24-ph))/24;return (pos.side==WHITE?sc:-sc)+10;}
// ---------------- search ----------------
static const int INF=32000,MATE=30000;
struct TTE{U64 key;int16_t score;uint8_t depth,flag;Move best;};
static vector<TTE> tt;static U64 ttMask=0;
static void ttResize(int mb){size_t n=1;while(n*2*sizeof(TTE)<=(size_t)mb*1024*1024)n*=2;tt.assign(n,TTE{0,0,0,0,NOMOVE});ttMask=n-1;}
static U64 nodes;static bool stopFlag;static chrono::steady_clock::time_point t0;static long long limitMs;static int maxDepth;
static Move killers[128][2];static int history[2][64][64];static Move pvT[128][128];static int pvLen[128];
static long long elapsed(){return chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now()-t0).count();}
static inline void checkTime(){if((nodes&2047)==0&&limitMs>0&&elapsed()>=limitMs)stopFlag=true;}
static int lmr[64][64];
static bool insufficient(){if(pos.bb[0][P]|pos.bb[1][P]|pos.bb[0][R]|pos.bb[1][R]|pos.bb[0][Q]|pos.bb[1][Q])return false;int m=popcnt(pos.bb[0][N]|pos.bb[0][B]|pos.bb[1][N]|pos.bb[1][B]);return m<=1;}
static bool isRep(){int n=pos.hist.size();int lim=min(pos.half,n-1);for(int i=2;i<=lim;i+=2)if(pos.hist[n-1-i]==pos.key)return true;return false;}
static inline int mvv(int victim,int att){return victim*10-att;}
static void scoreMoves(vector<Move>&v,const Move&ttm,int ply){for(auto&m:v){int pc=pos.mb[m.from]%6,cap=m.flag&1?P:(pos.mb[m.to]==12?-1:pos.mb[m.to]%6);
  if(!(ttm.from==0&&ttm.to==0)&&same(m,ttm))m.score=1000000;else if(cap>=0||m.promo)m.score=500000+mvv(cap<0?0:cap,pc)+(m.promo?m.promo*10:0);
  else if(same(m,killers[ply][0]))m.score=400000;else if(same(m,killers[ply][1]))m.score=390000;else m.score=history[pos.side][m.from][m.to];}
 sort(v.begin(),v.end(),[](const Move&a,const Move&b){return a.score>b.score;});}
static int qsearch(int alpha,int beta,int ply){nodes++;checkTime();if(stopFlag)return 0;if(ply>=120)return evaluate();
 int stand=evaluate();if(stand>=beta)return stand;if(stand>alpha)alpha=stand;
 vector<Move> v;gen(v,true);scoreMoves(v,NOMOVE,ply);
 for(auto&m:v){int cap=m.flag&1?P:(pos.mb[m.to]==12?-1:pos.mb[m.to]%6);static const int val[6]={100,320,330,500,900,0};if(cap>=0&&!m.promo&&stand+val[cap]+200<alpha)continue;
  int us=pos.side;pos.make(m);if(pos.inCheck(us)){pos.unmake();continue;}int sc=-qsearch(-beta,-alpha,ply+1);pos.unmake();if(stopFlag)return 0;
  if(sc>=beta)return sc;if(sc>alpha)alpha=sc;}
 return alpha;}
static int search(int depth,int alpha,int beta,int ply,bool nullOk){
 pvLen[ply]=0;bool pvNode=beta-alpha>1;int us=pos.side;bool chk=pos.inCheck(us);
 if(ply>0){if(pos.half>=100||isRep()||insufficient())return 0;}
 if(chk&&ply<100)depth++;
 if(depth<=0)return qsearch(alpha,beta,ply);
 nodes++;checkTime();if(stopFlag)return 0;if(ply>=120)return evaluate();
 TTE&e=tt[pos.key&ttMask];Move ttm=NOMOVE;if(e.key==pos.key){ttm=e.best;if(ply>0&&!pvNode&&e.depth>=depth){int s=e.score;if(s>MATE-200)s-=ply;else if(s<-MATE+200)s+=ply;
   if(e.flag==0||(e.flag==1&&s>=beta)||(e.flag==2&&s<=alpha))return s;}}
 int eval=chk?-INF:evaluate();
 if(!pvNode&&!chk&&beta<MATE-200&&alpha>-MATE+200){
  if(depth<=3&&eval-110*depth>=beta)return eval;
  if(nullOk&&depth>=3&&eval>=beta&&(pos.occ[us]&~(pos.bb[us][P]|pos.bb[us][K]))){pos.makeNull();int sc=-search(depth-1-(2+depth/6),-beta,-beta+1,ply+1,false);pos.unmakeNull();if(stopFlag)return 0;if(sc>=beta)return beta;}}
 vector<Move> v;gen(v,false);scoreMoves(v,ttm,ply);
 int best=-INF,legal=0,a0=alpha;Move bm=NOMOVE;
 for(size_t i=0;i<v.size();i++){Move&m=v[i];bool quiet=!(m.flag&1)&&pos.mb[m.to]==12&&!m.promo;pos.make(m);if(pos.inCheck(us)){pos.unmake();continue;}legal++;
  bool givesChk=pos.inCheck(!us);
  if(!pvNode&&!chk&&quiet&&!givesChk&&legal>1&&depth<=3&&best>-MATE+200){if(legal>3+depth*depth||eval+120*depth+40<=alpha){pos.unmake();continue;}}
  int sc;if(legal==1)sc=-search(depth-1,-beta,-alpha,ply+1,true);
  else{int r=0;if(depth>=3&&quiet&&!chk){r=lmr[min(depth,63)][min(legal,63)]-(pvNode?1:0);if(givesChk)r--;if(r<0)r=0;if(r>depth-2)r=depth-2;}
   sc=-search(depth-1-r,-alpha-1,-alpha,ply+1,true);if(sc>alpha&&r)sc=-search(depth-1,-alpha-1,-alpha,ply+1,true);if(sc>alpha&&sc<beta)sc=-search(depth-1,-beta,-alpha,ply+1,true);}
  pos.unmake();if(stopFlag)return 0;
  if(sc>best){best=sc;bm=m;if(sc>alpha){alpha=sc;pvT[ply][0]=m;for(int j=0;j<pvLen[ply+1];j++)pvT[ply][j+1]=pvT[ply+1][j];pvLen[ply]=pvLen[ply+1]+1;
    if(alpha>=beta){if(quiet){if(!same(killers[ply][0],m)){killers[ply][1]=killers[ply][0];killers[ply][0]=m;}history[us][m.from][m.to]+=depth*depth;}break;}}}}
 if(!legal)return chk?-MATE+ply:0;
 e.key=pos.key;e.depth=depth;e.flag=best<=a0?2:best>=beta?1:0;e.best=bm;int s=best;if(s>MATE-200)s+=ply;else if(s<-MATE+200)s-=ply;e.score=s;
 return best;}
static string mstr(const Move&m){string s;s+=char('a'+m.from%8);s+=char('1'+m.from/8);s+=char('a'+m.to%8);s+=char('1'+m.to/8);if(m.promo)s+="nbrq"[m.promo-1];return s;}
static string lastBest;
static Move think(int maxD,long long ms,bool quiet=false){t0=chrono::steady_clock::now();limitMs=ms;stopFlag=false;nodes=0;memset(killers,0,sizeof killers);memset(history,0,sizeof history);
 vector<Move> root;gen(root,false);vector<Move> lg;for(auto&m:root)if(legalAfter(m))lg.push_back(m);if(lg.empty())return NOMOVE;Move best=lg[0];int prev=0;
 for(int d=1;d<=maxD;d++){int alpha=-INF,beta=INF,w=40;if(d>=4){alpha=prev-w;beta=prev+w;}int sc;
  while(true){sc=search(d,alpha,beta,0,false);if(stopFlag)break;if(sc<=alpha){alpha=max(-INF,alpha-w*4);w*=2;}else if(sc>=beta){beta=min(INF,beta+w*4);w*=2;}else break;}
  if(stopFlag&&d>1)break;if(pvLen[0]>0)best=pvT[0][0];prev=sc;
  if(!quiet){long long t=max(1LL,elapsed());printf("info depth %d score ",d);if(abs(sc)>MATE-200)printf("mate %d",(sc>0?(MATE-sc+1)/2:-(MATE+sc+1)/2));else printf("cp %d",sc);
   printf(" nodes %llu nps %llu time %lld pv",(unsigned long long)nodes,(unsigned long long)(nodes*1000/t),t);for(int i=0;i<pvLen[0];i++)printf(" %s",mstr(pvT[0][i]).c_str());printf("\n");fflush(stdout);}
  if(abs(sc)>MATE-200&&d>=3)break;}
 return best;}
static bool parseMove(const string&s,Move&out){vector<Move> v;gen(v,false);for(auto&m:v){if(mstr(m)==s&&legalAfter(m)){out=m;return true;}}return false;}
static void uci(){string line;ttResize(32);
 while(getline(cin,line)){istringstream is(line);string c;is>>c;
  if(c=="uci"){puts("id name VANTAGE Sovereign Engine 0.1");puts("id author VANTAGE");puts("option name Hash type spin default 32 min 1 max 1024");puts("uciok");}
  else if(c=="isready")puts("readyok");
  else if(c=="ucinewgame"){fill(tt.begin(),tt.end(),TTE{0,0,0,0,NOMOVE});pos.setFen("rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1");}
  else if(c=="setoption"){string n,nm,v;is>>n>>nm;string x;is>>x>>v;if(nm=="Hash")ttResize(max(1,atoi(v.c_str())));}
  else if(c=="position"){string t;is>>t;if(t=="startpos")pos.setFen("rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1");else if(t=="fen"){string f,w;while(is>>w&&w!="moves")f+=w+" ";pos.setFen(f);if(w=="moves"){string m;while(is>>m){Move mv;if(parseMove(m,mv))pos.make(mv);}}fflush(stdout);continue;}
   string w;if(is>>w&&w=="moves"){string m;while(is>>m){Move mv;if(parseMove(m,mv))pos.make(mv);}}}
  else if(c=="go"){long long wt=-1,bt=-1,wi=0,bi=0,mt=-1;int dp=64,mtg=30;string w;while(is>>w){if(w=="wtime")is>>wt;else if(w=="btime")is>>bt;else if(w=="winc")is>>wi;else if(w=="binc")is>>bi;else if(w=="movetime")is>>mt;else if(w=="depth")is>>dp;else if(w=="movestogo")is>>mtg;}
   long long ms=0;if(mt>0)ms=mt;else if(wt>=0||bt>=0){long long t=pos.side==WHITE?wt:bt,inc=pos.side==WHITE?wi:bi;ms=max(10LL,t/max(1,mtg)+inc/2);}
   Move b=think(dp,ms);if(b.from==0&&b.to==0&&b.flag==0)puts("bestmove 0000");else printf("bestmove %s\n",mstr(b).c_str());fflush(stdout);}
  else if(c=="perft"){int d=1;is>>d;auto s=chrono::steady_clock::now();U64 n=perft(d);double t=chrono::duration<double>(chrono::steady_clock::now()-s).count();printf("perft %d nodes %llu time %.3f nps %.0f\n",d,(unsigned long long)n,t,n/max(t,1e-9));fflush(stdout);}
  else if(c=="bench"){int d=10;is>>d;const char*fens[]={"rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1","r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1","8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8 w - - 0 1","r1bq1rk1/ppp2ppp/2np1n2/2b1p3/2B1P3/2NP1N2/PPP2PPP/R1BQ1RK1 w - - 0 7","r4rk1/1pp1qppp/p1np1n2/2b1p1B1/2B1P1b1/P1NP1N2/1PP1QPPP/R4RK1 w - - 0 10"};
   U64 tot=0;auto s=chrono::steady_clock::now();for(auto f:fens){pos.setFen(f);fill(tt.begin(),tt.end(),TTE{0,0,0,0,NOMOVE});think(d,0,true);tot+=nodes;}
   double t=chrono::duration<double>(chrono::steady_clock::now()-s).count();printf("bench depth %d nodes %llu time %.3f nps %.0f\n",d,(unsigned long long)tot,t,tot/t);fflush(stdout);}
  else if(c=="quit")return;}}

// ---- one-time setup shared by the UCI front end and the C interface ----
static bool booted=false;
static void boot(){if(booted)return;booted=true;initTables();for(int d=1;d<64;d++)for(int m=1;m<64;m++)lmr[d][m]=(int)(0.7+log((double)d)*log((double)m)/2.2);ttResize(32);
 pos.setFen("rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1");}
// ---- C interface (used by the browser/WASM build and by tests through ctypes) ----
#ifdef VSE_LIB
extern "C" {
int vse_set_fen(const char*f){boot();return pos.setFen(f)?1:0;}
int vse_apply_uci(const char*m){boot();Move mv;if(!parseMove(m,mv))return 0;pos.make(mv);return 1;}
const char* vse_best(int ms){boot();Move b=think(64,ms,true);static string out;out="bestmove "+((b.from==0&&b.to==0&&b.flag==0)?string("0000"):mstr(b));return out.c_str();}
unsigned long long vse_nodes(){return nodes;}
int vse_legal_count(){boot();vector<Move> v;gen(v,false);int n=0;for(auto&m:v)if(legalAfter(m))n++;return n;}
}
#else
int main(){boot();uci();return 0;}
#endif

