import{mkdirSync as md,readdirSync as rd,readFileSync as rf,writeFileSync as wf}from'node:fs';
import{join}from'node:path';
function pp(t){
const ls=t.trim().split('\n'),[W,H]=ls[0].trim().split(/\s+/).map(Number),
p=s=>(s=s.trim())==='0'||!s?[]:s.split(/\s+/).map(Number),rows=[],cols=[];
for(let y=0;y<H;y++)rows.push(p(ls[1+y]??'0'));
for(let x=0;x<W;x++)cols.push(p(ls[1+H+x]??'0'));
return{W,H,rows,cols};
}
function mp(pz){
const{W,H,rows,cols}=pz,N=W*H,mL=Math.max(W,H,1);
let mK=0;for(const c of rows)if(c.length>mK)mK=c.length;for(const c of cols)if(c.length>mK)mK=c.length;
const SM=mL+1,p1=new Int32Array(SM),p2=new Int32Array(SM),df=new Int32Array(SM),
mS=new Int32Array(mK+1),xS=new Int32Array(mK+1),fw=new Uint8Array((mK+1)*SM),bw=new Uint8Array((mK+1)*SM),
lb=new Int8Array(mL),c0=new Uint8Array(mL);
function sl(cl,L){
const K=cl.length;
if(!K){let ch=0;for(let p=0;p<L;p++){if(lb[p]===1)return-1;if(!lb[p]){lb[p]=2;ch++;}}return ch;}
p1[0]=p2[0]=0;
for(let p=0;p<L;p++){const v=lb[p];p1[p+1]=p1[p]+(v===1?1:0);p2[p+1]=p2[p]+(v===2?1:0);}
mS[0]=0;for(let j=1;j<K;j++)mS[j]=mS[j-1]+cl[j-1]+1;
xS[K-1]=L-cl[K-1];for(let j=K-2;j>=0;j--)xS[j]=xS[j+1]-cl[j]-1;
if(mS[K-1]>xS[K-1])return-1;
const S=L+1,f0=xS[0];let o0=1;
for(let i=0;i<=f0;i++){if(p1[i])o0=0;fw[i]=o0;}
for(let j=0;j<K;j++){
const b=cl[j],rO=(j+1)*S,pO=j*S,lo=mS[j]+b,hi=j<K-1?xS[j+1]-1:L;fw[rO+lo-1]=0;
for(let i=lo;i<=hi;i++){
let ok=lb[i-1]!==1?fw[rO+i-1]:0;
if(!ok&&p2[i]===p2[i-b]){if(!j){if(!p1[i-b])ok=1;}else{const s=i-b-1;if(s>=0&&lb[s]!==1&&fw[pO+s])ok=1;}}
fw[rO+i]=ok;
}}
if(!fw[K*S+L])return-1;
const pL=p1[L],lO=K*S,bL=mS[K-1]+cl[K-1];let oK=1;
for(let i=L;i>=bL;i--){if(p1[i]!==pL)oK=0;bw[lO+i]=oK;}
for(let j=K-1;j>=0;j--){
const b=cl[j],rO=j*S,nO=(j+1)*S,hi=xS[j],lo=j?mS[j-1]+cl[j-1]+1:0;bw[rO+hi+1]=0;
for(let i=hi;i>=lo;i--){
let ok=i<L&&lb[i]!==1?bw[rO+i+1]:0;
if(!ok&&p2[i+b]===p2[i]){if(j===K-1){if(p1[i+b]===pL)ok=1;}else{const s=i+b;if(s<L&&lb[s]!==1&&bw[nO+s+1])ok=1;}}
bw[rO+i]=ok;
}}
df.fill(0,0,L+1);
for(let j=0;j<K;j++){
const b=cl[j],pO=j*S,nO=(j+1)*S,hi=xS[j];
for(let s=mS[j];s<=hi;s++){
if(p2[s+b]!==p2[s])continue;
if(!j){if(p1[s])continue;}else if(!s||lb[s-1]===1||!fw[pO+s-1])continue;
if(j===K-1){if(p1[s+b]!==pL)continue;}else if(s+b>=L||lb[s+b]===1||!bw[nO+s+b+1])continue;
df[s]++;df[s+b]--;
}}
c0.fill(0,0,L);
for(let j=0;j<=K;j++){const off=j*S,lo=j?mS[j-1]+cl[j-1]:0,hi=j===K?L-1:xS[j]-1;for(let p=lo;p<=hi;p++)if(fw[off+p]&&bw[off+p+1])c0[p]=1;}
let run=0,ch=0;
for(let p=0;p<L;p++){
run+=df[p];const cur=lb[p],f=run>0,e=c0[p]===1;
if(cur===1){if(!f)return-1;}else if(cur===2){if(!e)return-1;}
else if(f&&!e){lb[p]=1;ch++;}else if(!f&&e){lb[p]=2;ch++;}else if(!f&&!e)return-1;
}
return ch;
}
const dR=new Uint8Array(H),dC=new Uint8Array(W),qM=W+H+1,q=new Int32Array(qM);
function prop(g,all,seed,co){
dR.fill(0);dC.fill(0);let qh=0,qt=0;
if(all){for(let y=0;y<H;y++){dR[y]=1;q[qt++]=y;}for(let x=0;x<W;x++){dC[x]=1;q[qt++]=H+x;}}
else if(seed>=0){const y=(seed/W)|0,x=seed-y*W;dR[y]=1;q[qt++]=y;dC[x]=1;q[qt++]=H+x;}
while(qh!==qt){
const it=q[qh++];if(qh===qM)qh=0;
if(it<H){
const y=it,bs=y*W;dR[y]=0;for(let x=0;x<W;x++)lb[x]=g[bs+x];
const r=sl(rows[y],W);if(r<0)return false;
if(r>0)for(let x=0;x<W;x++){const idx=bs+x;if(!g[idx]&&lb[x]){g[idx]=lb[x];if(co)co.push(idx);if(!dC[x]){dC[x]=1;q[qt++]=H+x;if(qt===qM)qt=0;}}}
}else{
const x=it-H;dC[x]=0;for(let y=0;y<H;y++)lb[y]=g[y*W+x];
const r=sl(cols[x],H);if(r<0)return false;
if(r>0)for(let y=0;y<H;y++){const idx=y*W+x;if(!g[idx]&&lb[y]){g[idx]=lb[y];if(co)co.push(idx);if(!dR[y]){dR[y]=1;q[qt++]=y;if(qt===qM)qt=0;}}}
}}
return true;
}
function enc(g,dp){
const ex=[],lt=(i,v)=>(i<<1)|(v===1?0:1);
if(dp)for(let i=0;i<N;i++){
if(g[i])continue;
const t1=g.slice(),c1=[];t1[i]=1;if(!prop(t1,false,i,c1)){g[i]=2;prop(g,false,i,null);continue;}
const t2=g.slice(),c2=[];t2[i]=2;if(!prop(t2,false,i,c2)){g[i]=1;prop(g,false,i,null);continue;}
for(const qI of c1){if(t2[qI]===t1[qI]&&!g[qI]){g[qI]=t1[qI];prop(g,false,qI,null);}else ex.push([lt(i,1)^1,lt(qI,t1[qI])]);}
for(const qI of c2)if(!g[qI])ex.push([lt(i,2)^1,lt(qI,t2[qI])]);
}
let rem=0;for(let i=0;i<N;i++)if(g[i])ex.push([lt(i,g[i])]);else rem++;
if(!rem)return{solved:true,g};
let nV=N;const cl=ex,ps=v=>v*2,ng=v=>v*2+1,iP=[],iA=[];
for(let y=0;y<H;y++){
const rS=rows[y].reduce((a,b)=>a+b,0),rK=W-(rS+Math.max(0,rows[y].length-1));
for(let x=0;x<W;x++){const cS=cols[x].reduce((a,b)=>a+b,0),cK=H-(cS+Math.max(0,cols[x].length-1));iP.push((rS/W+cS/H)>=1?1:-1);iA.push(1/(1+Math.min(rK,cK)));}
}
const li=[],pr=(cs,L,cf)=>{
const K=cs.length;if(!K){for(let p=0;p<L;p++)cl.push([ng(cf(p))]);return;}
const m=new Int32Array(K),x=new Int32Array(K);
m[0]=0;for(let j=1;j<K;j++)m[j]=m[j-1]+cs[j-1]+1;
x[K-1]=L-cs[K-1];for(let j=K-2;j>=0;j--)x[j]=x[j+1]-cs[j]-1;
const sk=x[0]-m[0],bA=new Int32Array(K);
for(let j=0;j<K;j++){bA[j]=nV;const cnt=x[j]-m[j],md=(m[j]+x[j])>>1;for(let s=m[j];s<x[j];s++){iP.push(s>=md?1:-1);iA.push(.5/(1+sk));}if(cnt>0)nV+=cnt;}
li.push({cs,L,cf,m,x,bA});
};
for(let y=0;y<H;y++)pr(rows[y],W,x=>y*W+x);
for(let x=0;x<W;x++)pr(cols[x],H,y=>y*W+x);
for(const{cs,L,cf,m,x,bA}of li){
const K=cs.length,lA=(j,s,n)=>s<m[j]?(n?-2:-1):s>=x[j]?(n?-1:-2):(n?ng(bA[j]+s-m[j]):ps(bA[j]+s-m[j])),
aR=ls=>{const o=[];for(const l of ls){if(l===-2)return;if(l!==-1)o.push(l);}cl.push(o);};
for(let j=0;j<K;j++)for(let s=m[j];s<x[j]-1;s++)aR([lA(j,s,true),lA(j,s+1,false)]);
for(let j=0;j<K-1;j++){const b=cs[j];for(let s=m[j+1];s<x[j+1];s++)aR([lA(j+1,s,true),lA(j,s-b-1,false)]);}
for(let j=0;j<K;j++){const b=cs[j],hi=x[j]+b-1;for(let p=m[j];p<=hi;p++)aR([lA(j,p,true),lA(j,p-b,false),ps(cf(p))]);}
for(let p=0;p<L;p++){
const cv=cf(p);aR([ng(cv),lA(0,p,false)]);
for(let j=1;j<K;j++)aR([ng(cv),lA(j-1,p-cs[j-1],true),lA(j,p,false)]);
aR([ng(cv),lA(K-1,p-cs[K-1],true)]);
}}
return{solved:false,g,nV,cl,eA:nV,iP,iA};
}
return{prop,enc};
}
function sc(nV,iC,bE,iP,iA,mW){
const val=new Int8Array(nV),lvl=new Int32Array(nV),rsn=new Int32Array(nV).fill(-1),
ph=Int8Array.from(iP),act=Float64Array.from(iA),tr=new Int32Array(nV),tL=new Int32Array(nV),
M2=nV*2,sb=new Array(M2),wH=new Int32Array(M2).fill(-1),lH=new Int32Array(M2).fill(-1);
let aI=1,tN=0,tLN=0,bQ=0,lQ=0,wP=new Int32Array((iC.length*2+131072)*3),wF=-1,wT=0,
lP=new Int32Array(65536),lT=0,cM=new Int32Array(iC.length*5+65536),cT=0,cId=0,cAI=1;
const mCC=iC.length+((mW/500)|0)+65536,cP=new Int32Array(mCC),cA=new Float64Array(mCC),lIds=[],
aW=(lt,cid,blk)=>{let idx;if(wF>=0){idx=wF;wF=wP[idx+2];}else{if(wT+3>wP.length){const n=new Int32Array(wP.length*2);n.set(wP);wP=n;}idx=wT;wT+=3;}wP[idx]=cid;wP[idx+1]=blk;wP[idx+2]=wH[lt];wH[lt]=idx;},
aLB=(lt,imp)=>{if(lT+2>lP.length){const n=new Int32Array(lP.length*2);n.set(lP);lP=n;}const idx=lT;lT+=2;lP[idx]=imp;lP[idx+1]=lH[lt];lH[lt]=idx;},
alC=(ls,lbd)=>{const nd=2+ls.length;if(cT+nd>cM.length){const n=new Int32Array(cM.length*2+nd);n.set(cM);cM=n;}const ptr=cT;cM[ptr]=ls.length;cM[ptr+1]=lbd;for(let i=0;i<ls.length;i++)cM[ptr+2+i]=ls[i];cT+=nd;const cid=cId++;cP[cid]=ptr;cA[cid]=cAI;return cid;};
for(const raw of iC){
const ls=[];let sat=false;
for(const l of raw){if(ls.includes(l))continue;if(ls.includes(l^1)){sat=true;break;}ls.push(l);}
if(sat)continue;if(!ls.length)return{val:null,work:0};
if(ls.length===1){const l=ls[0],v=l>>1,s=1-((l&1)<<1);if(val[v]===-s)return{val:null,work:0};if(!val[v]){val[v]=s;lvl[v]=0;rsn[v]=-1;ph[v]=s;tr[tN++]=v;}}
else if(ls.length===2){const[a,b]=ls;(sb[a^1]||(sb[a^1]=[])).push(b);(sb[b^1]||(sb[b^1]=[])).push(a);}
else{const cid=alC(ls,0);aW(ls[0]^1,cid,ls[1]);aW(ls[1]^1,cid,ls[0]);}
}
const iT=cT,bO=new Int32Array(M2+1);let bT=0;
for(let l=0;l<M2;l++){bO[l]=bT;if(sb[l])bT+=sb[l].length;}bO[M2]=bT;
const bF=new Int32Array(bT);
for(let l=0;l<M2;l++){const s=sb[l];if(!s)continue;for(let k=0;k<s.length;k++)bF[bO[l]+k]=s[k];sb[l]=undefined;}
let cCid=-1,cBA=-1,cBB=-1,wk=0;
function prop(){
while(bQ<tN||lQ<tN){
while(bQ<tN){
const v=tr[bQ++],pL=(v<<1)|(val[v]===1?0:1),fL=pL^1,rV=-(fL+2),bS=bO[pL],bEn=bO[pL+1];wk+=1+(bEn-bS);
for(let i=bS;i<bEn;i++){const imp=bF[i],iv=imp>>1,is=1-((imp&1)<<1),cur=val[iv];if(!cur){val[iv]=is;lvl[iv]=tLN;rsn[iv]=rV;ph[iv]=is;tr[tN++]=iv;}else if(cur===-is){cCid=-1;cBA=fL;cBB=imp;return true;}}
let li=lH[pL];
while(li>=0){wk++;const imp=lP[li],iv=imp>>1,is=1-((imp&1)<<1),cur=val[iv];if(!cur){val[iv]=is;lvl[iv]=tLN;rsn[iv]=rV;ph[iv]=is;tr[tN++]=iv;}else if(cur===-is){cCid=-1;cBA=fL;cBB=imp;return true;}li=lP[li+1];}
}
if(lQ<tN){
const v=tr[lQ++],pL=(v<<1)|(val[v]===1?0:1),fL=pL^1;let pv=-1,ci=wH[pL];wk++;
while(ci>=0){
wk+=2;const blk=wP[ci+1],nx=wP[ci+2];
if(val[blk>>1]===1-((blk&1)<<1)){pv=ci;ci=nx;continue;}
const cid=wP[ci],ptr=cP[cid];
if(ptr<0){if(pv<0)wH[pL]=nx;else wP[pv+2]=nx;wP[ci+2]=wF;wF=ci;ci=nx;continue;}
const len=cM[ptr],bs=ptr+2;
if(cM[bs]===fL){cM[bs]=cM[bs+1];cM[bs+1]=fL;}
const c0=cM[bs],v0=c0>>1,s0=1-((c0&1)<<1);
if(val[v0]===s0){wP[ci+1]=c0;pv=ci;ci=nx;continue;}
let fd=false;
for(let k=2;k<len;k++){wk++;const lk=cM[bs+k];if(val[lk>>1]!==((lk&1)?1:-1)){cM[bs+1]=lk;cM[bs+k]=fL;if(pv<0)wH[pL]=nx;else wP[pv+2]=nx;const nl=lk^1;wP[ci+1]=c0;wP[ci+2]=wH[nl];wH[nl]=ci;fd=true;break;}}
if(fd){ci=nx;continue;}
wP[ci+1]=c0;
if(val[v0]===-s0){cCid=cid;return true;}
val[v0]=s0;lvl[v0]=tLN;rsn[v0]=cid;ph[v0]=s0;tr[tN++]=v0;pv=ci;ci=nx;
}}}
return false;
}
const hp=new Int32Array(bE),hP=new Int32Array(nV).fill(-1);let hS=bE;
for(let i=0;i<bE;i++){hp[i]=i;hP[i]=i;}
const sw=(i,j)=>{const a=hp[i],b=hp[j];hp[i]=b;hp[j]=a;hP[a]=j;hP[b]=i;},
hU=i=>{while(i>0){const p=(i-1)>>1;if(act[hp[i]]>act[hp[p]]){sw(i,p);i=p;}else break;}},
hD=i=>{while(true){let l=i*2+1,r=l+1,m=i;if(l<hS&&act[hp[l]]>act[hp[m]])m=l;if(r<hS&&act[hp[r]]>act[hp[m]])m=r;if(m===i)break;sw(i,m);i=m;}},
bmp=v=>{act[v]+=aI;if(act[v]>1e100){for(let i=0;i<nV;i++)act[i]*=1e-100;aI*=1e-100;}if(v<bE&&hP[v]>=0)hU(hP[v]);},
ins=v=>{if(v<bE&&hP[v]<0){hp[hS]=v;hP[v]=hS;hS++;hU(hS-1);}},
pop=()=>{while(hS>0){const v=hp[0];hS--;if(hS>0){const lt=hp[hS];hp[0]=lt;hP[lt]=0;hD(0);}hP[v]=-1;if(!val[v])return v;}return-1;};
for(let i=(bE>>1)-1;i>=0;i--)hD(i);
const sn=new Uint8Array(nV),lS=new Int32Array(nV),mSt=[],tC=[];let lSt=0;
function isRed(q,aL){
mSt.length=0;mSt.push(q);const t0=tC.length;
const chk=r=>{if(!sn[r]&&lvl[r]>0){if((aL&(1<<(lvl[r]&31)))&&rsn[r]!==-1){sn[r]=1;mSt.push(r);tC.push(r);return true;}return false;}return true;};
while(mSt.length>0){
const u=mSt.pop(),ru=rsn[u];
if(ru<=-2){if(!chk((-(ru+2))>>1)){while(tC.length>t0)sn[tC.pop()]=0;return false;}}
else{const ptr=cP[ru],len=cM[ptr],bs=ptr+2;for(let k=1;k<len;k++)if(!chk(cM[bs+k]>>1)){while(tC.length>t0)sn[tC.pop()]=0;return false;}}
}
return true;
}
function anz(){
const cL=tLN,rL=[0];let pC=0,p=-1,idx=tN-1,ft=true;tC.length=0;
const addL=l=>{const q=l>>1;if(!sn[q]&&lvl[q]>0){sn[q]=1;bmp(q);if(lvl[q]>=cL)pC++;else{rL.push(l);tC.push(q);}}};
while(true){
const rp=ft?cCid:rsn[p];
if(ft&&cCid<0){addL(cBA);addL(cBB);}
else if(!ft&&rp<=-2)addL(-(rp+2));
else{if(!ft&&cM[cP[rp]+1]>0)cA[rp]+=cAI;const ptr=cP[rp],len=cM[ptr],bs=ptr+2;for(let k=ft?0:1;k<len;k++)addL(cM[bs+k]);}
ft=false;while(!sn[tr[idx]])idx--;p=tr[idx--];sn[p]=0;pC--;if(pC<=0)break;
}
rL[0]=(p<<1)|(val[p]===1?1:0);
let aL=0;for(let k=1;k<rL.length;k++)aL|=1<<(lvl[rL[k]>>1]&31);
const lr=[rL[0]];for(let k=1;k<rL.length;k++){const q=rL[k]>>1;if(rsn[q]===-1||!isRed(q,aL))lr.push(rL[k]);}
for(let k=0;k<tC.length;k++)sn[tC[k]]=0;
let bL=0,lbd=1;
if(lr.length>1){
let mI=1;lSt++;lS[lvl[lr[0]>>1]]=lSt;
for(let k=1;k<lr.length;k++){const lv=lvl[lr[k]>>1];if(lv>lvl[lr[mI]>>1])mI=k;if(lS[lv]!==lSt){lS[lv]=lSt;lbd++;}}
const t=lr[1];lr[1]=lr[mI];lr[mI]=t;bL=lvl[lr[1]>>1];
}
return{lr,bL,lbd};
}
function cu(lv){if(tLN<=lv)return;const tg=tL[lv];for(let i=tN-1;i>=tg;i--){const v=tr[i];val[v]=0;rsn[v]=-1;ins(v);}tN=tg;bQ=tg;lQ=tg;tLN=lv;}
function rDB(){
const kp=[],dr=[];
for(const cid of lIds){const ptr=cP[cid];if(ptr<0)continue;if(cM[ptr+1]<=3){kp.push(cid);continue;}const c0=cM[ptr+2]>>1;if(val[c0]&&rsn[c0]===cid){kp.push(cid);continue;}dr.push(cid);}
dr.sort((a,b)=>cM[cP[a]+1]-cM[cP[b]+1]||cA[b]-cA[a]);
const h=dr.length>>1;for(let i=0;i<h;i++)kp.push(dr[i]);for(let i=h;i<dr.length;i++)cP[dr[i]]=-1;
lIds.length=0;for(const x of kp)lIds.push(x);lIds.sort((a,b)=>a-b);
let w=iT;for(const cid of lIds){const oP=cP[cid],n=2+cM[oP];if(oP!==w)for(let i=0;i<n;i++)cM[w+i]=cM[oP+i];cP[cid]=w;w+=n;}cT=w;
}
let cf=0,nR=2000,sR=0,fE=0,sE=0;
while(wk<mW&&cId<mCC-2){
if(prop()){
cf++;sR++;wk+=1000;if(!tLN)return{val:null,work:wk};
const{lr,bL,lbd}=anz();
fE=cf===1?lbd:fE*.96875+lbd*.03125;sE=cf===1?lbd:sE*(1-1/4096)+lbd/4096;cu(bL);
if(lr.length===1){const l=lr[0],v=l>>1,s=1-((l&1)<<1);val[v]=s;lvl[v]=0;rsn[v]=-1;ph[v]=s;tr[tN++]=v;}
else if(lr.length===2){const[a,b]=lr,v=a>>1,s=1-((a&1)<<1);aLB(a^1,b);aLB(b^1,a);val[v]=s;lvl[v]=bL;rsn[v]=-(b+2);ph[v]=s;tr[tN++]=v;}
else{const cid=alC(lr,lbd);lIds.push(cid);aW(lr[0]^1,cid,lr[1]);aW(lr[1]^1,cid,lr[0]);const l0=lr[0],v=l0>>1,s=1-((l0&1)<<1);val[v]=s;lvl[v]=bL;rsn[v]=cid;ph[v]=s;tr[tN++]=v;}
aI/=.95;cAI/=.999;
if(cf>=nR){rDB();nR=cf+2000+(lIds.length>>2);}
if(sR>=50&&fE*.8>sE){cu(0);sR=0;}
}else{const nv=pop();if(nv<0)return{val,work:wk};tL[tLN++]=tN;val[nv]=ph[nv];lvl[nv]=tLN;rsn[nv]=-1;tr[tN++]=nv;}
}
return{val:null,work:wk};
}
function mb(pz){
const{W,H,rows,cols}=pz,N=W*H,mL=Math.max(W,H,1);
let mK=0;for(const c of rows)if(c.length>mK)mK=c.length;for(const c of cols)if(c.length>mK)mK=c.length;
const SM=mL+1,mR=new Float64Array(N).fill(.5),mC=new Float64Array(N).fill(.5),bl=new Float64Array(N).fill(.5),
w1=new Float64Array(mL),w0=new Float64Array(mL),oP=new Float64Array(mL),
fw=new Float64Array((mK+1)*SM),bw=new Float64Array((mK+1)*SM),
p0=new Float64Array(SM),p1=new Float64Array(SM),df=new Float64Array(SM),
z0=new Int32Array(SM),z1=new Int32Array(SM),mS=new Int32Array(mK+1),xS=new Int32Array(mK+1),
ep=1e-9,clm=p=>p<ep?ep:p>1-ep?1-ep:p;
function dp(cl,L,aO){
const K=cl.length;if(!K){oP.fill(0,0,L);return;}
const S=L+1;mS[0]=0;for(let j=1;j<K;j++)mS[j]=mS[j-1]+cl[j-1]+1;
xS[K-1]=L-cl[K-1];for(let j=K-2;j>=0;j--)xS[j]=xS[j+1]-cl[j]-1;
p0[0]=p1[0]=1;z0[0]=z1[0]=0;
for(let p=0;p<L;p++){
if(!w0[p]){z0[p+1]=z0[p]+1;p0[p+1]=p0[p];}else{z0[p+1]=z0[p];p0[p+1]=p0[p]*w0[p];}
if(!w1[p]){z1[p+1]=z1[p]+1;p1[p+1]=p1[p];}else{z1[p+1]=z1[p];p1[p+1]=p1[p]*w1[p];}
}
const sg=(a,b)=>z1[b]>z1[a]?0:p1[b]/p1[a];
fw[0]=1;for(let i=1;i<=xS[0];i++)fw[i]=fw[i-1]*w0[i-1];
for(let j=1;j<=K;j++){
const b=cl[j-1],rO=j*S,pO=(j-1)*S,lo=mS[j-1]+b,hi=j<K?xS[j]-1:L;fw[rO+lo-1]=0;
for(let i=lo;i<=hi;i++){
let v=fw[rO+i-1]*w0[i-1];const s=i-b,bw1=sg(s,i);
if(bw1>0){if(j===1)v+=(!z0[s]?p0[s]:0)*bw1;else if(s>=1)v+=fw[pO+s-1]*w0[s-1]*bw1;}
fw[rO+i]=v;
}}
const tot=fw[K*S+L];
if(!(tot>0)){for(let p=0;p<L;p++)oP[p]=w1[p];if(aO)for(let j=0;j<K;j++)for(let s=mS[j];s<xS[j];s++)aO.push(.5);return;}
const lO=K*S,bL=mS[K-1]+cl[K-1];bw[lO+L]=1;for(let i=L-1;i>=bL;i--)bw[lO+i]=bw[lO+i+1]*w0[i];
for(let j=K-1;j>=0;j--){
const b=cl[j],rO=j*S,nO=(j+1)*S,hi=xS[j],lo=j?mS[j-1]+cl[j-1]+1:0;bw[rO+hi+1]=0;
for(let i=hi;i>=lo;i--){
let v=i<L?w0[i]*bw[rO+i+1]:0;const e=i+b,bw1=sg(i,e);
if(bw1>0){if(j===K-1)v+=bw1*(z0[L]===z0[e]?p0[L]/p0[e]:0);else if(e<L)v+=bw1*w0[e]*bw[nO+e+1];}
bw[rO+i]=v;
}}
df.fill(0,0,L+1);
for(let j=0;j<K;j++){
const b=cl[j],pO=j*S,nO=(j+1)*S,lo=mS[j],hi=xS[j];let cm=0;
for(let s=lo;s<=hi;s++){
const bw1=sg(s,s+b);let w=0;
if(bw1>0){const lf=!j?(!z0[s]?p0[s]:0):(s>=1?fw[pO+s-1]*w0[s-1]:0);if(lf>0){const e=s+b,rt=j===K-1?(z0[L]===z0[e]?p0[L]/p0[e]:0):(e<L?w0[e]*bw[nO+e+1]:0);w=lf*bw1*rt;df[s]+=w;df[e]-=w;}}
if(aO&&s<hi){cm+=w;aO.push(Math.min(1,Math.max(0,cm/tot)));}
}}
let run=0;for(let p=0;p<L;p++){run+=df[p];oP[p]=Math.min(1,Math.max(0,run/tot));}
}
function pass(g,isC,mIn,mOut,dm,aO,svB){
const cnt=isC?W:H,L=isC?H:W,cls=isC?cols:rows;
for(let a=0;a<cnt;a++){
for(let b=0;b<L;b++){const idx=isC?b*W+a:a*W+b,gv=g[idx];if(gv===1){w1[b]=1;w0[b]=0;}else if(gv===2){w1[b]=0;w0[b]=1;}else{const p=mIn[idx];w1[b]=p;w0[b]=1-p;}}
dp(cls[a],L,aO);
if(mOut)for(let b=0;b<L;b++){
const idx=isC?b*W+a:a*W+b;
if(g[idx]){mOut[idx]=g[idx]===1?1:0;if(svB)bl[idx]=mOut[idx];continue;}
const ps=clm(oP[b]),ic=clm(mIn[idx]),od=(ps/(1-ps))/(ic/(1-ic));
if(svB)bl[idx]=ps;
mOut[idx]=clm(dm*clm(od/(1+od))+(1-dm)*mOut[idx]);
}}}
return{
step(g,it,rst,dm=.5){
if(rst){mR.fill(.5);mC.fill(.5);}
for(let i=0;i<it;i++){pass(g,false,mC,mR,dm,null,false);pass(g,true,mR,mC,dm,null,true);}
remBudget=Math.max(0,remBudget-it*(W+H)*mL*15);
return bl;
},
getA(g){const aO=[];pass(g,false,mC,null,0,aO,false);pass(g,true,mR,null,0,aO,false);return aO;}
};
}
const fmt=(W,H,a)=>{const ls=[];for(let y=0;y<H;y++){let r='',b=y*W;for(let x=0;x<W;x++)r+=a[b+x]===1?'#':'.';ls.push(r);}return ls.join('\n')+'\n';};
const IN=process.env.MAKEFUN_INPUT_DIR??'/input',OUT=process.env.MAKEFUN_OUTPUT_DIR??'/output',
wr=(id,W,H,a)=>{md(join(OUT,id),{recursive:true});wf(join(OUT,id,'solution.txt'),fmt(W,H,a));},
ids=rd(IN,{withFileTypes:true}).filter(d=>d.isDirectory()).map(d=>d.name).sort(),jobs=[];
for(const id of ids){
const pz=pp(rf(join(IN,id,'puzzle.txt'),'utf8')),ctx=mp(pz),g=new Int8Array(pz.W*pz.H);
ctx.prop(g,true,-1,null);let rem=0;for(let i=0;i<g.length;i++)if(!g[i])rem++;
if(!rem)wr(id,pz.W,pz.H,g);else jobs.push({id,pz,ctx,g,bg:g,rem});
}
jobs.sort((a,b)=>a.rem-b.rem||(a.id<b.id?-1:1));
let remBudget=300_000_000;
function rSat(ctx,bp,N,g,bd,uB,dP,dm=.5){
let bl=null,aP=null;if(bp&&uB){bl=bp.step(g,20,true,dm);aP=bp.getA(g);}
const e=ctx.enc(g.slice(),dP);if(e.solved)return{val:e.g,work:0,un:false};
const iP=e.iP.slice(),iA=e.iA.slice();
if(bl&&aP){
for(let i=0;i<N;i++){iP[i]=bl[i]>=.5?1:-1;iA[i]=Math.abs(bl[i]-.5)*4+e.iA[i];}
for(let k=0;k<aP.length;k++){iP[N+k]=aP[k]>=.5?1:-1;iA[N+k]=Math.abs(aP[k]-.5)*2+e.iA[N+k];}
}
const r=sc(e.nV,e.cl,e.eA,iP,iA,bd);remBudget=Math.max(0,remBudget-r.work);
return{val:r.val,work:r.work,un:!r.val&&r.work<bd};
}
function bpDec(job,bp,dm,mR){
const{ctx,g:og}=job,N=og.length,cks=[];let g=og.slice(),sS=0,rp=0,nR=true,fS=0;
const chk=(tg,bd)=>rSat(ctx,null,N,tg,Math.min(bd,remBudget),false,false);
for(let it=0;it<250&&remBudget>0;it++){
let rem=0;for(let i=0;i<N;i++)if(!g[i])rem++;
if(!rem)return g;
if(rem<=350){
const r=rSat(ctx,bp,N,g,Math.min(15_000_000,remBudget),true,false,dm);if(r.val)return r.val;
if(!r.un){const r2=rSat(ctx,bp,N,g,Math.min(40_000_000,remBudget),true,true,dm);if(r2.val)return r2.val;if(!r2.un)return null;}
}else{
const bl=bp.step(g,nR?20:6,nR,dm);nR=false;const cs=[];
for(let i=0;i<N;i++){if(g[i])continue;const b=bl[i];cs.push({i,cf:b>=.5?b:1-b,v:b>=.5?1:2});}
cs.sort((a,b)=>b.cf-a.cf||a.i-b.i);
let bt=0;if(fS>0){bt=1;fS--;}else{const mB=dm===.5?Math.min(32,Math.max(1,cs.length>>4)):Math.min(16,Math.max(1,cs.length>>5));while(bt<mB&&cs[bt].cf>=.9999)bt++;if(!bt)bt=1;}
const pk=cs.slice(0,bt).map(c=>({i:c.i,v:c.v})),g2=g.slice();for(const p of pk)g2[p.i]=p.v;
const ok=ctx.prop(g2,true,-1,null);cks.push({g:g.slice(),pk});
if(ok){g=g2;if(cks.length-sS>=10){const c=chk(g,1_000_000);if(c.val)return c.val;if(!c.un){sS=cks.length;job.bg=g;continue;}}else continue;}
}
if(rp>=mR||!cks.length||remBudget<=0)break;
rp++;nR=true;fS=4;
let lo=Math.max(0,sS-1),hi=cks.length-1,bI=lo;
const cL=chk(cks[lo].g,1_500_000);if(cL.val)return cL.val;if(cL.un)lo=0;
while(lo<=hi&&remBudget>0){const md=(lo+hi)>>1,r=chk(cks[md].g,1_500_000);if(r.val)return r.val;if(r.un)hi=md-1;else{bI=md;lo=md+1;}}
const bG=cks[bI].g,pk=cks[bI].pk;cks.length=bI;sS=bI;
let pL=0,pH=pk.length-1,cu=-1;
while(pL<=pH&&remBudget>0){const pM=(pL+pH)>>1,tg=bG.slice();for(let j=0;j<=pM;j++)tg[pk[j].i]=pk[j].v;let bd=!ctx.prop(tg,true,-1,null);if(!bd){const r=chk(tg,1_500_000);if(r.val)return r.val;bd=r.un;}if(bd){cu=pM;pH=pM-1;}else pL=pM+1;}
if(cu>=0){
const r1=bG.slice();for(let j=0;j<cu;j++)r1[pk[j].i]=pk[j].v;r1[pk[cu].i]=3-pk[cu].v;
if(ctx.prop(r1,true,-1,null)){const r=chk(r1,1_500_000);if(r.val)return r.val;if(!r.un){g=r1;continue;}}
const r2=bG.slice();r2[pk[cu].i]=3-pk[cu].v;
if(ctx.prop(r2,true,-1,null)){const r=chk(r2,1_500_000);if(r.val)return r.val;if(!r.un){g=r2;continue;}}
}
if(!cks.length)break;g=cks.pop().g;
}
return null;
}
const hj=[];
for(let i=0;i<jobs.length;i++){
const job=jobs[i],{W,H}=job.pz,N=W*H;
const jobCap=Math.min(75_000_000,Math.floor(remBudget/(jobs.length-i)));
const saveFloor=remBudget-jobCap;
if(job.rem<=400){
const r=rSat(job.ctx,null,N,job.g,Math.min(40_000_000,jobCap),false,true);
if(r.val)wr(job.id,W,H,r.val);else hj.push({job,bp:mb(job.pz)});
}else{
const bp=mb(job.pz);let sol=null;
if(remBudget>saveFloor){const s1=rSat(job.ctx,bp,N,job.g,Math.min(5_000_000,remBudget-saveFloor),true,false);if(s1.val)sol=s1.val;}
if(!sol&&remBudget>saveFloor){const sv=remBudget;remBudget=remBudget-saveFloor;sol=bpDec(job,bp,.5,4);remBudget=saveFloor+Math.max(0,remBudget);}
if(sol)wr(job.id,W,H,sol);else hj.push({job,bp});
}}
for(let idx=0;idx<hj.length;idx++){
const{job,bp}=hj[idx],{W,H}=job.pz,N=W*H;let sol=null;
if(remBudget>0)sol=bpDec(job,bp,.25,3);
if(!sol&&remBudget>0&&job.bg!==job.g){const sh=Math.min(60_000_000,Math.floor(remBudget/(hj.length-idx))),r=rSat(job.ctx,bp,N,job.bg,sh,true,true,.25);if(r.val)sol=r.val;}
if(!sol&&remBudget>0){const sh=Math.min(80_000_000,Math.floor(remBudget/(hj.length-idx))),r=rSat(job.ctx,null,N,job.g,sh,false,true);if(r.val)sol=r.val;}
wr(job.id,W,H,sol??job.g);
}
