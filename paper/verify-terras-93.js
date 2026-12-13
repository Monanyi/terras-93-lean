'use strict';
const assert = (ok, label) => { if (!ok) throw Error(label); };
const P = Array.from({length:513}, (_, i) => 1n << BigInt(i));
const C = [1n]; for (let i=1;i<=400;i++) C.push(3n*C[i-1]);
const mask=P[512]-1n;
const inverse=C.slice(0,92).map(z=>{let v=1n;for(let bits=1;bits<512;bits*=2)v=v*(2n-z*v)&mask;return v;});
function v2(x){assert(x>0n,'valuation of nonpositive integer');let k=0;while(!(x&1n)){x>>=1n;k++;}return k;}
const X=2358909599867980429759n, B=28n*10n**18n;
let orb=X, peak=X, steps=0;
while(orb!==1n && steps<2000){orb=(orb&1n)?(3n*orb+1n)/2n:orb/2n;if(orb>peak)peak=orb;steps++;}
assert(orb===1n&&steps===1027&&peak===494114680693632162318569565806744468898092n&&peak+1n<P[139],'record trajectory');
let pairs=0, triples=0, hits=0, maxOdd=0, maxFourth=0;
for(let a=1;a<=75;a++){
 const M=P[76-a]-1n;
 for(let b=1;;b++){
   const J=P[b],Z=C[a]*M+J-1n;if(Z<2n*J)break;
   const pairMod=J*P[85-a];
   if(Z>=pairMod){pairs++;assert(((1n-J)*inverse[a]&(pairMod-1n))>M,'pair witness');}
   for(let c=1;c<=84-a;c++){
     const D=J*P[c],V=Z/D;if(!V)break;
     for(let f=1;;f++){
       const F=P[f],R=Math.max(1,Math.floor((46000+1000*(b+f)+584)/585)-a-c),E=P[R];
       if(C[c]*V-1n<F*(E-1n))break;
       const mod=D*F*E;assert(mod<=P[512]&&mod>M,'triple modulus');triples++;
       const u=-(C[c]*(J-1n)+D*(F-1n))*inverse[a+c]&(mod-1n);
       if(u>M)continue;
       const v=(C[a]*u+J-1n)/D;if(!(v&1n))continue;
       const z=C[c]*v+F-1n,e=v2(z)-f,w=z/P[f+e];
       const even=C[e]*w-1n,g=v2(even),h=v2(1n+even/P[g]);
       assert(v2(P[a]*u)===a && v2(C[a]*u-1n)===b && v2(C[c]*v-1n)===f && e>=R,'exact parity');
       hits++;maxOdd=Math.max(maxOdd,a+c+e);maxFourth=Math.max(maxFourth,h);
     }
   }
 }
}
assert(pairs===3827&&triples===1728052&&hits===13&&maxOdd===85&&maxFourth===2,'certificate totals');
const scale=10n**90n, count=190;
function twiceAtanh(q){
 let pow=q,z=0n;
 for(let i=0;i<count;i++){z+=2n*scale/(BigInt(2*i+1)*pow);pow*=q*q;}
 // Bound the scaled tail above by 2*scale/[pow*(1-q^-2)]<1.
 assert(2n*scale*q*q<pow*(q*q-1n),'atanh tail');
 return [z,z+BigInt(count+1)];
}
const [l2,u2]=twiceAtanh(3n),[l15,u15]=twiceAtanh(5n),l3=l2+l15,u3=u2+u15;
assert(200n*u3<317n*l2,'log ratio');
const qI=6234549927241963n,pI=9881527843552324n;
const eI=qI*u3-pI*l2;
assert(qI*l3>pI*u2&&(l2*B-qI*93n*scale)>127000000000000000n*B*eI,'small-seed exclusion');
const brackets=[
 [325919355854421968365n,205632218873398596256n,12261796429850908150604n,7736332199829210068325n,209n,7000000000000000000000n],
 [123139092617126647266n,77692117359936589403n,202780263237295321099n,127940101513462006853n,8020n,205200000000000000000n],
 [43497921996957973433n,27444133206411171953n,79641170620168673833n,50247984153525417450n,23800n,52100000000000000000n],
 [630118245525664765n,397560349370386783n,6724555128221608268n,4242721909926539673n,357000n,825000000000000000n]
];
for(const [p,q,a,b,fence,cap] of brackets){
 assert(p*b-a*q===1n&&cap<q+b&&b*l3>a*u2&&1000n*X*(p*l2-q*u3)>fence*scale,'Farey bracket');
}
const N=[0n],D=[1n];
for(let i=1;i<=93;i++){N.push(317n*N[i-1]+200n*D[i-1]);D.push(200n*D[i-1]);}
const cap=205200000000000000000n, high=P[84]-1n,low=P[76]-1n;
assert(1000n*X*(3n*high+93n*low)<106n*high*low,'height 84 restart');
assert(100n*93n*X<291n*low,'height 76 restart');
assert(N[93]*10045n<D[93]*10n*P[73],'Rhin tail');
assert(N[93]*9912n<D[93]*10n*brackets[0][5],'sharper one-band tail');
assert(84n*(N[90]+3n*D[90])<cap*D[90],'high start cap');
assert(119303n*N[90]+363000n*D[90]<cap*1000n*D[90],'typical triple cap');
assert(127n*N[89]+87n*D[89]<cap*D[89],'exceptional triple cap');
assert(76n*(N[88]+5n*D[88])<brackets[2][5]*D[88],'five restarts');
assert(76n*(N[79]+14n*D[79])<brackets[3][5]*D[79],'fourteen restarts');
console.log(JSON.stringify({status:'passed',pairs,triples,hits,maxOdd,maxFourth,peak:String(peak),steps}));
