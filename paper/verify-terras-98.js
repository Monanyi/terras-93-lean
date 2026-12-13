// Reproduce the 98-run skip-layer finite check; Node.js supporting BigInt.
// Analytic guards: verify-terras-98.py; proof: terras98.pdf.
const check = (H,K,L=7)=>{
let trial=0,candidates=0,maxSpace=0,maxOdds=0,wit=null,bad=0,bad4=0,required=[];let MASK=(1n<<2048n)-1n;
let v2=x=>(x&-x).toString(2).length-1;
for(let a=1;a<H;a++){
 const A=3n**BigInt(a),M=(1n<<BigInt(H-a))-1n;let I=1n;for(let i=0;i<11;i++)I=I*(2n-A*I)&MASK;
 for(let b=1;;b++){
  let C=Math.max(1,H-L+1+Math.floor(17*b/10)-a),J=1n<<BigInt(b),m=J<<BigInt(C)
  if(A*M+J-1n<m)break;
  if((I*A)%m!==1n)throw 'bad inverse'
  trial++;
  let sp=0;
  for(let u=I*(1n-J)&(m-1n);u<=M;u+=m){
   sp++;candidates++;maxSpace=Math.max(maxSpace,sp)
   let x=(u<<BigInt(a))-1n,p=x,oddSum=0,l=[];
   for(let t=0;t<4;t++){
    let w=p+1n,c=v2(w),z=(w>>BigInt(c))*3n**BigInt(c)-1n;
    let f=v2(z);l.push(c,f);p=z>>BigInt(f);oddSum+=c;
   }
   if(l[0]!==a||l[1]!==b||l[2]<C)throw 'bad path'
   if(oddSum>maxOdds){maxOdds=oddSum;wit=l}
   if(oddSum>2*H || p+1n>=1n<<BigInt(K))return {H,K,L,trial,candidates,maxSpace,maxOdds,wit,x:String(x),p:String(p),bad:1};if(585*oddSum>1000*(K-H)){bad++;required.push([l,String(x)])}
   if(p+1n>=1n<<BigInt(K))bad4++;
  }
 }
}
return {H,K,L,trial,candidates,maxSpace,maxOdds,wit,bad,bad4,required:required.slice(0,3)}
};
const layers=[75,114,176,274,430,677,1068,1707];
const expected=[[1767,1291,86],[3995,1996,125],[9377,3135,189],[22490,4936,289],[54959,7786,444],[135612,12296,693]];
for(let i=0;i<6;i++){
 const r=check(layers[i],layers[i+2]);
 console.log(r);
 const [rows,count,max]=expected[i];
 if(r.bad || r.bad4 || r.maxSpace>16 || r.trial!==rows || r.candidates!==count || r.maxOdds!==max) throw 'check failed';
}
