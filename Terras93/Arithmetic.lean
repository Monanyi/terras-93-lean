import Terras93.Definitions

namespace Terras93

private def scale : Nat := 10^90
private def terms : Nat := 190

/-- Lower bound, upper bound, and a finite tail-inequality flag for 2*atanh(1/q).
The interpretation as log bounds is a separate analytic lemma. -/
private def atanhFence (q : Nat) : Nat × Nat × Bool := Id.run do
  let mut z := 0
  let mut qp := q
  for i in [:terms] do
    z := z + 2*scale / ((2*i+1)*qp)
    qp := qp*q*q
  return (z, z+terms+1, 2*scale*q*q < qp*(q*q-1))

private def brackets : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  [ (325919355854421968365,205632218873398596256,12261796429850908150604,
       7736332199829210068325,209,7000000000000000000000),
    (123139092617126647266,77692117359936589403,202780263237295321099,
       127940101513462006853,8020,205200000000000000000),
    (43497921996957973433,27444133206411171953,79641170620168673833,
       50247984153525417450,23800,52100000000000000000),
    (630118245525664765,397560349370386783,6724555128221608268,
       4242721909926539673,357000,825000000000000000) ]

private def geo : Nat → Nat × Nat
  | 0 => (0,1)
  | i+1 =>
    let (n,d) := geo i
    (317*n+200*d,200*d)

/-- Closed arithmetic checks using natural integers only.
No claim about real logarithms or external computations follows from evaluation alone. -/
def guards : Bool := Id.run do
  let (l2,u2,tail2) := atanhFence 3
  let (l15,u15,tail15) := atanhFence 5
  let l3 := l2+l15
  let u3 := u2+u15
  let X := 2358909599867980429759
  let B := 28*10^18
  let pI := 9881527843552324
  let qI := 6234549927241963
  if !tail2 || !tail15 || 200*u3 ≥ 317*l2 || qI*l3 ≤ pI*u2 then return false
  let eI := qI*u3-pI*l2
  if l2*B ≤ qI*93*scale+127000000000000000*B*eI then return false
  for (p,q,a,b, fence,cap) in brackets do
    if p*b != a*q+1 || cap ≥ q+b || b*l3 ≤ a*u2 ||
       1000*X*p*l2 ≤ 1000*X*q*u3+fence*scale then return false
  let cap := 205200000000000000000
  let high := 2^84-1
  let low := 2^76-1
  let (n93,d93) := geo 93
  let (n90,d90) := geo 90
  let (n89,d89) := geo 89
  let (n88,d88) := geo 88
  let (n79,d79) := geo 79
  return (1000*X*(3*high+93*low) < 106*high*low) &&
         (100*93*X < 291*low) &&
         (n93*10045 < d93*10*2^73) &&
         (n93*9912 < d93*10*7000000000000000000000) &&
         (84*(n90+3*d90) < cap*d90) &&
         (119303*n90+363000*d90 < cap*1000*d90) &&
         (127*n89+87*d89 < cap*d89) &&
         (76*(n88+5*d88) < 52100000000000000000*d88) &&
         (76*(n79+14*d79) < 825000000000000000*d79)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem guardsEvaluation : guards = true := by decide +kernel

end Terras93
