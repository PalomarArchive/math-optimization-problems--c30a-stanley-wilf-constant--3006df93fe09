module

@[expose] public section

namespace Av1324C30aUB

structure RevDfaCert where
  Q : Nat
  q0 : Nat
  headBit : Nat → Bool
  delta : Bool → Nat → Nat
  preds : Bool → Nat → List Nat
  Rfalse : Nat → Nat → Nat
  Rtrue : Nat → Nat → Nat
  uWit : Nat → Nat → Nat
  symFlip : Nat → Nat → Bool
  wDenBase : Nat
  wDen : Nat
  wTT : Nat
  wTF : Nat
  kNum : Nat
  kDen : Nat

def natPow8 (a : Nat) : Nat :=
  let a2 := a * a
  let a4 := a2 * a2
  a4 * a4

namespace RevDfaCert

def stepW (cfg : RevDfaCert) (b0 b1 : Bool) : Nat :=
  match b0 with
  | true => match b1 with | true => cfg.wTT | false => cfg.wTF
  | false => cfg.wDen

def Rlookup (cfg : RevDfaCert) (c : Bool) (p q : Nat) : Nat :=
  match c && cfg.headBit q with
  | true => cfg.Rtrue p q
  | false => match Nat.ble p q with
    | true => cfg.Rfalse p q
    | false => cfg.Rfalse q p

def sumPredsAux (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => f x + sumPredsAux f xs

def sumPredsA (cfg : RevDfaCert) (p q : Nat) : Nat :=
  match cfg.headBit p with
  | bp => sumPredsAux (fun p' => cfg.stepW bp (cfg.headBit p') * natPow8 (cfg.Rlookup bp p' q))
    (cfg.preds bp p)

def sumPredsB (cfg : RevDfaCert) (p q : Nat) : Nat :=
  match cfg.headBit q with
  | bq => sumPredsAux (fun q' => cfg.stepW bq (cfg.headBit q') * natPow8 (cfg.Rlookup false p q'))
    (cfg.preds bq q)

def checkStateFalse (cfg : RevDfaCert) (p q : Nat) : Bool :=
  let aa := match cfg.symFlip p q with | true => q | false => p
  let bb := match cfg.symFlip p q with | true => p | false => q
  let kr := cfg.kNum * cfg.wDenBase * cfg.Rfalse p q
  let ru := cfg.uWit p q
  let uScaled := cfg.kDen * ru
  match Nat.ble uScaled kr with
  | true =>
    let rv := (kr - uScaled) / cfg.kDen
    Nat.ble (cfg.sumPredsA aa bb) (natPow8 ru) &&
    Nat.ble (cfg.sumPredsB aa bb) (natPow8 rv)
  | false => false

def checkStateTrue (cfg : RevDfaCert) (p q : Nat) : Bool :=
  let rv := (cfg.kNum * cfg.wDenBase * cfg.Rtrue p q) / cfg.kDen
  Nat.ble (cfg.sumPredsA p q) (natPow8 rv)

def checkRowFalse (cfg : RevDfaCert) (p : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, q => cfg.checkStateFalse p q && cfg.checkRowFalse p fuel (q + 1)

def checkRowTrue (cfg : RevDfaCert) (p : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, q =>
    (if cfg.headBit q then cfg.checkStateTrue p q else true) &&
    cfg.checkRowTrue p fuel (q + 1)

def checkPRange (cfg : RevDfaCert) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, p =>
    cfg.checkRowFalse p (cfg.Q - p) p &&
    cfg.checkRowTrue p cfg.Q 0 &&
    cfg.checkPRange fuel (p + 1)

def listMemNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => decide (y = x) || listMemNat x ys

def listAllLt (Q : Nat) : List Nat → Bool
  | [] => true
  | y :: ys => decide (y < Q) && listAllLt Q ys

def checkDfaLoop (cfg : RevDfaCert) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, q =>
    match cfg.delta false q, cfg.delta true q with
    | dF, dT =>
      decide (dF < cfg.Q) &&
      decide (dT < cfg.Q) &&
      decide (cfg.headBit dF = false) &&
      decide (cfg.headBit dT = true) &&
      listMemNat q (cfg.preds false dF) &&
      listMemNat q (cfg.preds true dT) &&
      listAllLt cfg.Q (cfg.preds false q) &&
      listAllLt cfg.Q (cfg.preds true q) &&
      cfg.checkDfaLoop fuel (q + 1)

def checkDfaSound (cfg : RevDfaCert) : Bool :=
  decide (0 < cfg.Q) &&
  decide (cfg.q0 < cfg.Q) &&
  decide (cfg.headBit cfg.q0 = false) &&
  decide (0 < cfg.Rfalse cfg.q0 cfg.q0) &&
  decide (0 < cfg.wDenBase) &&
  decide (cfg.wDen = natPow8 cfg.wDenBase) &&
  decide (0 < cfg.kNum) &&
  decide (0 < cfg.kDen) &&
  cfg.checkDfaLoop cfg.Q 0

def checkWeightParams (xNum xDen yNum yDen wDen wTT wTF : Nat) : Bool :=
  decide (0 < xNum) &&
  decide (0 < xDen) &&
  decide (0 < yNum) &&
  decide (0 < yDen) &&
  decide (0 < wDen) &&
  decide (wDen * xDen ^ 7 ≤ wTT * xNum ^ 7) &&
  decide (wDen * (xDen * yDen) ^ 7 ≤ wTF * (xNum * yNum) ^ 7)

theorem checkRowFalse_sound (cfg : RevDfaCert) (p fuel q0 : Nat)
    (h : cfg.checkRowFalse p fuel q0 = true) :
    ∀ q, q0 ≤ q → q < q0 + fuel → cfg.checkStateFalse p q = true := by
  induction fuel generalizing q0 with
  | zero => intro q h1 h2; omega
  | succ fuel ih =>
    simp only [checkRowFalse, Bool.and_eq_true] at h
    intro q h1 h2
    if heq : q = q0 then
      subst heq; exact h.1
    else
      exact ih (q0 + 1) h.2 q (by omega) (by omega)

theorem checkRowTrue_sound (cfg : RevDfaCert) (p fuel q0 : Nat)
    (h : cfg.checkRowTrue p fuel q0 = true) :
    ∀ q, q0 ≤ q → q < q0 + fuel → cfg.headBit q = true → cfg.checkStateTrue p q = true := by
  induction fuel generalizing q0 with
  | zero => intro q h1 h2 _; omega
  | succ fuel ih =>
    simp only [checkRowTrue, Bool.and_eq_true] at h
    intro q h1 h2 hbq
    if heq : q = q0 then
      subst heq; simpa [hbq] using h.1
    else
      exact ih (q0 + 1) h.2 q (by omega) (by omega) hbq

theorem checkPRange_sound (cfg : RevDfaCert) (fuel p0 : Nat)
    (h : cfg.checkPRange fuel p0 = true) :
    ∀ p, p0 ≤ p → p < p0 + fuel →
      (∀ q, p ≤ q → q < cfg.Q → cfg.checkStateFalse p q = true) ∧
      (∀ q, q < cfg.Q → cfg.headBit q = true → cfg.checkStateTrue p q = true) := by
  induction fuel generalizing p0 with
  | zero => intro p h1 h2; omega
  | succ fuel ih =>
    simp only [checkPRange, Bool.and_eq_true] at h
    intro p h1 h2
    if heq : p = p0 then
      subst heq
      constructor
      · intro q hpq hqQ
        exact cfg.checkRowFalse_sound p (cfg.Q - p) p h.1.1 q hpq (by omega)
      · intro q hqQ hbq
        exact cfg.checkRowTrue_sound p cfg.Q 0 h.1.2 q (Nat.zero_le _) (by omega) hbq
    else
      exact ih (p0 + 1) h.2 p (by omega) (by omega)

end RevDfaCert

end Av1324C30aUB
