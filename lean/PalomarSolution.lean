/-
  PalomarSolution.lean
  Standalone zero-Mathlib Lean 4.35.0 formalization of carry exclusion, domain
  invariance, height-potential 3-AP-freeness, integer NoThreeAP transfer,
  nonemptiness, and exact rational Behrend constant bracket of the
  sigma-asymmetric marked torus tower (C_4c).
-/
module

@[expose] public section

namespace C4cBehrendTower

-- ============================================================================
-- 1. THREE-TERM ARITHMETIC PROGRESSION-FREE SETS & EXACT RATIONAL ARITHMETIC
-- ============================================================================

/-- A duplicate-free list of natural numbers is 3-AP-free if no distinct pair
    satisfies `x + z = 2 * y`. -/
def NoThreeAP (S : List Nat) : Prop :=
  S.Nodup ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = 2 * y → x = z

/-- Exact rational numbers (zero imports, zero floats). -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

theorem pos_1 : 0 < (1 : Nat) := Nat.zero_lt_one
theorem pos_2 : 0 < (2 : Nat) := by decide
theorem pos_3 : 0 < (3 : Nat) := by decide
theorem pos_4 : 0 < (4 : Nat) := by decide
theorem pos_5 : 0 < (5 : Nat) := by decide
theorem pos_6 : 0 < (6 : Nat) := by decide
theorem pos_9 : 0 < (9 : Nat) := by decide
theorem pos_10 : 0 < (10 : Nat) := by decide
theorem pos_12 : 0 < (12 : Nat) := by decide
theorem pos_20 : 0 < (20 : Nat) := by decide
theorem pos_33 : 0 < (33 : Nat) := by decide
theorem pos_100 : 0 < (100 : Nat) := by decide
theorem pos_114 : 0 < (114 : Nat) := by decide
theorem pos_283 : 0 < (283 : Nat) := by decide
theorem pos_500 : 0 < (500 : Nat) := by decide
theorem pos_1000 : 0 < (1000 : Nat) := by decide
theorem pos_10349 : 0 < (10349 : Nat) := by decide
theorem pos_24576 : 0 < (24576 : Nat) := by decide
theorem pos_2928767 : 0 < (2928767 : Nat) := by decide
theorem pos_8000000 : 0 < (8000000 : Nat) := by decide
theorem pos_12644147 : 0 < (12644147 : Nat) := by decide
theorem pos_25000000 : 0 < (25000000 : Nat) := by decide
theorem pos_200000000 : 0 < (200000000 : Nat) := by decide
theorem pos_1e9 : 0 < (1000000000 : Nat) := by decide
theorem pos_1e12 : 0 < (1000000000000 : Nat) := by decide
theorem pos_zRecDen : 0 < (12644147 * 12644147 - 3355853 * 3355853 : Nat) := by decide

def ofInt (n : Int) : Q := ⟨n, 1, pos_1⟩
def mkPos (n : Int) (d : Nat) (hd : 0 < d) : Q := ⟨n, d, hd⟩
def equiv (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

instance instDecidableEquiv (a b : Q) : Decidable (equiv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

instance instDecidableLe (a b : Q) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance instDecidableLt (a b : Q) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩
def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def minQ (a b : Q) : Q :=
  if a.num * (b.den : Int) ≤ b.num * (a.den : Int) then a else b

def maxQ (a b : Q) : Q :=
  if a.num * (b.den : Int) ≤ b.num * (a.den : Int) then b else a

def pow : Q → Nat → Q
  | _, 0 => ofInt 1
  | x, n + 1 => mul (pow x n) x

/-- Rational equality modulo 1: `a - b` is an integer. -/
def ModOneEq (a b : Q) : Prop :=
  ∃ k : Int, equiv (sub a b) (ofInt k)

/-- Rational `x` lies on the grid `(1 / M) * Z`. -/
def OnGrid (M : Nat) (x : Q) : Prop :=
  ∃ k : Int, x.num * (M : Int) = k * (x.den : Int)

end Q

-- ============================================================================
-- 2. EXACT PARAMETERS & DEFINITION OF THE SIGMA-ASYMMETRIC MARKED TORUS TOWER
-- ============================================================================

/-- Branch sign sigma in {+1, -2}. -/
inductive BranchSign where
  | low   -- sigma = +1
  | high  -- sigma = -2
deriving DecidableEq

def BranchSign.toQ : BranchSign → Q
  | .low => Q.ofInt 1
  | .high => Q.ofInt (-2)

def aParam : Q := Q.mkPos 192 283 Q.pos_283
def bParam : Q := Q.mkPos 12288 10349 Q.pos_10349
def gParam : Q := Q.mkPos (-496512) 2928767 Q.pos_2928767
def tMax : Q := Q.mkPos 114 10349 Q.pos_10349
def invTMax : Q := Q.mkPos 10349 114 Q.pos_114
def kapParam : Q := Q.mkPos 7 1000 Q.pos_1000
def d0Param : Q := Q.mkPos 1 500 Q.pos_500

def halfQ : Q := Q.mkPos 1 2 Q.pos_2
def quarterQ : Q := Q.mkPos 1 4 Q.pos_4
def threeQuartersQ : Q := Q.mkPos 3 4 Q.pos_4
def sixthQ : Q := Q.mkPos 1 6 Q.pos_6
def thirdQ : Q := Q.mkPos 1 3 Q.pos_3
def twoThirdsQ : Q := Q.mkPos 2 3 Q.pos_3
def domLo : Q := Q.mkPos (-1) 2 Q.pos_2
def domHi : Q := Q.mkPos 5 6 Q.pos_6
def markLo : Q := Q.mkPos (-1) 3 Q.pos_3
def markHi : Q := Q.mkPos 2 3 Q.pos_3

/-- Exact affine asymmetric shift `delta(t) = d0 * (1 - t / T)`. -/
def deltaOf (t : Q) : Q :=
  Q.mul d0Param (Q.sub (Q.ofInt 1) (Q.mul t invTMax))

/-- Exact coupled marked slope `b(t) = B * (1 - 3 * t) - 6 * delta(t)`. -/
def bOf (t : Q) : Q :=
  Q.sub (Q.mul bParam (Q.sub (Q.ofInt 1) (Q.mul (Q.ofInt 3) t)))
        (Q.mul (Q.ofInt 6) (deltaOf t))

/-- State `(x, t, sigma, h)` of the previous-row torus tower. -/
structure TowerState where
  x : Q
  t : Q
  sig : BranchSign
  h : Q

/-- Root state `(0, 0, +1, 0)`. -/
def rootState : TowerState :=
  ⟨Q.ofInt 0, Q.ofInt 0, .low, Q.ofInt 0⟩

/-- Invariant state domain: `t in [0, T]`, `x in [-1/2, 5/6]` with `|h| <= kappa`
    when `t = 0`, and `x in [-1/3, 2/3]` with `h = 0` when `t > 0`. -/
def ValidState (st : TowerState) : Prop :=
  Q.le (Q.ofInt 0) st.t ∧ Q.le st.t tMax ∧
  ((Q.equiv st.t (Q.ofInt 0) ∧
    Q.le domLo st.x ∧ Q.le st.x domHi ∧
    Q.le (Q.neg kapParam) st.h ∧ Q.le st.h kapParam) ∨
   (Q.lt (Q.ofInt 0) st.t ∧
    Q.le markLo st.x ∧ Q.le st.x markHi ∧
    Q.equiv st.h (Q.ofInt 0)))

/-- Marked upper cutoff `u_sigma(x, t)` (`a * x` on `t = 0`,
    `(b(t) - g) * x / 2 - sigma * delta(t)` on `t > 0`). -/
def uOf (st : TowerState) : Q :=
  if st.t.num == 0 then
    Q.mul aParam st.x
  else
    Q.sub (Q.mul (Q.mul halfQ (Q.sub (bOf st.t) gParam)) st.x)
          (Q.mul st.sig.toQ (deltaOf st.t))

/-- Coordinate shift `q_sh = -g * sigma * t / 2` (vanishes on `t = 0`). -/
def qShOf (st : TowerState) : Q :=
  if st.t.num == 0 then
    Q.ofInt 0
  else
    Q.mul (Q.neg halfQ) (Q.mul gParam (Q.mul st.sig.toQ st.t))

/-- Combined state `z = x + sigma * t`. -/
def zOf (st : TowerState) : Q :=
  Q.add st.x (Q.mul st.sig.toQ st.t)

/-- Auxiliary slope coordinate `v = 2 * u + g * x`. -/
def vOf (st : TowerState) : Q :=
  Q.add (Q.mul (Q.ofInt 2) (uOf st)) (Q.mul gParam st.x)

/-- Lower window endpoint `p = max(h / 2, min(u - 1/4, (T - g * x) / 2))`. -/
def pOf (st : TowerState) : Q :=
  Q.maxQ (Q.mul halfQ st.h)
         (Q.minQ (Q.sub (uOf st) quarterQ)
                 (Q.mul halfQ (Q.sub tMax (Q.mul gParam st.x))))

/-- Next-row mark `t' = max(0, min(T, v - 1/2))`. -/
def tNextOf (st : TowerState) : Q :=
  Q.maxQ (Q.ofInt 0) (Q.minQ tMax (Q.sub (vOf st) halfQ))

/-- Low-branch child state given precomputed `t'` (`sigma' = +1`, `y < 1/2 + p`). -/
def lowChildWith (st : TowerState) (y t' : Q) : TowerState :=
  let x' := Q.sub (Q.sub (Q.add (Q.mul gParam st.x) (Q.mul (Q.ofInt 2) y)) thirdQ) t'
  let h' := if t'.num == 0 then Q.mul (Q.neg kapParam) st.x else Q.ofInt 0
  ⟨x', t', .low, h'⟩

/-- Low-branch child state (`sigma' = +1`, `y < 1/2 + p`). -/
def lowChild (st : TowerState) (y : Q) : TowerState :=
  lowChildWith st y (tNextOf st)

/-- High-branch child state given precomputed `t'` (`sigma' = -2`, `y > 1/2 + p`). -/
def highChildWith (st : TowerState) (y t' : Q) : TowerState :=
  let x' := Q.add (Q.sub (Q.add (Q.mul (Q.ofInt (-2)) (Q.mul gParam st.x)) (Q.mkPos 8 3 Q.pos_3))
                         (Q.mul (Q.ofInt 4) y))
                  (Q.mul (Q.ofInt 2) t')
  let h' := if t'.num == 0 then Q.mul (Q.ofInt 2) (Q.mul kapParam st.x) else Q.ofInt 0
  ⟨x', t', .high, h'⟩

/-- High-branch child state (`sigma' = -2`, `y > 1/2 + p`). -/
def highChild (st : TowerState) (y : Q) : TowerState :=
  highChildWith st y (tNextOf st)

/-- Membership witness `TowerWitness d st P W`: `P` lies in `K_d(st)` on the
    rational torus `Q^d / Z^d` with recursive real/rational representatives `W`. -/
inductive TowerWitness : (d : Nat) → TowerState → (Fin d → Q) → (Fin d → Q) → Prop where
  | base (st : TowerState) (P W : Fin 1 → Q) (w : Q) :
      Q.lt sixthQ w →
      Q.lt w halfQ →
      Q.ModOneEq (P ⟨0, Nat.zero_lt_one⟩) w →
      Q.equiv (W ⟨0, Nat.zero_lt_one⟩) w →
      TowerWitness 1 st P W
  | stepLow (d : Nat) (st : TowerState) (P W : Fin (d + 2) → Q) (w : Q) :
      Q.lt (pOf st) (Q.sub w (qShOf st)) →
      Q.lt (Q.sub w (qShOf st)) (Q.minQ (Q.add threeQuartersQ (pOf st)) (Q.add halfQ (uOf st))) →
      Q.lt (Q.sub w (qShOf st)) (Q.add halfQ (pOf st)) →
      Q.ModOneEq (P ⟨0, Nat.zero_lt_succ (d + 1)⟩) w →
      Q.equiv (W ⟨0, Nat.zero_lt_succ (d + 1)⟩) w →
      TowerWitness (d + 1) (lowChild st (Q.sub w (qShOf st))) (fun i => P i.succ) (fun i => W i.succ) →
      TowerWitness (d + 2) st P W
  | stepHigh (d : Nat) (st : TowerState) (P W : Fin (d + 2) → Q) (P' : Fin (d + 1) → Q) (w : Q) :
      Q.lt (pOf st) (Q.sub w (qShOf st)) →
      Q.lt (Q.sub w (qShOf st)) (Q.minQ (Q.add threeQuartersQ (pOf st)) (Q.add halfQ (uOf st))) →
      Q.lt (Q.add halfQ (pOf st)) (Q.sub w (qShOf st)) →
      Q.ModOneEq (P ⟨0, Nat.zero_lt_succ (d + 1)⟩) w →
      Q.equiv (W ⟨0, Nat.zero_lt_succ (d + 1)⟩) w →
      (∀ i : Fin (d + 1), Q.ModOneEq (P' i) (Q.sub halfQ (Q.mul (Q.ofInt 2) (P i.succ)))) →
      TowerWitness (d + 1) (highChild st (Q.sub w (qShOf st))) P' (fun i => W i.succ) →
      TowerWitness (d + 2) st P W

/-- Membership in `K_d(st)`. -/
def InTower (d : Nat) (st : TowerState) (P : Fin d → Q) : Prop :=
  ∃ W : Fin d → Q, TowerWitness d st P W

/-- Geometric Behrend height potential `F_rho(W) = sum_{i=0}^{d-1} rho^i * W_i^2`
    written in Horner form. -/
def heightPotential : {d : Nat} → Q → (Fin d → Q) → Q
  | 0, _, _ => Q.ofInt 0
  | _ + 1, rho, W =>
      let w0 := W ⟨0, Nat.zero_lt_succ _⟩
      Q.add (Q.mul w0 w0) (Q.mul rho (heightPotential rho (fun i => W i.succ)))

/-- Standard base-`(2 * M)` integer encoding of a grid tuple `digits : Fin d → Nat`
    (with each `digits i < M`). -/
def encodeBase : {d : Nat} → Nat → (Fin d → Nat) → Nat
  | 0, _, _ => 0
  | _ + 1, base, dig => dig ⟨0, Nat.zero_lt_succ _⟩ + base * encodeBase base (fun i => dig i.succ)

/-- Exact odd-term `atanh` partial sum `sum_{j=0}^{n-1} z^(2*j+1) / (2*j+1)`
    evaluated in Horner form `z * (1/1 + z^2 * (1/3 + ... + z^2 * 1/(2*n-1)))`. -/
def atanhHornerAux (zSq : Q) : Nat → Nat → Q
  | _, 0 => Q.ofInt 0
  | j, 1 => ⟨1, 2 * j + 1, Nat.succ_pos (2 * j)⟩
  | j, k + 2 =>
      Q.add ⟨1, 2 * j + 1, Nat.succ_pos (2 * j)⟩
            (Q.mul zSq (atanhHornerAux zSq (j + 1) (k + 1)))

def atanhSum (z : Q) (n : Nat) : Q :=
  Q.mul z (atanhHornerAux (Q.mul z z) 0 n)

-- ============================================================================
-- SECTION 1: CORE Q ALGEBRA & MOD-1 ARITHMETIC (ZERO IMPORTS)
-- ============================================================================

namespace Q

private theorem den_pos_int (a : Q) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos; omega

private theorem den_nonneg_int (a : Q) : (0 : Int) ≤ (a.den : Int) :=
  Int.le_of_lt (den_pos_int a)

private theorem equiv_refl (a : Q) : equiv a a := rfl
private theorem equiv_symm {a b : Q} (h : equiv a b) : equiv b a := h.symm

private theorem equiv_trans {a b c : Q} (h1 : equiv a b) (h2 : equiv b c) : equiv a c := by
  unfold equiv at *
  have hb : (0 : Int) < (b.den : Int) := den_pos_int b
  have hmul : (a.num * (c.den : Int) - c.num * (a.den : Int)) * (b.den : Int) = 0 := by
    have : a.num * (b.den : Int) * (c.den : Int) = b.num * (a.den : Int) * (c.den : Int) := by rw [h1]
    have : b.num * (c.den : Int) * (a.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by rw [h2]
    grind
  have := Int.mul_eq_zero.mp hmul
  omega

private theorem le_refl (a : Q) : le a a := Int.le_refl _
private theorem lt_irrefl (a : Q) (h : lt a a) : False := Int.lt_irrefl _ h
private theorem le_of_lt {a b : Q} (h : lt a b) : le a b := Int.le_of_lt h
private theorem le_of_equiv {a b : Q} (h : equiv a b) : le a b := Int.le_of_eq h

private theorem le_trans {a b c : Q} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at *
  have hb := den_pos_int b
  have ha := den_nonneg_int a
  have hc := den_nonneg_int c
  have m1 := Int.mul_le_mul_of_nonneg_right h1 hc
  have m2 := Int.mul_le_mul_of_nonneg_right h2 ha
  have h3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.le_of_mul_le_mul_right h3 hb

private theorem lt_of_le_of_lt {a b c : Q} (h1 : le a b) (h2 : lt b c) : lt a c := by
  unfold le lt at *
  have hb := den_pos_int b
  have ha := den_pos_int a
  have hc := den_pos_int c
  have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have m2 := Int.mul_lt_mul_of_pos_right h2 ha
  have h3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

private theorem lt_of_lt_of_le {a b c : Q} (h1 : lt a b) (h2 : le b c) : lt a c := by
  unfold le lt at *
  have hb := den_pos_int b
  have ha := den_pos_int a
  have hc := den_pos_int c
  have m1 := Int.mul_lt_mul_of_pos_right h1 hc
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have h3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

private theorem lt_trans {a b c : Q} (h1 : lt a b) (h2 : lt b c) : lt a c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

private theorem le_antisymm {a b : Q} (h1 : le a b) (h2 : le b a) : equiv a b := by
  unfold le equiv at *; omega

private theorem le_total (a b : Q) : le a b ∨ le b a := by
  unfold le; omega

private theorem lt_or_ge (a b : Q) : lt a b ∨ le b a := by
  unfold lt le; omega

private theorem le_of_equiv_left {a a' b : Q} (heq : equiv a a') (h : le a b) : le a' b :=
  le_trans (le_of_equiv (equiv_symm heq)) h

private theorem le_of_equiv_right {a b b' : Q} (heq : equiv b b') (h : le a b) : le a b' :=
  le_trans h (le_of_equiv heq)

private theorem lt_of_equiv_left {a a' b : Q} (heq : equiv a a') (h : lt a b) : lt a' b :=
  lt_of_le_of_lt (le_of_equiv (equiv_symm heq)) h

private theorem lt_of_equiv_right {a b b' : Q} (heq : equiv b b') (h : lt a b) : lt a b' :=
  lt_of_lt_of_le h (le_of_equiv heq)

private theorem add_le_add {a b c d : Q} (h1 : le a b) (h2 : le c d) : le (add a c) (add b d) := by
  unfold le add at *
  simp only [Int.natCast_mul]
  have ha := den_nonneg_int a; have hb := den_nonneg_int b
  have hc := den_nonneg_int c; have hd := den_nonneg_int d
  have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg hc hd)
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg ha hb)
  grind

private theorem add_lt_add_of_le_of_lt {a b c d : Q} (h1 : le a b) (h2 : lt c d) : lt (add a c) (add b d) := by
  unfold le lt add at *
  simp only [Int.natCast_mul]
  have ha := den_pos_int a; have hb := den_pos_int b
  have hc := den_pos_int c; have hd := den_pos_int d
  have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (Int.le_of_lt hc) (Int.le_of_lt hd))
  have m2 := Int.mul_lt_mul_of_pos_right h2 (Int.mul_pos ha hb)
  grind

private theorem add_lt_add_of_lt_of_le {a b c d : Q} (h1 : lt a b) (h2 : le c d) : lt (add a c) (add b d) := by
  unfold le lt add at *
  simp only [Int.natCast_mul]
  have ha := den_pos_int a; have hb := den_pos_int b
  have hc := den_pos_int c; have hd := den_pos_int d
  have m1 := Int.mul_lt_mul_of_pos_right h1 (Int.mul_pos hc hd)
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg (Int.le_of_lt ha) (Int.le_of_lt hb))
  grind

private theorem add_lt_add {a b c d : Q} (h1 : lt a b) (h2 : lt c d) : lt (add a c) (add b d) :=
  add_lt_add_of_lt_of_le h1 (le_of_lt h2)

private theorem neg_le_neg {a b : Q} (h : le a b) : le (neg b) (neg a) := by
  unfold le neg at *; simp only [Int.neg_mul]; omega

private theorem neg_lt_neg {a b : Q} (h : lt a b) : lt (neg b) (neg a) := by
  unfold lt neg at *; simp only [Int.neg_mul]; omega

private theorem sub_le_sub {a b c d : Q} (h1 : le a b) (h2 : le d c) : le (sub a c) (sub b d) :=
  add_le_add h1 (neg_le_neg h2)

private theorem sub_lt_sub_of_lt_of_le {a b c d : Q} (h1 : lt a b) (h2 : le d c) : lt (sub a c) (sub b d) :=
  add_lt_add_of_lt_of_le h1 (neg_le_neg h2)

private theorem sub_lt_sub_of_le_of_lt {a b c d : Q} (h1 : le a b) (h2 : lt d c) : lt (sub a c) (sub b d) :=
  add_lt_add_of_le_of_lt h1 (neg_lt_neg h2)

private theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : le b c) (ha : le (ofInt 0) a) :
    le (mul a b) (mul a c) := by
  unfold le mul ofInt at *
  simp only [Int.natCast_mul, Int.ofNat_one, Int.zero_mul, Int.mul_one] at *
  have h1 := Int.mul_le_mul_of_nonneg_right h ha
  have h2 := Int.mul_le_mul_of_nonneg_right h1 (den_nonneg_int a)
  grind

private theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : le a b) (hc : le (ofInt 0) c) :
    le (mul a c) (mul b c) := by
  unfold le mul ofInt at *
  simp only [Int.natCast_mul, Int.ofNat_one, Int.zero_mul, Int.mul_one] at *
  have h1 := Int.mul_le_mul_of_nonneg_right h hc
  have h2 := Int.mul_le_mul_of_nonneg_right h1 (den_nonneg_int c)
  grind

private theorem mul_le_mul_of_nonpos_left {a b c : Q} (h : le b c) (ha : le a (ofInt 0)) :
    le (mul a c) (mul a b) := by
  unfold le mul ofInt at *
  simp only [Int.natCast_mul, Int.ofNat_one, Int.zero_mul, Int.mul_one] at *
  have hna : 0 ≤ -a.num := by omega
  have h1 := Int.mul_le_mul_of_nonneg_right h hna
  have h2 := Int.mul_le_mul_of_nonneg_right h1 (den_nonneg_int a)
  grind

private theorem mul_lt_mul_of_pos_left {a b c : Q} (h : lt b c) (ha : lt (ofInt 0) a) :
    lt (mul a b) (mul a c) := by
  unfold lt mul ofInt at *
  simp only [Int.natCast_mul, Int.ofNat_one, Int.zero_mul, Int.mul_one] at *
  have h1 := Int.mul_lt_mul_of_pos_right h ha
  have h2 := Int.mul_lt_mul_of_pos_right h1 (den_pos_int a)
  grind

private theorem mul_nonneg {a b : Q} (ha : le (ofInt 0) a) (hb : le (ofInt 0) b) :
    le (ofInt 0) (mul a b) := by
  unfold le mul ofInt at *
  simp only [Int.natCast_mul, Int.ofNat_one, Int.zero_mul, Int.mul_one] at *
  exact Int.mul_nonneg ha hb

private theorem sq_nonneg (a : Q) : le (ofInt 0) (mul a a) := by
  unfold le mul ofInt
  simp only [Int.natCast_mul, Int.ofNat_one, Int.zero_mul, Int.mul_one]
  by_cases h : 0 ≤ a.num
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a.num := by omega
    have := Int.mul_nonneg h' h'
    grind

private theorem minQ_le_left (a b : Q) : le (minQ a b) a := by
  unfold minQ le; split <;> omega

private theorem minQ_le_right (a b : Q) : le (minQ a b) b := by
  unfold minQ le; split <;> omega

private theorem le_minQ {c a b : Q} (h1 : le c a) (h2 : le c b) : le c (minQ a b) := by
  unfold minQ; split
  · exact h1
  · exact h2

private theorem le_maxQ_left (a b : Q) : le a (maxQ a b) := by
  unfold maxQ le; split <;> omega

private theorem le_maxQ_right (a b : Q) : le b (maxQ a b) := by
  unfold maxQ le; split <;> omega

private theorem maxQ_le {a b c : Q} (h1 : le a c) (h2 : le b c) : le (maxQ a b) c := by
  unfold maxQ; split
  · exact h2
  · exact h1

private theorem maxQ_eq_left {a b : Q} (h : le b a) : equiv (maxQ a b) a := by
  unfold maxQ equiv le at *; split <;> omega

private theorem maxQ_eq_right {a b : Q} (h : le a b) : equiv (maxQ a b) b := by
  unfold maxQ equiv le at *; split <;> omega

private theorem minQ_eq_left {a b : Q} (h : le a b) : equiv (minQ a b) a := by
  unfold minQ equiv le at *; split <;> omega

private theorem minQ_eq_right {a b : Q} (h : le b a) : equiv (minQ a b) b := by
  unfold minQ equiv le at *; split <;> omega

private theorem sub_nonneg_of_le {a b : Q} (h : le a b) : le (ofInt 0) (sub b a) := by
  unfold le sub add neg ofInt at *
  simp only [Int.ofNat_one, Int.zero_mul, Int.mul_one, Int.neg_mul] at *
  omega

private theorem le_of_sub_nonneg {a b : Q} (h : le (ofInt 0) (sub b a)) : le a b := by
  unfold le sub add neg ofInt at *
  simp only [Int.ofNat_one, Int.zero_mul, Int.mul_one, Int.neg_mul] at *
  omega

private theorem sub_pos_of_lt {a b : Q} (h : lt a b) : lt (ofInt 0) (sub b a) := by
  unfold lt sub add neg ofInt at *
  simp only [Int.ofNat_one, Int.zero_mul, Int.mul_one, Int.neg_mul] at *
  omega

private theorem lt_of_sub_pos {a b : Q} (h : lt (ofInt 0) (sub b a)) : lt a b := by
  unfold lt sub add neg ofInt at *
  simp only [Int.ofNat_one, Int.zero_mul, Int.mul_one, Int.neg_mul] at *
  omega

private theorem equiv_zero_iff (a : Q) : equiv a (ofInt 0) ↔ a.num = 0 := by
  unfold equiv ofInt; simp

private theorem add_equiv_congr {a a' b b' : Q} (h1 : equiv a a') (h2 : equiv b b') :
    equiv (add a b) (add a' b') := by
  apply le_antisymm
  · exact add_le_add (le_of_equiv h1) (le_of_equiv h2)
  · exact add_le_add (le_of_equiv (equiv_symm h1)) (le_of_equiv (equiv_symm h2))

private theorem sub_equiv_congr {a a' b b' : Q} (h1 : equiv a a') (h2 : equiv b b') :
    equiv (sub a b) (sub a' b') := by
  apply le_antisymm
  · exact sub_le_sub (le_of_equiv h1) (le_of_equiv (equiv_symm h2))
  · exact sub_le_sub (le_of_equiv (equiv_symm h1)) (le_of_equiv h2)

private theorem mul_equiv_congr {a a' b b' : Q} (h1 : equiv a a') (h2 : equiv b b') :
    equiv (mul a b) (mul a' b') := by
  unfold equiv mul at *
  simp only [Int.natCast_mul]
  have ha := den_pos_int a; have ha' := den_pos_int a'
  have hb := den_pos_int b; have hb' := den_pos_int b'
  have hm : (a.num * b.num * ((a'.den : Int) * (b'.den : Int)) -
             a'.num * b'.num * ((a.den : Int) * (b.den : Int))) = 0 := by
    have t1 : a.num * (a'.den : Int) * (b.num * (b'.den : Int)) =
              a'.num * (a.den : Int) * (b'.num * (b.den : Int)) := by rw [h1, h2]
    grind
  omega

private theorem modOneEq_of_equiv {a b : Q} (h : equiv a b) : ModOneEq a b := by
  refine ⟨0, ?_⟩
  unfold equiv sub add neg ofInt at *
  simp only [Int.ofNat_one, Int.zero_mul, Int.mul_one, Int.neg_mul] at *
  omega

private theorem modOneEq_symm {a b : Q} (h : ModOneEq a b) : ModOneEq b a := by
  rcases h with ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  unfold equiv sub add neg ofInt at *
  simp only [Int.ofNat_one, Int.mul_one, Int.natCast_mul] at *
  grind

private theorem modOneEq_trans {a b c : Q} (h1 : ModOneEq a b) (h2 : ModOneEq b c) : ModOneEq a c := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨k1 + k2, ?_⟩
  unfold equiv sub add neg ofInt at *
  simp only [Int.ofNat_one, Int.mul_one, Int.natCast_mul] at *
  have hb := den_pos_int b
  have hm : (a.num * (c.den : Int) + -c.num * (a.den : Int) - (k1 + k2) * ((a.den : Int) * (c.den : Int))) * (b.den : Int) = 0 := by
    have e1 : (a.num * (b.den : Int) + -b.num * (a.den : Int)) * (c.den : Int) = k1 * ((a.den : Int) * (b.den : Int)) * (c.den : Int) := by rw [hk1]
    have e2 : (b.num * (c.den : Int) + -c.num * (b.den : Int)) * (a.den : Int) = k2 * ((b.den : Int) * (c.den : Int)) * (a.den : Int) := by rw [hk2]
    grind
  have := Int.mul_eq_zero.mp hm
  omega

private theorem modOneEq_add {a1 a2 b1 b2 : Q} (h1 : ModOneEq a1 b1) (h2 : ModOneEq a2 b2) :
    ModOneEq (add a1 a2) (add b1 b2) := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨k1 + k2, ?_⟩
  unfold equiv sub add neg ofInt at *
  simp only [Int.ofNat_one, Int.mul_one, Int.natCast_mul] at *
  have e1 : (a1.num * (b1.den : Int) + -b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) =
            k1 * ((a1.den : Int) * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by rw [hk1]
  have e2 : (a2.num * (b2.den : Int) + -b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) =
            k2 * ((a2.den : Int) * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by rw [hk2]
  grind

private theorem modOneEq_sub {a1 a2 b1 b2 : Q} (h1 : ModOneEq a1 b1) (h2 : ModOneEq a2 b2) :
    ModOneEq (sub a1 a2) (sub b1 b2) := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨k1 - k2, ?_⟩
  unfold equiv sub add neg ofInt at *
  simp only [Int.ofNat_one, Int.mul_one, Int.natCast_mul] at *
  have e1 : (a1.num * (b1.den : Int) + -b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) =
            k1 * ((a1.den : Int) * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by rw [hk1]
  have e2 : (a2.num * (b2.den : Int) + -b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) =
            k2 * ((a2.den : Int) * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by rw [hk2]
  grind

private theorem modOneEq_mul_int (c : Int) {a b : Q} (h : ModOneEq a b) :
    ModOneEq (mul (ofInt c) a) (mul (ofInt c) b) := by
  rcases h with ⟨k, hk⟩
  refine ⟨c * k, ?_⟩
  unfold equiv sub add neg mul ofInt at *
  simp only [Int.ofNat_one, Int.mul_one, Int.one_mul, Int.natCast_mul] at *
  have e1 : c * (a.num * (b.den : Int) + -b.num * (a.den : Int)) = c * (k * ((a.den : Int) * (b.den : Int))) := by rw [hk]
  grind

private theorem int_of_modOneEq_range {a b : Q} (h : ModOneEq a b) :
    ∃ k : Int, equiv (sub a b) (ofInt k) := h

private theorem int_between_lt {k a b : Int} (h1 : a < k) (h2 : k < b) :
    a + 1 ≤ k ∧ k ≤ b - 1 := by omega

private theorem modOneEq_int_lt_of_lt {x : Q} {k m : Int}
    (hk : equiv x (ofInt k)) (h : lt x (ofInt m)) : k < m := by
  unfold equiv lt ofInt at *
  simp only [Int.ofNat_one, Int.mul_one] at *
  have hx := den_pos_int x
  have h1 : k * (x.den : Int) < m * (x.den : Int) := by omega
  exact Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt hx)

private theorem modOneEq_int_gt_of_gt {x : Q} {k m : Int}
    (hk : equiv x (ofInt k)) (h : lt (ofInt m) x) : m < k := by
  unfold equiv lt ofInt at *
  simp only [Int.ofNat_one, Int.mul_one] at *
  have hx := den_pos_int x
  have h1 : m * (x.den : Int) < k * (x.den : Int) := by omega
  exact Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt hx)

end Q

-- ============================================================================
-- SECTION 2: DOMAIN INVARIANCE & PARAMETER GEOMETRY (EXACT RATIONAL CHECKS)
-- ============================================================================

private theorem params_geometry_checks :
    Q.lt (Q.mkPos (-1) 100 Q.pos_100) (Q.mul (Q.neg halfQ) kapParam) ∧
    Q.lt (Q.mkPos (-1) 100 Q.pos_100) (Q.sub (Q.mul gParam tMax) (Q.mul halfQ kapParam)) ∧
    Q.lt (Q.add (Q.mul (Q.neg halfQ) (Q.mul gParam tMax))
                (Q.add threeQuartersQ (Q.mul halfQ (Q.sub tMax (Q.mul gParam domHi)))))
         (Q.ofInt 1) ∧
    Q.lt (Q.mul halfQ kapParam) (Q.mul halfQ (Q.sub tMax (Q.mul gParam domHi))) ∧
    Q.lt (Q.ofInt 0) aParam ∧
    Q.lt (Q.ofInt 0) bParam ∧
    Q.lt gParam (Q.ofInt 0) ∧
    Q.lt (Q.ofInt 0) tMax ∧
    Q.lt (Q.ofInt 0) kapParam ∧
    Q.lt (Q.ofInt 0) d0Param ∧
    Q.equiv (Q.add (Q.mul (Q.ofInt 2) aParam) gParam) bParam ∧
    Q.equiv (Q.mul tMax invTMax) (Q.ofInt 1) ∧
    -- Domain invariance arithmetic margins:
    Q.lt (Q.add (Q.mul (Q.neg gParam) (Q.mkPos 10349 24576 Q.pos_24576)) kapParam)
         (Q.mkPos 1 12 Q.pos_12) ∧
    Q.lt (Q.add halfQ (Q.mul (Q.ofInt 2) d0Param))
         (Q.mul (Q.mkPos 9 20 Q.pos_20) (bOf tMax)) ∧
    Q.lt (Q.mul (Q.neg gParam) (Q.mkPos 9 20 Q.pos_20)) (Q.mkPos 1 12 Q.pos_12) ∧
    Q.lt (Q.mul (Q.ofInt 4) d0Param) halfQ ∧
    Q.lt (Q.mul (Q.ofInt 6) d0Param) (Q.mul (Q.ofInt 3) (Q.mul bParam tMax)) ∧
    Q.lt (Q.ofInt 0) (bOf tMax) ∧
    Q.lt (Q.sub halfQ (Q.mul (Q.ofInt 2) d0Param)) (Q.mul (bOf tMax) markHi) ∧
    Q.lt (Q.mul (Q.ofInt 2) (Q.mul bParam domHi)) (Q.mkPos 5 2 Q.pos_2) := by
  decide

private theorem deltaOf_bounds {t : Q} (ht0 : Q.le (Q.ofInt 0) t) (htT : Q.le t tMax) :
    Q.le (Q.ofInt 0) (deltaOf t) ∧ Q.le (deltaOf t) d0Param := by
  have hd0 : Q.le (Q.ofInt 0) d0Param := Q.le_of_lt params_geometry_checks.2.2.2.2.2.2.2.2.2.1
  have hinv : Q.le (Q.ofInt 0) invTMax := by decide
  have h0 : Q.le (Q.ofInt 0) (Q.mul t invTMax) := Q.mul_nonneg ht0 hinv
  have h1 : Q.le (Q.mul t invTMax) (Q.ofInt 1) := by
    have hm := Q.mul_le_mul_of_nonneg_right htT hinv
    exact Q.le_of_equiv_right params_geometry_checks.2.2.2.2.2.2.2.2.2.2.2.1 hm
  constructor
  · exact Q.mul_nonneg hd0 (Q.sub_nonneg_of_le h1)
  · have hsub : Q.le (Q.sub (Q.ofInt 1) (Q.mul t invTMax)) (Q.ofInt 1) := by
      have : Q.equiv (Q.sub (Q.ofInt 1) (Q.ofInt 0)) (Q.ofInt 1) := by decide
      exact Q.le_of_equiv_right this (Q.sub_le_sub (Q.le_refl _) h0)
    have hm := Q.mul_le_mul_of_nonneg_left hsub hd0
    have h1r : Q.equiv (Q.mul d0Param (Q.ofInt 1)) d0Param := by decide
    exact Q.le_of_equiv_right h1r hm

private theorem bOf_bounds {t : Q} (ht0 : Q.le (Q.ofInt 0) t) (htT : Q.le t tMax) :
    Q.le (bOf tMax) (bOf t) ∧ Q.le (bOf t) bParam ∧ Q.lt (Q.ofInt 0) (bOf t) := by
  -- Notice b(t) = B - 6*d0 + (6*d0/T - 3*B)*t, and slope (6*d0/T - 3*B) < 0 since 6*d0 < 3*B*T!
  have hslope : Q.lt (Q.sub (Q.mul (Q.ofInt 6) (Q.mul d0Param invTMax)) (Q.mul (Q.ofInt 3) bParam)) (Q.ofInt 0) := by
    decide
  have hlin : ∀ s : Q,
      Q.equiv (bOf s)
        (Q.add (Q.sub bParam (Q.mul (Q.ofInt 6) d0Param))
               (Q.mul (Q.sub (Q.mul (Q.ofInt 6) (Q.mul d0Param invTMax)) (Q.mul (Q.ofInt 3) bParam)) s)) := by
    intro s
    unfold bOf deltaOf Q.equiv Q.sub Q.add Q.neg Q.mul Q.ofInt bParam d0Param invTMax Q.mkPos
    simp only [Int.natCast_mul, Int.ofNat_one]
    grind
  have hleT : Q.le (bOf tMax) (bOf t) := by
    have hmul := Q.mul_le_mul_of_nonpos_left htT (Q.le_of_lt hslope)
    have hadd := Q.add_le_add (Q.le_refl (Q.sub bParam (Q.mul (Q.ofInt 6) d0Param))) hmul
    exact Q.le_of_equiv_left (Q.equiv_symm (hlin tMax)) (Q.le_of_equiv_right (Q.equiv_symm (hlin t)) hadd)
  have hleB : Q.le (bOf t) bParam := by
    have h0' : Q.le (Q.mul (Q.ofInt 3) t) (Q.mul (Q.ofInt 3) tMax) := Q.mul_le_mul_of_nonneg_left htT (by decide)
    have h3t : Q.le (Q.ofInt 0) (Q.mul (Q.ofInt 3) t) := Q.mul_nonneg (by decide) ht0
    have hsub1 : Q.le (Q.sub (Q.ofInt 1) (Q.mul (Q.ofInt 3) t)) (Q.ofInt 1) := by
      have : Q.equiv (Q.sub (Q.ofInt 1) (Q.ofInt 0)) (Q.ofInt 1) := by decide
      exact Q.le_of_equiv_right this (Q.sub_le_sub (Q.le_refl _) h3t)
    have hB1 : Q.le (Q.mul bParam (Q.sub (Q.ofInt 1) (Q.mul (Q.ofInt 3) t))) bParam := by
      have hm := Q.mul_le_mul_of_nonneg_left hsub1 (Q.le_of_lt params_geometry_checks.2.2.2.2.2.1)
      have h1r : Q.equiv (Q.mul bParam (Q.ofInt 1)) bParam := by decide
      exact Q.le_of_equiv_right h1r hm
    have hd := (deltaOf_bounds ht0 htT).1
    have h6d : Q.le (Q.ofInt 0) (Q.mul (Q.ofInt 6) (deltaOf t)) := Q.mul_nonneg (by decide) hd
    have hsub2 := Q.sub_le_sub hB1 h6d
    have hr0 : Q.equiv (Q.sub bParam (Q.ofInt 0)) bParam := by
      unfold Q.equiv Q.sub Q.add Q.neg Q.ofInt; simp
    exact Q.le_of_equiv_right hr0 hsub2
  have hpos : Q.lt (Q.ofInt 0) (bOf t) :=
    Q.lt_of_lt_of_le params_geometry_checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hleT
  exact ⟨hleT, hleB, hpos⟩

private theorem vOf_eq_zero (st : TowerState) (ht0 : st.t.num = 0) :
    Q.equiv (vOf st) (Q.mul bParam st.x) := by
  unfold vOf uOf
  simp only [ht0, beq_self_eq_true, ↓reduceIte]
  unfold Q.equiv Q.add Q.mul Q.ofInt aParam bParam gParam Q.mkPos
  simp only [Int.natCast_mul, Int.ofNat_one]
  grind

private theorem vOf_eq_pos (st : TowerState) (htp : st.t.num ≠ 0) :
    Q.equiv (vOf st) (Q.sub (Q.mul (bOf st.t) st.x) (Q.mul (Q.ofInt 2) (Q.mul st.sig.toQ (deltaOf st.t)))) := by
  unfold vOf uOf
  have hbf : (st.t.num == 0) = false := beq_false_of_ne htp
  simp only [hbf, Bool.false_eq_true, ↓reduceIte]
  simp only [Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, Q.ofInt, halfQ, Q.mkPos, Int.natCast_mul, Int.ofNat_one]
  grind

private theorem qShOf_bounds {st : TowerState} (hst : ValidState st) :
    Q.le (Q.mul gParam tMax) (qShOf st) ∧
    Q.le (qShOf st) (Q.mul (Q.neg halfQ) (Q.mul gParam tMax)) := by
  rcases hst with ⟨ht0, htT, _⟩
  unfold qShOf
  by_cases hz : st.t.num = 0
  · simp only [hz, beq_self_eq_true, ↓reduceIte]
    constructor <;> decide
  · have hbf : (st.t.num == 0) = false := beq_false_of_ne hz
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    cases hsig : st.sig
    · simp only [BranchSign.toQ]
      have hng : Q.le (Q.ofInt 0) (Q.mul (Q.neg halfQ) gParam) := by decide
      have heq : Q.equiv (Q.mul (Q.neg halfQ) (Q.mul gParam (Q.mul (Q.ofInt 1) st.t)))
                         (Q.mul (Q.mul (Q.neg halfQ) gParam) st.t) := by
        unfold Q.equiv Q.mul Q.neg Q.ofInt; simp only [Int.natCast_mul, Int.ofNat_one]; grind
      constructor
      · have h0 : Q.le (Q.ofInt 0) (Q.mul (Q.mul (Q.neg halfQ) gParam) st.t) := Q.mul_nonneg hng ht0
        have hgt : Q.le (Q.mul gParam tMax) (Q.ofInt 0) := by decide
        exact Q.le_of_equiv_right (Q.equiv_symm heq) (Q.le_trans hgt h0)
      · have h1 := Q.mul_le_mul_of_nonneg_left htT hng
        have heqT : Q.equiv (Q.mul (Q.mul (Q.neg halfQ) gParam) tMax)
                            (Q.mul (Q.neg halfQ) (Q.mul gParam tMax)) := by
          unfold Q.equiv Q.mul Q.neg; simp only [Int.natCast_mul]; grind
        exact Q.le_of_equiv_left (Q.equiv_symm heq) (Q.le_of_equiv_right heqT h1)
    · simp only [BranchSign.toQ]
      have heq : Q.equiv (Q.mul (Q.neg halfQ) (Q.mul gParam (Q.mul (Q.ofInt (-2)) st.t)))
                         (Q.mul gParam st.t) := by
        unfold Q.equiv Q.mul Q.neg halfQ Q.ofInt Q.mkPos
        simp only [Int.natCast_mul, Int.ofNat_one]; grind
      have hg : Q.le gParam (Q.ofInt 0) := Q.le_of_lt params_geometry_checks.2.2.2.2.2.2.1
      constructor
      · exact Q.le_of_equiv_right (Q.equiv_symm heq) (Q.mul_le_mul_of_nonpos_left htT hg)
      · have hle0 : Q.le (Q.mul gParam st.t) (Q.ofInt 0) := by
          have := Q.mul_le_mul_of_nonpos_left ht0 hg
          have hz0 : Q.equiv (Q.mul gParam (Q.ofInt 0)) (Q.ofInt 0) := by
            unfold Q.equiv Q.mul Q.ofInt; simp
          exact Q.le_of_equiv_right hz0 this
        have hpos : Q.le (Q.ofInt 0) (Q.mul (Q.neg halfQ) (Q.mul gParam tMax)) := by decide
        exact Q.le_of_equiv_left (Q.equiv_symm heq) (Q.le_trans hle0 hpos)

private theorem validState_x_bounds {st : TowerState} (hst : ValidState st) :
    Q.le domLo st.x ∧ Q.le st.x domHi ∧
    Q.le (Q.neg kapParam) st.h ∧ Q.le st.h kapParam := by
  rcases hst with ⟨_, _, ⟨_, hx1, hx2, hh1, hh2⟩ | ⟨_, hx1, hx2, hh0⟩⟩
  · exact ⟨hx1, hx2, hh1, hh2⟩
  · refine ⟨Q.le_trans (by decide) hx1, Q.le_trans hx2 (by decide), ?_, ?_⟩
    · exact Q.le_of_equiv_right (Q.equiv_symm hh0) (by decide)
    · exact Q.le_of_equiv_left (Q.equiv_symm hh0) (by decide)

private theorem pOf_bounds {st : TowerState} (hst : ValidState st) :
    Q.le (Q.mul (Q.neg halfQ) kapParam) (pOf st) ∧
    Q.le (pOf st) (Q.mul halfQ (Q.sub tMax (Q.mul gParam domHi))) := by
  have ⟨_, hxhi, hhlo, hhhi⟩ := validState_x_bounds hst
  constructor
  · have h1 : Q.le (Q.mul (Q.neg halfQ) kapParam) (Q.mul halfQ st.h) := by
      have hm := Q.mul_le_mul_of_nonneg_left hhlo (by decide : Q.le (Q.ofInt 0) halfQ)
      have heq : Q.equiv (Q.mul (Q.neg halfQ) kapParam) (Q.mul halfQ (Q.neg kapParam)) := by
        unfold Q.equiv Q.mul Q.neg; simp only [Int.natCast_mul]; grind
      exact Q.le_of_equiv_left (Q.equiv_symm heq) hm
    exact Q.le_trans h1 (Q.le_maxQ_left _ _)
  · apply Q.maxQ_le
    · have hm := Q.mul_le_mul_of_nonneg_left hhhi (by decide : Q.le (Q.ofInt 0) halfQ)
      exact Q.le_trans hm (Q.le_of_lt params_geometry_checks.2.2.2.1)
    · apply Q.le_trans (Q.minQ_le_right _ _)
      have hg : Q.le gParam (Q.ofInt 0) := Q.le_of_lt params_geometry_checks.2.2.2.2.2.2.1
      have hgx := Q.mul_le_mul_of_nonpos_left hxhi hg
      exact Q.mul_le_mul_of_nonneg_left (Q.sub_le_sub (Q.le_refl tMax) hgx) (by decide)

private theorem validState_t_zero_or_pos {st : TowerState} (hst : ValidState st) :
    (st.t.num = 0 ∧ Q.le domLo st.x ∧ Q.le st.x domHi ∧
      Q.le (Q.neg kapParam) st.h ∧ Q.le st.h kapParam) ∨
    (st.t.num ≠ 0 ∧ Q.lt (Q.ofInt 0) st.t ∧ Q.le markLo st.x ∧ Q.le st.x markHi ∧
      Q.equiv st.h (Q.ofInt 0)) := by
  rcases hst with ⟨_, _, ⟨ht0, hx1, hx2, hh1, hh2⟩ | ⟨htp, hx1, hx2, hh0⟩⟩
  · left; exact ⟨(Q.equiv_zero_iff st.t).mp ht0, hx1, hx2, hh1, hh2⟩
  · right
    have hne : st.t.num ≠ 0 := by
      unfold Q.lt Q.ofInt at htp; simp at htp; omega
    exact ⟨hne, htp, hx1, hx2, hh0⟩

theorem tower_domain_invariance (st : TowerState) (w : Q) (hst : ValidState st)
    (hlo : Q.lt (pOf st) (Q.sub w (qShOf st)))
    (hhi : Q.lt (Q.sub w (qShOf st)) (Q.minQ (Q.add threeQuartersQ (pOf st)) (Q.add halfQ (uOf st)))) :
    let y := Q.sub w (qShOf st)
    Q.lt (Q.mkPos (-1) 100 Q.pos_100) w ∧
    Q.lt w (Q.ofInt 1) ∧
    (Q.lt (Q.ofInt 0) (tNextOf st) → Q.lt (Q.ofInt 0) st.x) ∧
    (Q.lt y (Q.add halfQ (pOf st)) → ValidState (lowChild st y)) ∧
    (Q.lt (Q.add halfQ (pOf st)) y → ValidState (highChild st y)) := by
  intro y
  have hy_lo : Q.lt (pOf st) y := hlo
  have hy_hi1 : Q.lt y (Q.add threeQuartersQ (pOf st)) := Q.lt_of_lt_of_le hhi (Q.minQ_le_left _ _)
  have hy_hi2 : Q.lt y (Q.add halfQ (uOf st)) := Q.lt_of_lt_of_le hhi (Q.minQ_le_right _ _)
  have hw_eq : Q.equiv w (Q.add (qShOf st) y) := by
    change Q.equiv w (Q.add (qShOf st) (Q.sub w (qShOf st)))
    simp only [Q.equiv, Q.sub, Q.add, Q.neg, Int.natCast_mul]; grind
  have ⟨hqlo, hqhi⟩ := qShOf_bounds hst
  have ⟨hplo, hphi⟩ := pOf_bounds hst
  have hw_lo : Q.lt (Q.mkPos (-1) 100 Q.pos_100) w := by
    have h1 : Q.lt (Q.add (Q.mul gParam tMax) (Q.mul (Q.neg halfQ) kapParam)) (Q.add (qShOf st) y) :=
      Q.add_lt_add_of_le_of_lt hqlo (Q.lt_of_le_of_lt hplo hy_lo)
    have h2 : Q.equiv (Q.sub (Q.mul gParam tMax) (Q.mul halfQ kapParam))
                      (Q.add (Q.mul gParam tMax) (Q.mul (Q.neg halfQ) kapParam)) := by
      unfold Q.equiv Q.sub Q.add Q.neg Q.mul; simp only [Int.natCast_mul]; grind
    have h3 := Q.lt_trans params_geometry_checks.2.1 (Q.lt_of_equiv_left (Q.equiv_symm h2) h1)
    exact Q.lt_of_equiv_right (Q.equiv_symm hw_eq) h3
  have hw_hi : Q.lt w (Q.ofInt 1) := by
    have h1 : Q.lt (Q.add (qShOf st) y)
                   (Q.add (Q.mul (Q.neg halfQ) (Q.mul gParam tMax))
                          (Q.add threeQuartersQ (Q.mul halfQ (Q.sub tMax (Q.mul gParam domHi))))) :=
      Q.add_lt_add_of_le_of_lt hqhi (Q.lt_of_lt_of_le hy_hi1 (Q.add_le_add (Q.le_refl _) hphi))
    exact Q.lt_of_equiv_left (Q.equiv_symm hw_eq) (Q.lt_trans h1 params_geometry_checks.2.2.1)
  -- Helper: v > 1/2 -> x > 0
  have hv_pos_x : Q.lt halfQ (vOf st) → Q.lt (Q.ofInt 0) st.x := by
    intro hvg
    rcases validState_t_zero_or_pos hst with ⟨hz, _⟩ | ⟨hne, htp, _⟩
    · have hvb := vOf_eq_zero st hz
      have hBx : Q.lt halfQ (Q.mul bParam st.x) := Q.lt_of_equiv_right hvb hvg
      have h0 : Q.lt (Q.ofInt 0) (Q.mul bParam st.x) := Q.lt_trans (by decide) hBx
      unfold Q.lt Q.mul Q.ofInt bParam Q.mkPos at h0
      simp only [Int.natCast_mul, Int.ofNat_one, Int.zero_mul, Int.mul_one] at h0
      unfold Q.lt Q.ofInt; simp; omega
    · have hvp := vOf_eq_pos st hne
      have hbx := Q.lt_of_equiv_right hvp hvg
      have ⟨hdlo, hdhi⟩ := deltaOf_bounds hst.1 hst.2.1
      have h2sd : Q.le (Q.mul (Q.ofInt (-4)) d0Param) (Q.mul (Q.ofInt 2) (Q.mul st.sig.toQ (deltaOf st.t))) := by
        cases st.sig
        · simp only [BranchSign.toQ]
          have h0 : Q.le (Q.ofInt 0) (Q.mul (Q.ofInt 2) (Q.mul (Q.ofInt 1) (deltaOf st.t))) :=
            Q.mul_nonneg (by decide) (Q.mul_nonneg (by decide) hdlo)
          exact Q.le_trans (by decide) h0
        · simp only [BranchSign.toQ]
          have hm := Q.mul_le_mul_of_nonpos_left hdhi (by decide : Q.le (Q.ofInt (-4)) (Q.ofInt 0))
          have heq : Q.equiv (Q.mul (Q.ofInt (-4)) (deltaOf st.t))
                             (Q.mul (Q.ofInt 2) (Q.mul (Q.ofInt (-2)) (deltaOf st.t))) := by
            unfold Q.equiv Q.mul Q.ofInt; simp only [Int.natCast_mul, Int.ofNat_one]; grind
          exact Q.le_of_equiv_right heq hm
      have hpos : Q.lt (Q.ofInt 0) (Q.mul (bOf st.t) st.x) := by
        have h1 := Q.add_lt_add_of_lt_of_le hbx h2sd
        have heqR : Q.equiv (Q.add (Q.sub (Q.mul (bOf st.t) st.x) (Q.mul (Q.ofInt 2) (Q.mul st.sig.toQ (deltaOf st.t))))
                                   (Q.mul (Q.ofInt 2) (Q.mul st.sig.toQ (deltaOf st.t))))
                            (Q.mul (bOf st.t) st.x) := by
          simp only [Q.equiv, Q.sub, Q.add, Q.neg, Int.natCast_mul]; grind
        have h1' := Q.lt_of_equiv_right heqR h1
        have hL : Q.lt (Q.ofInt 0) (Q.add halfQ (Q.mul (Q.ofInt (-4)) d0Param)) := by decide
        exact Q.lt_trans hL h1'
      have hbpos := (bOf_bounds hst.1 hst.2.1).2.2
      unfold Q.lt Q.mul Q.ofInt at hpos
      unfold Q.lt Q.ofInt at hbpos
      simp only [Int.natCast_mul, Int.ofNat_one, Int.zero_mul, Int.mul_one] at hpos hbpos
      unfold Q.lt Q.ofInt; simp
      by_cases h : 0 < st.x.num
      · exact h
      · have h1 : 0 ≤ -st.x.num := by omega
        have := Int.mul_nonneg (Int.le_of_lt hbpos) h1
        grind
  have htNext_pos_x : Q.lt (Q.ofInt 0) (tNextOf st) → Q.lt (Q.ofInt 0) st.x := by
    intro ht'
    apply hv_pos_x
    cases Q.lt_or_ge halfQ (vOf st) with
    | inl h => exact h
    | inr hvle =>
      exfalso
      have hsub : Q.le (Q.sub (vOf st) halfQ) (Q.ofInt 0) := by
        have := Q.sub_le_sub hvle (Q.le_refl halfQ)
        have hz : Q.equiv (Q.sub halfQ halfQ) (Q.ofInt 0) := by decide
        exact Q.le_of_equiv_right hz this
      have hmin : Q.le (Q.minQ tMax (Q.sub (vOf st) halfQ)) (Q.ofInt 0) :=
        Q.le_trans (Q.minQ_le_right _ _) hsub
      have hmax : Q.le (tNextOf st) (Q.ofInt 0) := Q.maxQ_le (Q.le_refl _) hmin
      exact Q.lt_irrefl _ (Q.lt_of_lt_of_le ht' hmax)
  -- Helper: tNextOf st is in [0, T]
  have ht'_bounds : Q.le (Q.ofInt 0) (tNextOf st) ∧ Q.le (tNextOf st) tMax := by
    refine ⟨Q.le_maxQ_left _ _, Q.maxQ_le (Q.le_of_lt params_geometry_checks.2.2.2.2.2.2.2.1) (Q.minQ_le_left _ _)⟩
  -- Prove ValidState for both branches cleanly by splitting on vOf st <= 1/2 vs 1/2 < vOf st!
  have hvalid_both :
      (Q.lt y (Q.add halfQ (pOf st)) → ValidState (lowChild st y)) ∧
      (Q.lt (Q.add halfQ (pOf st)) y → ValidState (highChild st y)) := by
    cases Q.lt_or_ge halfQ (vOf st) with
    | inl hvg =>
      -- Case v > 1/2: t' > 0, h' = 0, p = (t' - g*x)/2, and x' lies in J = [-1/3, 2/3]!
      have hx_pos : Q.lt (Q.ofInt 0) st.x := hv_pos_x hvg
      have ht'_pos : Q.lt (Q.ofInt 0) (tNextOf st) := by
        have hsub : Q.lt (Q.ofInt 0) (Q.sub (vOf st) halfQ) := Q.sub_pos_of_lt hvg
        have hmin : Q.lt (Q.ofInt 0) (Q.minQ tMax (Q.sub (vOf st) halfQ)) := by
          unfold Q.minQ; split
          · exact params_geometry_checks.2.2.2.2.2.2.2.1
          · exact hsub
        exact Q.lt_of_lt_of_le hmin (Q.le_maxQ_right _ _)
      have ht'_ne : (tNextOf st).num ≠ 0 := by
        unfold Q.lt Q.ofInt at ht'_pos; simp at ht'_pos; omega
      -- Show tNextOf st = min(T, v - 1/2), so pOf st = (t' - g*x)/2!
      have ht'_eq_min : Q.equiv (tNextOf st) (Q.minQ tMax (Q.sub (vOf st) halfQ)) := by
        apply Q.maxQ_eq_right
        unfold Q.minQ; split
        · exact Q.le_of_lt params_geometry_checks.2.2.2.2.2.2.2.1
        · exact Q.le_of_lt (Q.sub_pos_of_lt hvg)
      have hmin_eq : Q.equiv (Q.minQ (Q.sub (uOf st) quarterQ) (Q.mul halfQ (Q.sub tMax (Q.mul gParam st.x))))
                             (Q.mul halfQ (Q.sub (tNextOf st) (Q.mul gParam st.x))) := by
        have h1 : Q.equiv (Q.sub (uOf st) quarterQ) (Q.mul halfQ (Q.sub (Q.sub (vOf st) halfQ) (Q.mul gParam st.x))) := by
          unfold vOf Q.equiv Q.sub Q.add Q.neg Q.mul halfQ quarterQ Q.ofInt Q.mkPos
          simp only [Int.natCast_mul, Int.ofNat_one]; grind
        have hpos2 : Q.le (Q.ofInt 0) halfQ := by decide
        have hcases : Q.le tMax (Q.sub (vOf st) halfQ) ∨ Q.le (Q.sub (vOf st) halfQ) tMax := Q.le_total _ _
        rcases hcases with hle | hle
        · have hm1 : Q.equiv (tNextOf st) tMax := Q.equiv_trans ht'_eq_min (Q.minQ_eq_left hle)
          have hle2 : Q.le (Q.mul halfQ (Q.sub tMax (Q.mul gParam st.x))) (Q.sub (uOf st) quarterQ) :=
            Q.le_of_equiv_right (Q.equiv_symm h1) (Q.mul_le_mul_of_nonneg_left (Q.sub_le_sub hle (Q.le_refl _)) hpos2)
          exact Q.equiv_trans (Q.minQ_eq_right hle2) (Q.mul_equiv_congr (Q.equiv_refl _) (Q.sub_equiv_congr (Q.equiv_symm hm1) (Q.equiv_refl _)))
        · have hm1 : Q.equiv (tNextOf st) (Q.sub (vOf st) halfQ) := Q.equiv_trans ht'_eq_min (Q.minQ_eq_right hle)
          have hle2 : Q.le (Q.sub (uOf st) quarterQ) (Q.mul halfQ (Q.sub tMax (Q.mul gParam st.x))) :=
            Q.le_of_equiv_left (Q.equiv_symm h1) (Q.mul_le_mul_of_nonneg_left (Q.sub_le_sub hle (Q.le_refl _)) hpos2)
          exact Q.equiv_trans (Q.minQ_eq_left hle2)
            (Q.equiv_trans h1 (Q.mul_equiv_congr (Q.equiv_refl _) (Q.sub_equiv_congr (Q.equiv_symm hm1) (Q.equiv_refl _))))
      -- Also h/2 <= (t' - g*x)/2 since h <= kap, -g*x > 0? Wait: t' > 0 AND x > 0 AND -g > 0, check if h <= -g*x OR t' > kap?
      -- Even simpler: wait! If t = 0 and v > 1/2, then B*x > 1/2, so x > 1/(2B), and (-g)*x > (-g)/(2B) > kap >= h!
      -- If t > 0, then h = 0 <= (t' - g*x)/2 directly!
      have h_le_min : Q.le (Q.mul halfQ st.h) (Q.mul halfQ (Q.sub (tNextOf st) (Q.mul gParam st.x))) := by
        apply Q.mul_le_mul_of_nonneg_left _ (by decide)
        rcases validState_t_zero_or_pos hst with ⟨hz, _, _, _, hhhi⟩ | ⟨_, _, _, _, hh0⟩
        · have hBx : Q.lt halfQ (Q.mul bParam st.x) := Q.lt_of_equiv_right (vOf_eq_zero st hz) hvg
          have hgx_big : Q.lt kapParam (Q.mul (Q.neg gParam) st.x) := by
            have hcmp : Q.lt (Q.mul bParam kapParam) (Q.mul (Q.neg gParam) halfQ) := by decide
            have h1 := Q.mul_lt_mul_of_pos_left hBx (by decide : Q.lt (Q.ofInt 0) (Q.neg gParam))
            have h2 := Q.lt_trans hcmp h1
            have heq : Q.equiv (Q.mul (Q.neg gParam) (Q.mul bParam st.x))
                               (Q.mul bParam (Q.mul (Q.neg gParam) st.x)) := by
              unfold Q.equiv Q.mul Q.neg; simp only [Int.natCast_mul]; grind
            have h3 := Q.lt_of_equiv_right heq h2
            unfold Q.lt Q.mul at h3 ⊢
            have hb : (0 : Int) < bParam.num := by decide
            have hbd := Q.den_pos_int bParam
            simp only [Int.natCast_mul] at h3
            have h4 : kapParam.num * ((Q.mul (Q.neg gParam) st.x).den : Int) * (bParam.num * (bParam.den : Int)) <
                      (Q.mul (Q.neg gParam) st.x).num * (kapParam.den : Int) * (bParam.num * (bParam.den : Int)) := by
              simp only [Q.mul, Q.neg, Int.natCast_mul] at h3 ⊢; grind
            exact Int.lt_of_mul_lt_mul_right h4 (Int.le_of_lt (Int.mul_pos hb hbd))
          have hng_le : Q.le (Q.mul (Q.neg gParam) st.x) (Q.sub (tNextOf st) (Q.mul gParam st.x)) := by
            have heq : Q.equiv (Q.add (Q.ofInt 0) (Q.mul (Q.neg gParam) st.x)) (Q.mul (Q.neg gParam) st.x) := by
              unfold Q.equiv Q.add Q.ofInt; simp
            have heq2 : Q.equiv (Q.add (tNextOf st) (Q.mul (Q.neg gParam) st.x)) (Q.sub (tNextOf st) (Q.mul gParam st.x)) := by
              simp only [Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, Int.natCast_mul]; grind
            exact Q.le_of_equiv_left heq (Q.le_of_equiv_right heq2 (Q.add_le_add ht'_bounds.1 (Q.le_refl _)))
          exact Q.le_trans hhhi (Q.le_trans (Q.le_of_lt hgx_big) hng_le)
        · have hng : Q.le (Q.ofInt 0) (Q.mul (Q.neg gParam) st.x) :=
            Q.mul_nonneg (by decide) (Q.le_of_lt hx_pos)
          have hsum : Q.le (Q.ofInt 0) (Q.sub (tNextOf st) (Q.mul gParam st.x)) := by
            have hadd := Q.add_le_add ht'_bounds.1 hng
            have heq0 : Q.equiv (Q.add (Q.ofInt 0) (Q.ofInt 0)) (Q.ofInt 0) := by decide
            have heq2 : Q.equiv (Q.add (tNextOf st) (Q.mul (Q.neg gParam) st.x)) (Q.sub (tNextOf st) (Q.mul gParam st.x)) := by
              simp only [Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, Int.natCast_mul]; grind
            exact Q.le_of_equiv_left heq0 (Q.le_of_equiv_right heq2 hadd)
          exact Q.le_of_equiv_left (Q.equiv_symm hh0) hsum
      have hp_eq : Q.equiv (pOf st) (Q.mul halfQ (Q.sub (tNextOf st) (Q.mul gParam st.x))) := by
        have hle' := Q.le_of_equiv_right (Q.equiv_symm hmin_eq) h_le_min
        exact Q.equiv_trans (Q.maxQ_eq_right hle') hmin_eq
      constructor
      · intro hylow
        refine ⟨ht'_bounds.1, ht'_bounds.2, Or.inr ⟨ht'_pos, ?_, ?_, ?_⟩⟩
        · -- x' = 2*(y - p) - 1/3 > -1/3 since y > p = (t' - g*x)/2
          have h1 := Q.lt_of_equiv_left hp_eq hy_lo
          have hsub : Q.le (Q.ofInt 0) (Q.sub y (Q.mul halfQ (Q.sub (tNextOf st) (Q.mul gParam st.x)))) :=
            Q.sub_nonneg_of_le (Q.le_of_lt h1)
          have hmul := Q.mul_le_mul_of_nonneg_left hsub (by decide : Q.le (Q.ofInt 0) (Q.ofInt 2))
          have hsub3 := Q.sub_le_sub hmul (Q.le_refl thirdQ)
          have heqR : Q.equiv (Q.sub (Q.mul (Q.ofInt 2) (Q.sub y (Q.mul halfQ (Q.sub (tNextOf st) (Q.mul gParam st.x))))) thirdQ)
                              (lowChild st y).x := by
            unfold lowChild lowChildWith Q.equiv Q.sub Q.add Q.neg Q.mul halfQ thirdQ Q.ofInt Q.mkPos
            simp only [Int.natCast_mul, Int.ofNat_one]; grind
          have heqL : Q.equiv (Q.sub (Q.mul (Q.ofInt 2) (Q.ofInt 0)) thirdQ) markLo := by decide
          exact Q.le_of_equiv_left heqL (Q.le_of_equiv_right heqR hsub3)
        · -- x' < 2/3 since y < 1/2 + p
          have h1 := Q.lt_of_equiv_right (Q.add_equiv_congr (Q.equiv_refl _) hp_eq) hylow
          have h2 : Q.le (lowChild st y).x markHi := by
            -- x' = 2*(y - p) - 1/3 < 2*(1/2) - 1/3 = 2/3
            have hsub : Q.le (Q.sub y (Q.mul halfQ (Q.sub (tNextOf st) (Q.mul gParam st.x)))) halfQ := by
              have := Q.sub_le_sub (Q.le_of_lt h1) (Q.le_refl (Q.mul halfQ (Q.sub (tNextOf st) (Q.mul gParam st.x))))
              have heq : Q.equiv (Q.sub (Q.add halfQ (Q.mul halfQ (Q.sub (tNextOf st) (Q.mul gParam st.x))))
                                        (Q.mul halfQ (Q.sub (tNextOf st) (Q.mul gParam st.x)))) halfQ := by
                simp only [Q.equiv, Q.sub, Q.add, Q.neg, Int.natCast_mul]; grind
              exact Q.le_of_equiv_right heq this
            have hmul := Q.mul_le_mul_of_nonneg_left hsub (by decide : Q.le (Q.ofInt 0) (Q.ofInt 2))
            have hsub3 := Q.sub_le_sub hmul (Q.le_refl thirdQ)
            have heqL : Q.equiv (lowChild st y).x
                                (Q.sub (Q.mul (Q.ofInt 2) (Q.sub y (Q.mul halfQ (Q.sub (tNextOf st) (Q.mul gParam st.x))))) thirdQ) := by
              unfold lowChild lowChildWith Q.equiv Q.sub Q.add Q.neg Q.mul halfQ thirdQ Q.ofInt Q.mkPos
              simp only [Int.natCast_mul, Int.ofNat_one]; grind
            have heqR : Q.equiv (Q.sub (Q.mul (Q.ofInt 2) halfQ) thirdQ) markHi := by decide
            exact Q.le_of_equiv_left (Q.equiv_symm heqL) (Q.le_of_equiv_right heqR hsub3)
          exact h2
        · unfold lowChild lowChildWith
          have hbf : ((tNextOf st).num == 0) = false := beq_false_of_ne ht'_ne
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          exact Q.equiv_refl _
      · intro hyhigh
        refine ⟨ht'_bounds.1, ht'_bounds.2, Or.inr ⟨ht'_pos, ?_, ?_, ?_⟩⟩
        · -- high branch: y < 3/4 + p => x' = 2/3 - 4*(y - 1/2 - p) > -1/3
          have h1 := Q.lt_of_equiv_right (Q.add_equiv_congr (Q.equiv_refl _) hp_eq) hy_hi1
          have hsub : Q.le (Q.sub y (Q.mul halfQ (Q.sub (tNextOf st) (Q.mul gParam st.x)))) threeQuartersQ := by
            have := Q.sub_le_sub (Q.le_of_lt h1) (Q.le_refl (Q.mul halfQ (Q.sub (tNextOf st) (Q.mul gParam st.x))))
            have heq : Q.equiv (Q.sub (Q.add threeQuartersQ (Q.mul halfQ (Q.sub (tNextOf st) (Q.mul gParam st.x))))
                                      (Q.mul halfQ (Q.sub (tNextOf st) (Q.mul gParam st.x)))) threeQuartersQ := by
              simp only [Q.equiv, Q.sub, Q.add, Q.neg, Int.natCast_mul]; grind
            exact Q.le_of_equiv_right heq this
          have hmul := Q.mul_le_mul_of_nonpos_left hsub (by decide : Q.le (Q.ofInt (-4)) (Q.ofInt 0))
          have hadd := Q.add_le_add (Q.le_refl (Q.mkPos 8 3 Q.pos_3)) hmul
          have heqL : Q.equiv (Q.add (Q.mkPos 8 3 Q.pos_3) (Q.mul (Q.ofInt (-4)) threeQuartersQ)) markLo := by decide
          have heqR : Q.equiv (Q.add (Q.mkPos 8 3 Q.pos_3) (Q.mul (Q.ofInt (-4)) (Q.sub y (Q.mul halfQ (Q.sub (tNextOf st) (Q.mul gParam st.x))))))
                              (highChild st y).x := by
            simp only [highChild, highChildWith, Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, halfQ, Q.ofInt, Q.mkPos, Int.natCast_mul, Int.ofNat_one]; grind
          exact Q.le_of_equiv_left heqL (Q.le_of_equiv_right heqR hadd)
        · -- y > 1/2 + p => x' < 2/3
          have h1 := Q.lt_of_equiv_left (Q.add_equiv_congr (Q.equiv_refl _) hp_eq) hyhigh
          have hsub : Q.le halfQ (Q.sub y (Q.mul halfQ (Q.sub (tNextOf st) (Q.mul gParam st.x)))) := by
            have := Q.sub_le_sub (Q.le_of_lt h1) (Q.le_refl (Q.mul halfQ (Q.sub (tNextOf st) (Q.mul gParam st.x))))
            have heq : Q.equiv (Q.sub (Q.add halfQ (Q.mul halfQ (Q.sub (tNextOf st) (Q.mul gParam st.x))))
                                      (Q.mul halfQ (Q.sub (tNextOf st) (Q.mul gParam st.x)))) halfQ := by
              simp only [Q.equiv, Q.sub, Q.add, Q.neg, Int.natCast_mul]; grind
            exact Q.le_of_equiv_left heq this
          have hmul := Q.mul_le_mul_of_nonpos_left hsub (by decide : Q.le (Q.ofInt (-4)) (Q.ofInt 0))
          have hadd := Q.add_le_add (Q.le_refl (Q.mkPos 8 3 Q.pos_3)) hmul
          have heqR : Q.equiv (Q.add (Q.mkPos 8 3 Q.pos_3) (Q.mul (Q.ofInt (-4)) halfQ)) markHi := by decide
          have heqL : Q.equiv (Q.add (Q.mkPos 8 3 Q.pos_3) (Q.mul (Q.ofInt (-4)) (Q.sub y (Q.mul halfQ (Q.sub (tNextOf st) (Q.mul gParam st.x))))))
                              (highChild st y).x := by
            simp only [highChild, highChildWith, Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, halfQ, Q.ofInt, Q.mkPos, Int.natCast_mul, Int.ofNat_one]; grind
          exact Q.le_of_equiv_left heqL (Q.le_of_equiv_right heqR hadd)
        · unfold highChild highChildWith
          have hbf : ((tNextOf st).num == 0) = false := beq_false_of_ne ht'_ne
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          exact Q.equiv_refl _
    | inr hvle =>
      -- Case v <= 1/2: t' = 0!
      have ht'_zero : Q.equiv (tNextOf st) (Q.ofInt 0) := by
        have hsub : Q.le (Q.sub (vOf st) halfQ) (Q.ofInt 0) := by
          have := Q.sub_le_sub hvle (Q.le_refl halfQ)
          have hz : Q.equiv (Q.sub halfQ halfQ) (Q.ofInt 0) := by decide
          exact Q.le_of_equiv_right hz this
        exact Q.maxQ_eq_left (Q.le_trans (Q.minQ_le_right _ _) hsub)
      have ht'_num : (tNextOf st).num = 0 := (Q.equiv_zero_iff _).mp ht'_zero
      -- Bounds on x when v <= 1/2: -1/2 <= x <= 1/2, so |g*x + h| <= 1/12 (and |x| <= 1/2 so |h'| <= kappa)!
      have hx_le_920 : Q.le st.x (Q.mkPos 9 20 Q.pos_20) := by
        rcases validState_t_zero_or_pos hst with ⟨hz, _⟩ | ⟨hne, _, _⟩
        · have hBx := Q.le_of_equiv_left (vOf_eq_zero st hz) hvle
          have heqB : Q.equiv (Q.mul bParam (Q.mkPos 10349 24576 Q.pos_24576)) halfQ := by decide
          have hleB := Q.le_of_equiv_right (Q.equiv_symm heqB) hBx
          have hx_ub : Q.le st.x (Q.mkPos 10349 24576 Q.pos_24576) := by
            simp only [Q.le, Q.mul, bParam, Q.mkPos, Int.natCast_mul] at hleB ⊢; omega
          exact Q.le_trans hx_ub (by decide)
        · have hvp := Q.le_of_equiv_left (vOf_eq_pos st hne) hvle
          have ⟨hdlo, hdhi⟩ := deltaOf_bounds hst.1 hst.2.1
          have h2sd : Q.le (Q.mul (Q.ofInt 2) (Q.mul st.sig.toQ (deltaOf st.t))) (Q.mul (Q.ofInt 2) d0Param) := by
            cases st.sig
            · simp only [BranchSign.toQ]
              have hm := Q.mul_le_mul_of_nonneg_left hdhi (by decide : Q.le (Q.ofInt 0) (Q.ofInt 2))
              have heq : Q.equiv (Q.mul (Q.ofInt 2) (Q.mul (Q.ofInt 1) (deltaOf st.t)))
                                 (Q.mul (Q.ofInt 2) (deltaOf st.t)) := by
                simp only [Q.equiv, Q.mul, Q.ofInt, Int.natCast_mul, Int.ofNat_one]; grind
              exact Q.le_of_equiv_left (Q.equiv_symm heq) hm
            · simp only [BranchSign.toQ]
              have h0 : Q.le (Q.mul (Q.ofInt 2) (Q.mul (Q.ofInt (-2)) (deltaOf st.t))) (Q.ofInt 0) := by
                have hm := Q.mul_le_mul_of_nonpos_left hdlo (by decide : Q.le (Q.ofInt (-4)) (Q.ofInt 0))
                have heq1 : Q.equiv (Q.mul (Q.ofInt (-4)) (deltaOf st.t))
                                    (Q.mul (Q.ofInt 2) (Q.mul (Q.ofInt (-2)) (deltaOf st.t))) := by
                  simp only [Q.equiv, Q.mul, Q.ofInt, Int.natCast_mul, Int.ofNat_one]; grind
                have heq0 : Q.equiv (Q.mul (Q.ofInt (-4)) (Q.ofInt 0)) (Q.ofInt 0) := by decide
                exact Q.le_of_equiv_left heq1 (Q.le_of_equiv_right heq0 hm)
              exact Q.le_trans h0 (by decide)
          have hbx : Q.le (Q.mul (bOf st.t) st.x) (Q.add halfQ (Q.mul (Q.ofInt 2) d0Param)) := by
            have hadd := Q.add_le_add hvp h2sd
            have heqL : Q.equiv (Q.add (Q.sub (Q.mul (bOf st.t) st.x) (Q.mul (Q.ofInt 2) (Q.mul st.sig.toQ (deltaOf st.t))))
                                       (Q.mul (Q.ofInt 2) (Q.mul st.sig.toQ (deltaOf st.t))))
                                (Q.mul (bOf st.t) st.x) := by
              simp only [Q.equiv, Q.sub, Q.add, Q.neg, Int.natCast_mul]; grind
            exact Q.le_of_equiv_left heqL hadd
          have hbx2 : Q.le (Q.mul (bOf st.t) st.x) (Q.mul (Q.mkPos 9 20 Q.pos_20) (bOf tMax)) :=
            Q.le_trans hbx (Q.le_of_lt params_geometry_checks.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          have ⟨hbT, _, hbpos⟩ := bOf_bounds hst.1 hst.2.1
          have hmulT := Q.mul_le_mul_of_nonneg_left hbT (by decide : Q.le (Q.ofInt 0) (Q.mkPos 9 20 Q.pos_20))
          have hbx3 : Q.le (Q.mul (bOf st.t) st.x) (Q.mul (bOf st.t) (Q.mkPos 9 20 Q.pos_20)) := by
            have heqR : Q.equiv (Q.mul (Q.mkPos 9 20 Q.pos_20) (bOf st.t)) (Q.mul (bOf st.t) (Q.mkPos 9 20 Q.pos_20)) := by
              simp only [Q.equiv, Q.mul, Int.natCast_mul]; grind
            exact Q.le_trans hbx2 (Q.le_of_equiv_right heqR hmulT)
          unfold Q.le Q.mul at hbx3
          unfold Q.le
          unfold Q.lt Q.ofInt at hbpos; simp at hbpos
          have hbd := Q.den_pos_int (bOf st.t)
          simp only [Int.natCast_mul] at hbx3
          have h4 : st.x.num * ((Q.mkPos 9 20 Q.pos_20).den : Int) * ((bOf st.t).num * ((bOf st.t).den : Int)) ≤
                    (Q.mkPos 9 20 Q.pos_20).num * (st.x.den : Int) * ((bOf st.t).num * ((bOf st.t).den : Int)) := by grind
          exact Int.le_of_mul_le_mul_right h4 (Int.mul_pos hbpos hbd)
      have hx_le_half : Q.le st.x halfQ := Q.le_trans hx_le_920 (by decide)
      have ⟨hx_ge_lo, _, _, _⟩ := validState_x_bounds hst
      -- Key bound: g*x + 2*p >= -1/12 (since p >= h/2 and g*x + h >= -1/12)!
      have h_gxh : Q.le (Q.mkPos (-1) 12 Q.pos_12) (Q.add (Q.mul gParam st.x) (Q.mul (Q.ofInt 2) (pOf st))) := by
        have hp_ge_h : Q.le st.h (Q.mul (Q.ofInt 2) (pOf st)) := by
          have hm := Q.mul_le_mul_of_nonneg_left (Q.le_maxQ_left (Q.mul halfQ st.h) (Q.minQ (Q.sub (uOf st) quarterQ) (Q.mul halfQ (Q.sub tMax (Q.mul gParam st.x))))) (by decide : Q.le (Q.ofInt 0) (Q.ofInt 2))
          have heq : Q.equiv (Q.mul (Q.ofInt 2) (Q.mul halfQ st.h)) st.h := by
            unfold Q.equiv Q.mul halfQ Q.ofInt Q.mkPos; simp only [Int.natCast_mul, Int.ofNat_one]; grind
          exact Q.le_of_equiv_left heq hm
        have h1 := Q.add_le_add (Q.le_refl (Q.mul gParam st.x)) hp_ge_h
        have h2 : Q.le (Q.mkPos (-1) 12 Q.pos_12) (Q.add (Q.mul gParam st.x) st.h) := by
          rcases validState_t_zero_or_pos hst with ⟨hz, _, _, hhlo, _⟩ | ⟨_, _, _, _, hh0⟩
          · have hBx := Q.le_of_equiv_left (vOf_eq_zero st hz) hvle
            have hx_ub : Q.le st.x (Q.mkPos 10349 24576 Q.pos_24576) := by
              -- B * (10349 / 24576) = 1/2!
              have heqB : Q.equiv (Q.mul bParam (Q.mkPos 10349 24576 Q.pos_24576)) halfQ := by decide
              have hleB := Q.le_of_equiv_right (Q.equiv_symm heqB) hBx
              simp only [Q.le, Q.mul, bParam, Q.mkPos, Int.natCast_mul] at hleB ⊢; omega
            have hgx := Q.mul_le_mul_of_nonpos_left hx_ub (Q.le_of_lt params_geometry_checks.2.2.2.2.2.2.1)
            have hsum := Q.add_le_add hgx hhlo
            have hnum : Q.le (Q.mkPos (-1) 12 Q.pos_12) (Q.add (Q.mul gParam (Q.mkPos 10349 24576 Q.pos_24576)) (Q.neg kapParam)) := by decide
            exact Q.le_trans hnum hsum
          · have hgx := Q.mul_le_mul_of_nonpos_left hx_le_920 (Q.le_of_lt params_geometry_checks.2.2.2.2.2.2.1)
            have hsum := Q.add_le_add hgx (Q.le_of_equiv (Q.equiv_symm hh0))
            have hnum : Q.le (Q.mkPos (-1) 12 Q.pos_12) (Q.add (Q.mul gParam (Q.mkPos 9 20 Q.pos_20)) (Q.ofInt 0)) := by decide
            exact Q.le_trans hnum hsum
        exact Q.le_trans h2 h1
      -- Also check g*x + 2*u <= 1/2 (that's literally v <= 1/2!), so on low branch x' = g*x + 2*y - 1/3 < g*x + 1 + 2*u - 1/3 = v + 2/3 <= 7/6?
      -- Wait: y < 1/2 + u => 2*y < 1 + 2*u => g*x + 2*y - 1/3 < v + 2/3! Wait: v <= 1/2 only gives v + 2/3 <= 7/6, we need <= 5/6!
      -- Ah! On low branch, y < 1/2 + p! Wait: p = max(h/2, u - 1/4) when v <= 1/2!
      -- So g*x + 2*y - 1/3 < g*x + 1 + 2*p - 1/3 = g*x + 2*p + 2/3!
      -- Check: 2*p = max(h, 2*u - 1/2), so g*x + 2*p = max(g*x + h, v - 1/2)!
      --   * v - 1/2 <= 0!
      --   * g*x + h <= (-g)*(1/2) + kappa < 1/12 + 1/12 = 1/6!
      -- SO g*x + 2*p <= 1/6, HENCE x' < 1/6 + 2/3 = 5/6 = domHi!!
      have h_gx2p_ub : Q.le (Q.add (Q.mul gParam st.x) (Q.mul (Q.ofInt 2) (pOf st))) sixthQ := by
        have hp_le : Q.le (pOf st) (Q.maxQ (Q.mul halfQ st.h) (Q.sub (uOf st) quarterQ)) :=
          Q.maxQ_le (Q.le_maxQ_left _ _) (Q.le_trans (Q.minQ_le_left _ _) (Q.le_maxQ_right _ _))
        have hmul := Q.mul_le_mul_of_nonneg_left hp_le (by decide : Q.le (Q.ofInt 0) (Q.ofInt 2))
        have h2p : Q.le (Q.mul (Q.ofInt 2) (pOf st)) (Q.maxQ st.h (Q.sub (Q.mul (Q.ofInt 2) (uOf st)) halfQ)) := by
          apply Q.le_trans hmul
          unfold Q.maxQ
          split
          · have heq : Q.equiv (Q.mul (Q.ofInt 2) (Q.sub (uOf st) quarterQ)) (Q.sub (Q.mul (Q.ofInt 2) (uOf st)) halfQ) := by
              simp only [Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, quarterQ, halfQ, Q.ofInt, Q.mkPos, Int.natCast_mul, Int.ofNat_one]; grind
            exact Q.le_of_equiv_left (Q.equiv_symm heq) (Q.le_maxQ_right _ _)
          · have heq : Q.equiv (Q.mul (Q.ofInt 2) (Q.mul halfQ st.h)) st.h := by
              simp only [Q.equiv, Q.mul, halfQ, Q.ofInt, Q.mkPos, Int.natCast_mul, Int.ofNat_one]; grind
            exact Q.le_of_equiv_left (Q.equiv_symm heq) (Q.le_maxQ_left _ _)
        have h1 := Q.add_le_add (Q.le_refl (Q.mul gParam st.x)) h2p
        apply Q.le_trans h1
        unfold Q.maxQ
        split
        · -- g*x + (2*u - 1/2) = v - 1/2 <= 0 <= 1/6
          have heq : Q.equiv (Q.add (Q.mul gParam st.x) (Q.sub (Q.mul (Q.ofInt 2) (uOf st)) halfQ))
                             (Q.sub (vOf st) halfQ) := by
            simp only [vOf, Q.equiv, Q.sub, Q.add, Q.neg, Int.natCast_mul]; grind
          have hle0 : Q.le (Q.sub (vOf st) halfQ) (Q.ofInt 0) := by
            have := Q.sub_le_sub hvle (Q.le_refl halfQ)
            have hz : Q.equiv (Q.sub halfQ halfQ) (Q.ofInt 0) := by decide
            exact Q.le_of_equiv_right hz this
          exact Q.le_of_equiv_left (Q.equiv_symm heq) (Q.le_trans hle0 (by decide))
        · -- g*x + h <= g*(-1/2) + kappa < 1/6
          have hgx := Q.mul_le_mul_of_nonpos_left hx_ge_lo (Q.le_of_lt params_geometry_checks.2.2.2.2.2.2.1)
          have ⟨_, _, _, hhhi⟩ := validState_x_bounds hst
          exact Q.le_trans (Q.add_le_add hgx hhhi) (by decide)
      -- Also |h'| <= kappa:
      have h_kappx : Q.le (Q.neg kapParam) (Q.mul (Q.neg kapParam) st.x) ∧
                     Q.le (Q.mul (Q.neg kapParam) st.x) kapParam ∧
                     Q.le (Q.neg kapParam) (Q.mul (Q.ofInt 2) (Q.mul kapParam st.x)) ∧
                     Q.le (Q.mul (Q.ofInt 2) (Q.mul kapParam st.x)) kapParam := by
        have hkpos : Q.le (Q.ofInt 0) kapParam := Q.le_of_lt params_geometry_checks.2.2.2.2.2.2.2.2.1
        have h2kpos : Q.le (Q.ofInt 0) (Q.mul (Q.ofInt 2) kapParam) := Q.mul_nonneg (by decide) hkpos
        have hlo2 := Q.mul_le_mul_of_nonneg_left hx_ge_lo h2kpos
        have hhi2 := Q.mul_le_mul_of_nonneg_left hx_le_half h2kpos
        have eLo : Q.equiv (Q.mul (Q.mul (Q.ofInt 2) kapParam) domLo) (Q.neg kapParam) := by decide
        have eHi : Q.equiv (Q.mul (Q.mul (Q.ofInt 2) kapParam) halfQ) kapParam := by decide
        have eMid : Q.equiv (Q.mul (Q.mul (Q.ofInt 2) kapParam) st.x) (Q.mul (Q.ofInt 2) (Q.mul kapParam st.x)) := by
          unfold Q.equiv Q.mul; simp only [Int.natCast_mul]; grind
        have h2lo : Q.le (Q.neg kapParam) (Q.mul (Q.ofInt 2) (Q.mul kapParam st.x)) :=
          Q.le_of_equiv_left eLo (Q.le_of_equiv_right eMid hlo2)
        have h2hi : Q.le (Q.mul (Q.ofInt 2) (Q.mul kapParam st.x)) kapParam :=
          Q.le_of_equiv_left eMid (Q.le_of_equiv_right eHi hhi2)
        have h1lo : Q.le (Q.neg kapParam) (Q.mul (Q.neg kapParam) st.x) := by
          have hm := Q.mul_le_mul_of_nonpos_left hx_le_half (by decide : Q.le (Q.neg kapParam) (Q.ofInt 0))
          exact Q.le_trans (by decide) hm
        have h1hi : Q.le (Q.mul (Q.neg kapParam) st.x) kapParam := by
          have hm := Q.mul_le_mul_of_nonpos_left hx_ge_lo (by decide : Q.le (Q.neg kapParam) (Q.ofInt 0))
          exact Q.le_trans hm (by decide)
        exact ⟨h1lo, h1hi, h2lo, h2hi⟩
      constructor
      · intro hylow
        refine ⟨ht'_bounds.1, ht'_bounds.2, Or.inl ⟨ht'_zero, ?_, ?_, ?_, ?_⟩⟩
        · -- lowChild x' = g*x + 2*y - 1/3 - 0 > g*x + 2*p - 1/3 >= -1/12 - 1/3 = -5/12 > -1/2
          have h2y := Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hy_lo) (by decide : Q.le (Q.ofInt 0) (Q.ofInt 2))
          have h1 := Q.add_le_add (Q.le_refl (Q.mul gParam st.x)) h2y
          have h2 := Q.sub_le_sub (Q.sub_le_sub (Q.le_trans h_gxh h1) (Q.le_refl thirdQ)) (Q.le_of_equiv ht'_zero)
          have heqL : Q.equiv (Q.sub (Q.sub (Q.mkPos (-1) 12 Q.pos_12) thirdQ) (Q.ofInt 0)) (Q.mkPos (-5) 12 Q.pos_12) := by decide
          exact Q.le_trans (by decide) (Q.le_of_equiv_left heqL h2)
        · -- lowChild x' = g*x + 2*y - 1/3 - 0 < g*x + 1 + 2*p - 1/3 = (g*x + 2*p) + 2/3 <= 1/6 + 2/3 = 5/6
          have h2y := Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hylow) (by decide : Q.le (Q.ofInt 0) (Q.ofInt 2))
          have h1 := Q.sub_le_sub (Q.sub_le_sub (Q.add_le_add (Q.le_refl (Q.mul gParam st.x)) h2y) (Q.le_refl thirdQ)) (Q.le_of_equiv (Q.equiv_symm ht'_zero))
          have heqR : Q.equiv (Q.sub (Q.sub (Q.add (Q.mul gParam st.x) (Q.mul (Q.ofInt 2) (Q.add halfQ (pOf st)))) thirdQ) (Q.ofInt 0))
                              (Q.add (Q.add (Q.mul gParam st.x) (Q.mul (Q.ofInt 2) (pOf st))) twoThirdsQ) := by
            simp only [Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, halfQ, thirdQ, twoThirdsQ, Q.ofInt, Q.mkPos, Int.natCast_mul, Int.ofNat_one]; grind
          have h2 := Q.le_of_equiv_right heqR h1
          have h3 := Q.add_le_add h_gx2p_ub (Q.le_refl twoThirdsQ)
          have heq56 : Q.equiv (Q.add sixthQ twoThirdsQ) domHi := by decide
          exact Q.le_trans h2 (Q.le_of_equiv_right heq56 h3)
        · unfold lowChild lowChildWith; simp only [ht'_num, beq_self_eq_true, ↓reduceIte]; exact h_kappx.1
        · unfold lowChild lowChildWith; simp only [ht'_num, beq_self_eq_true, ↓reduceIte]; exact h_kappx.2.1
      · intro hyhigh
        refine ⟨ht'_bounds.1, ht'_bounds.2, Or.inl ⟨ht'_zero, ?_, ?_, ?_, ?_⟩⟩
        · -- highChild x' = -2*g*x + 8/3 - 4*y + 0 > -2*g*x + 8/3 - 4*(1/2 + u) = 2/3 - 2*v >= -1/3 > -1/2!
          have h4y := Q.mul_le_mul_of_nonpos_left (Q.le_of_lt hy_hi2) (by decide : Q.le (Q.ofInt (-4)) (Q.ofInt 0))
          have h1 := Q.add_le_add (Q.add_le_add (Q.le_refl (Q.add (Q.mul (Q.ofInt (-2)) (Q.mul gParam st.x)) (Q.mkPos 8 3 Q.pos_3))) h4y)
                                  (Q.mul_le_mul_of_nonneg_left (Q.le_of_equiv (Q.equiv_symm ht'_zero)) (by decide : Q.le (Q.ofInt 0) (Q.ofInt 2)))
          have heqR : Q.equiv (Q.add (Q.add (Q.add (Q.mul (Q.ofInt (-2)) (Q.mul gParam st.x)) (Q.mkPos 8 3 Q.pos_3))
                                            (Q.mul (Q.ofInt (-4)) y))
                                     (Q.mul (Q.ofInt 2) (tNextOf st))) (highChild st y).x := by
            simp only [highChild, highChildWith, Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, Q.ofInt, Int.natCast_mul, Int.ofNat_one]; grind
          have heqL : Q.equiv (Q.add (Q.add (Q.add (Q.mul (Q.ofInt (-2)) (Q.mul gParam st.x)) (Q.mkPos 8 3 Q.pos_3))
                                            (Q.mul (Q.ofInt (-4)) (Q.add halfQ (uOf st))))
                                     (Q.mul (Q.ofInt 2) (Q.ofInt 0)))
                              (Q.sub twoThirdsQ (Q.mul (Q.ofInt 2) (vOf st))) := by
            simp only [vOf, Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, halfQ, twoThirdsQ, Q.ofInt, Q.mkPos, Int.natCast_mul, Int.ofNat_one]; grind
          have h2 := Q.le_of_equiv_left heqL (Q.le_of_equiv_right heqR h1)
          have h2v := Q.mul_le_mul_of_nonpos_left hvle (by decide : Q.le (Q.ofInt (-2)) (Q.ofInt 0))
          have h3 := Q.add_le_add (Q.le_refl twoThirdsQ) h2v
          have heqM : Q.equiv (Q.add twoThirdsQ (Q.mul (Q.ofInt (-2)) (vOf st)))
                              (Q.sub twoThirdsQ (Q.mul (Q.ofInt 2) (vOf st))) := by
            simp only [Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, Q.ofInt, Int.natCast_mul]; grind
          have heq3 : Q.equiv (Q.add twoThirdsQ (Q.mul (Q.ofInt (-2)) halfQ)) markLo := by decide
          exact Q.le_trans (by decide) (Q.le_trans (Q.le_of_equiv_left heq3 (Q.le_of_equiv_right heqM h3)) h2)
        · -- highChild x' = -2*g*x + 8/3 - 4*y + 0 < -2*g*x + 8/3 - 4*(1/2 + p) = 2/3 - 2*(g*x + 2*p) <= 2/3 - 2*(-1/12) = 5/6!
          have h4y := Q.mul_le_mul_of_nonpos_left (Q.le_of_lt hyhigh) (by decide : Q.le (Q.ofInt (-4)) (Q.ofInt 0))
          have h1 := Q.add_le_add (Q.add_le_add (Q.le_refl (Q.add (Q.mul (Q.ofInt (-2)) (Q.mul gParam st.x)) (Q.mkPos 8 3 Q.pos_3))) h4y)
                                  (Q.mul_le_mul_of_nonneg_left (Q.le_of_equiv ht'_zero) (by decide : Q.le (Q.ofInt 0) (Q.ofInt 2)))
          have heqL : Q.equiv (Q.add (Q.add (Q.add (Q.mul (Q.ofInt (-2)) (Q.mul gParam st.x)) (Q.mkPos 8 3 Q.pos_3))
                                            (Q.mul (Q.ofInt (-4)) y))
                                     (Q.mul (Q.ofInt 2) (tNextOf st))) (highChild st y).x := by
            simp only [highChild, highChildWith, Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, Q.ofInt, Int.natCast_mul, Int.ofNat_one]; grind
          have heqR : Q.equiv (Q.add (Q.add (Q.add (Q.mul (Q.ofInt (-2)) (Q.mul gParam st.x)) (Q.mkPos 8 3 Q.pos_3))
                                            (Q.mul (Q.ofInt (-4)) (Q.add halfQ (pOf st))))
                                     (Q.mul (Q.ofInt 2) (Q.ofInt 0)))
                              (Q.add twoThirdsQ (Q.mul (Q.ofInt (-2)) (Q.add (Q.mul gParam st.x) (Q.mul (Q.ofInt 2) (pOf st))))) := by
            simp only [Q.equiv, Q.add, Q.mul, halfQ, twoThirdsQ, Q.ofInt, Q.mkPos, Int.natCast_mul, Int.ofNat_one]; grind
          have h2 := Q.le_of_equiv_left heqL (Q.le_of_equiv_right heqR h1)
          have h3 := Q.add_le_add (Q.le_refl twoThirdsQ) (Q.mul_le_mul_of_nonpos_left h_gxh (by decide : Q.le (Q.ofInt (-2)) (Q.ofInt 0)))
          have heq56 : Q.equiv (Q.add twoThirdsQ (Q.mul (Q.ofInt (-2)) (Q.mkPos (-1) 12 Q.pos_12))) domHi := by decide
          exact Q.le_trans h2 (Q.le_of_equiv_right heq56 h3)
        · unfold highChild highChildWith; simp only [ht'_num, beq_self_eq_true, ↓reduceIte]; exact h_kappx.2.2.1
        · unfold highChild highChildWith; simp only [ht'_num, beq_self_eq_true, ↓reduceIte]; exact h_kappx.2.2.2
  exact ⟨hw_lo, hw_hi, htNext_pos_x, hvalid_both.1, hvalid_both.2⟩

-- ============================================================================
-- SECTION 3: LEMMA 1 (SIGMA-ASYMMETRIC CARRY EXCLUSION) & LEMMA 2
-- ============================================================================

private theorem zNext_low (st : TowerState) (w : Q) :
    let y := Q.sub w (qShOf st)
    Q.equiv (zOf (lowChild st y))
            (Q.sub (Q.add (Q.mul gParam (zOf st)) (Q.mul (Q.ofInt 2) w)) thirdQ) := by
  dsimp only
  cases hsig : st.sig <;>
  by_cases hz : st.t.num = 0
  · simp only [zOf, lowChild, lowChildWith, qShOf, hsig, hz, beq_self_eq_true, ↓reduceIte, BranchSign.toQ,
      Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, Q.ofInt, thirdQ, Q.mkPos, Int.natCast_mul, Int.ofNat_one]
    grind
  · have hbf : (st.t.num == 0) = false := beq_false_of_ne hz
    simp only [zOf, lowChild, lowChildWith, qShOf, hsig, hbf, Bool.false_eq_true, ↓reduceIte, BranchSign.toQ,
      Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, Q.ofInt, halfQ, thirdQ, Q.mkPos, Int.natCast_mul, Int.ofNat_one]
    grind
  · simp only [zOf, lowChild, lowChildWith, qShOf, hsig, hz, beq_self_eq_true, ↓reduceIte, BranchSign.toQ,
      Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, Q.ofInt, thirdQ, Q.mkPos, Int.natCast_mul, Int.ofNat_one]
    grind
  · have hbf : (st.t.num == 0) = false := beq_false_of_ne hz
    simp only [zOf, lowChild, lowChildWith, qShOf, hsig, hbf, Bool.false_eq_true, ↓reduceIte, BranchSign.toQ,
      Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, Q.ofInt, halfQ, thirdQ, Q.mkPos, Int.natCast_mul, Int.ofNat_one]
    grind

private theorem zNext_high (st : TowerState) (w : Q) :
    let y := Q.sub w (qShOf st)
    Q.equiv (zOf (highChild st y))
            (Q.sub (Q.add (Q.mul (Q.ofInt (-2)) (Q.mul gParam (zOf st))) (Q.mkPos 8 3 Q.pos_3))
                   (Q.mul (Q.ofInt 4) w)) := by
  dsimp only
  cases hsig : st.sig <;>
  by_cases hz : st.t.num = 0
  · simp only [zOf, highChild, highChildWith, qShOf, hsig, hz, beq_self_eq_true, ↓reduceIte, BranchSign.toQ,
      Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, Q.ofInt, Q.mkPos, Int.natCast_mul, Int.ofNat_one]
    grind
  · have hbf : (st.t.num == 0) = false := beq_false_of_ne hz
    simp only [zOf, highChild, highChildWith, qShOf, hsig, hbf, Bool.false_eq_true, ↓reduceIte, BranchSign.toQ,
      Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, Q.ofInt, halfQ, Q.mkPos, Int.natCast_mul, Int.ofNat_one]
    grind
  · simp only [zOf, highChild, highChildWith, qShOf, hsig, hz, beq_self_eq_true, ↓reduceIte, BranchSign.toQ,
      Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, Q.ofInt, Q.mkPos, Int.natCast_mul, Int.ofNat_one]
    grind
  · have hbf : (st.t.num == 0) = false := beq_false_of_ne hz
    simp only [zOf, highChild, highChildWith, qShOf, hsig, hbf, Bool.false_eq_true, ↓reduceIte, BranchSign.toQ,
      Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, Q.ofInt, halfQ, Q.mkPos, Int.natCast_mul, Int.ofNat_one]
    grind

-- Key Case-2 algebraic identity: a*z - (q_sh + u) = (B*t/2 + delta(t))*(1 + 3*x) >= 0!
private theorem case2_single_bound {st : TowerState} (hst : ValidState st)
    (hsig : Q.equiv st.t (Q.ofInt 0) ∨ st.sig = .low) :
    Q.le (Q.ofInt 0) (qShOf st) ∧
    Q.le (Q.add (qShOf st) (uOf st)) (Q.mul aParam (zOf st)) ∧
    Q.le st.x (zOf st) := by
  rcases validState_t_zero_or_pos hst with ⟨hz, _⟩ | ⟨hne, htp, hxlo, _, _⟩
  · have ht0 : Q.equiv st.t (Q.ofInt 0) := (Q.equiv_zero_iff st.t).mpr hz
    unfold qShOf uOf zOf
    simp only [hz, beq_self_eq_true, ↓reduceIte]
    refine ⟨Q.le_refl _, ?_, ?_⟩
    · simp only [Q.le, Q.add, Q.mul, Q.ofInt, Int.natCast_mul, Int.ofNat_one, hz]; grind
    · simp only [Q.le, Q.add, Q.mul, Int.natCast_mul, hz]; grind
  · have hlow : st.sig = .low := by
      rcases hsig with h0 | hl
      · exact absurd ((Q.equiv_zero_iff st.t).mp h0) hne
      · exact hl
    have hbf : (st.t.num == 0) = false := beq_false_of_ne hne
    have hq_nn : Q.le (Q.ofInt 0) (qShOf st) := by
      unfold qShOf; simp only [hbf, Bool.false_eq_true, ↓reduceIte, hlow, BranchSign.toQ]
      have h1 : Q.le (Q.ofInt 0) (Q.mul (Q.neg halfQ) gParam) := by decide
      have h2 := Q.mul_nonneg h1 (Q.le_of_lt htp)
      have heq : Q.equiv (Q.mul (Q.mul (Q.neg halfQ) gParam) st.t)
                         (Q.mul (Q.neg halfQ) (Q.mul gParam (Q.mul (Q.ofInt 1) st.t))) := by
        unfold Q.equiv Q.mul Q.neg Q.ofInt; simp only [Int.natCast_mul, Int.ofNat_one]; grind
      exact Q.le_of_equiv_right heq h2
    have hfact : Q.equiv (Q.sub (Q.mul aParam (zOf st)) (Q.add (qShOf st) (uOf st)))
                         (Q.mul (Q.add (Q.mul (Q.mul halfQ bParam) st.t) (deltaOf st.t))
                                (Q.add (Q.ofInt 1) (Q.mul (Q.ofInt 3) st.x))) := by
      unfold zOf qShOf uOf bOf
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, hlow, BranchSign.toQ]
      unfold Q.equiv Q.sub Q.add Q.neg Q.mul Q.ofInt aParam bParam gParam halfQ Q.mkPos
      simp only [Int.natCast_mul, Int.ofNat_one]
      grind
    have hf1 : Q.le (Q.ofInt 0) (Q.add (Q.mul (Q.mul halfQ bParam) st.t) (deltaOf st.t)) := by
      have h1 : Q.le (Q.ofInt 0) (Q.mul (Q.mul halfQ bParam) st.t) :=
        Q.mul_nonneg (by decide) (Q.le_of_lt htp)
      have h2 : Q.le (Q.ofInt 0) (deltaOf st.t) := (deltaOf_bounds hst.1 hst.2.1).1
      have heq0 : Q.equiv (Q.add (Q.ofInt 0) (Q.ofInt 0)) (Q.ofInt 0) := by decide
      exact Q.le_of_equiv_left heq0 (Q.add_le_add h1 h2)
    have hf2 : Q.le (Q.ofInt 0) (Q.add (Q.ofInt 1) (Q.mul (Q.ofInt 3) st.x)) := by
      have h1 := Q.add_le_add (Q.le_refl (Q.ofInt 1)) (Q.mul_le_mul_of_nonneg_left hxlo (by decide : Q.le (Q.ofInt 0) (Q.ofInt 3)))
      have heq0 : Q.equiv (Q.add (Q.ofInt 1) (Q.mul (Q.ofInt 3) markLo)) (Q.ofInt 0) := by decide
      exact Q.le_of_equiv_left heq0 h1
    have hdiff_nn : Q.le (Q.ofInt 0) (Q.sub (Q.mul aParam (zOf st)) (Q.add (qShOf st) (uOf st))) :=
      Q.le_of_equiv_right (Q.equiv_symm hfact) (Q.mul_nonneg hf1 hf2)
    have hxz : Q.le st.x (zOf st) := by
      unfold zOf; rw [hlow]; simp only [BranchSign.toQ]
      have h1 : Q.le (Q.ofInt 0) (Q.mul (Q.ofInt 1) st.t) := Q.mul_nonneg (by decide) (Q.le_of_lt htp)
      have h2 := Q.add_le_add (Q.le_refl st.x) h1
      have heq : Q.equiv (Q.add st.x (Q.ofInt 0)) st.x := by unfold Q.equiv Q.add Q.ofInt; simp
      exact Q.le_of_equiv_left heq h2
    exact ⟨hq_nn, Q.le_of_sub_nonneg hdiff_nn, hxz⟩

-- Case-1 triple identity: sum q_sh = 0, sum (q_sh + u) = 0, sum x = 0!
private theorem case1_triple_sums {st1 st2 st3 : TowerState}
    (hz : Q.equiv (Q.add (zOf st1) (Q.add (zOf st2) (zOf st3))) (Q.ofInt 0))
    (ht12 : Q.equiv st1.t st2.t) (ht23 : Q.equiv st2.t st3.t)
    (hsig : (st1.sig = .low ∧ st2.sig = .low ∧ st3.sig = .high) ∨
            (st1.sig = .low ∧ st2.sig = .high ∧ st3.sig = .low) ∨
            (st1.sig = .high ∧ st2.sig = .low ∧ st3.sig = .low)) :
    Q.le (Q.ofInt 0) (Q.add (qShOf st1) (Q.add (qShOf st2) (qShOf st3))) ∧
    Q.le (Q.add (Q.add (qShOf st1) (uOf st1))
                (Q.add (Q.add (qShOf st2) (uOf st2)) (Q.add (qShOf st3) (uOf st3)))) (Q.ofInt 0) ∧
    Q.le (Q.add st1.x (Q.add st2.x st3.x)) (Q.ofInt 0) := by
  have ht13 : Q.equiv st1.t st3.t := Q.equiv_trans ht12 ht23
  -- Notice: if any t_i.num = 0 then all three have t_i.num = 0!
  have hsig_sum : Q.equiv (Q.add st1.sig.toQ (Q.add st2.sig.toQ st3.sig.toQ)) (Q.ofInt 0) := by
    rcases hsig with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    rw [h1, h2, h3] <;> decide
  have hx_sum : Q.equiv (Q.add st1.x (Q.add st2.x st3.x)) (Q.ofInt 0) := by
    -- sum z_i = sum x_i + t1 * sum sig_i = sum x_i!
    have ht_all : Q.equiv (Q.add (Q.mul st1.sig.toQ st1.t) (Q.add (Q.mul st2.sig.toQ st2.t) (Q.mul st3.sig.toQ st3.t))) (Q.ofInt 0) := by
      have h2 := Q.mul_equiv_congr (Q.equiv_refl st2.sig.toQ) (Q.equiv_symm ht12)
      have h3 := Q.mul_equiv_congr (Q.equiv_refl st3.sig.toQ) (Q.equiv_symm ht13)
      have hcomb := Q.add_equiv_congr (Q.equiv_refl (Q.mul st1.sig.toQ st1.t)) (Q.add_equiv_congr h2 h3)
      have hfact : Q.equiv (Q.add (Q.mul st1.sig.toQ st1.t) (Q.add (Q.mul st2.sig.toQ st1.t) (Q.mul st3.sig.toQ st1.t)))
                           (Q.mul (Q.add st1.sig.toQ (Q.add st2.sig.toQ st3.sig.toQ)) st1.t) := by
        unfold Q.equiv Q.add Q.mul; simp only [Int.natCast_mul]; grind
      have h0 : Q.equiv (Q.mul (Q.add st1.sig.toQ (Q.add st2.sig.toQ st3.sig.toQ)) st1.t) (Q.ofInt 0) := by
        have hm := Q.mul_equiv_congr hsig_sum (Q.equiv_refl st1.t)
        have hz0 : Q.equiv (Q.mul (Q.ofInt 0) st1.t) (Q.ofInt 0) := by unfold Q.equiv Q.mul Q.ofInt; simp
        exact Q.equiv_trans hm hz0
      exact Q.equiv_trans hcomb (Q.equiv_trans hfact h0)
    have hsplit : Q.equiv (Q.add (zOf st1) (Q.add (zOf st2) (zOf st3)))
                          (Q.add (Q.add st1.x (Q.add st2.x st3.x))
                                 (Q.add (Q.mul st1.sig.toQ st1.t) (Q.add (Q.mul st2.sig.toQ st2.t) (Q.mul st3.sig.toQ st3.t)))) := by
      unfold zOf Q.equiv Q.add; simp only [Int.natCast_mul]; grind
    have hsum0 := Q.equiv_trans (Q.equiv_symm hsplit) hz
    have hsub := Q.sub_equiv_congr hsum0 ht_all
    have hL : Q.equiv (Q.sub (Q.add (Q.add st1.x (Q.add st2.x st3.x))
                                    (Q.add (Q.mul st1.sig.toQ st1.t) (Q.add (Q.mul st2.sig.toQ st2.t) (Q.mul st3.sig.toQ st3.t))))
                             (Q.add (Q.mul st1.sig.toQ st1.t) (Q.add (Q.mul st2.sig.toQ st2.t) (Q.mul st3.sig.toQ st3.t))))
                      (Q.add st1.x (Q.add st2.x st3.x)) := by
      simp only [Q.equiv, Q.sub, Q.add, Q.neg, Int.natCast_mul]; grind
    have hR : Q.equiv (Q.sub (Q.ofInt 0) (Q.ofInt 0)) (Q.ofInt 0) := by decide
    exact Q.equiv_trans (Q.equiv_symm hL) (Q.equiv_trans hsub hR)
  by_cases hz1 : st1.t.num = 0
  · have hz2 : st2.t.num = 0 := (Q.equiv_zero_iff st2.t).mp (Q.equiv_trans (Q.equiv_symm ht12) ((Q.equiv_zero_iff st1.t).mpr hz1))
    have hz3 : st3.t.num = 0 := (Q.equiv_zero_iff st3.t).mp (Q.equiv_trans (Q.equiv_symm ht13) ((Q.equiv_zero_iff st1.t).mpr hz1))
    unfold qShOf uOf
    simp only [hz1, hz2, hz3, beq_self_eq_true, ↓reduceIte]
    refine ⟨by decide, ?_, Q.le_of_equiv hx_sum⟩
    have hfact : Q.equiv (Q.add (Q.add (Q.ofInt 0) (Q.mul aParam st1.x))
                                (Q.add (Q.add (Q.ofInt 0) (Q.mul aParam st2.x))
                                       (Q.add (Q.ofInt 0) (Q.mul aParam st3.x))))
                         (Q.mul aParam (Q.add st1.x (Q.add st2.x st3.x))) := by
      unfold Q.equiv Q.add Q.mul Q.ofInt; simp only [Int.natCast_mul, Int.ofNat_one]; grind
    have h0 : Q.equiv (Q.mul aParam (Q.add st1.x (Q.add st2.x st3.x))) (Q.ofInt 0) := by
      have hm := Q.mul_equiv_congr (Q.equiv_refl aParam) hx_sum
      have hz0 : Q.equiv (Q.mul aParam (Q.ofInt 0)) (Q.ofInt 0) := by unfold Q.equiv Q.mul Q.ofInt; simp
      exact Q.equiv_trans hm hz0
    exact Q.le_of_equiv (Q.equiv_trans hfact h0)
  · have hz2 : st2.t.num ≠ 0 := fun h => hz1 ((Q.equiv_zero_iff st1.t).mp (Q.equiv_trans ht12 ((Q.equiv_zero_iff st2.t).mpr h)))
    have hz3 : st3.t.num ≠ 0 := fun h => hz1 ((Q.equiv_zero_iff st1.t).mp (Q.equiv_trans ht13 ((Q.equiv_zero_iff st3.t).mpr h)))
    have hb1 : (st1.t.num == 0) = false := beq_false_of_ne hz1
    have hb2 : (st2.t.num == 0) = false := beq_false_of_ne hz2
    have hb3 : (st3.t.num == 0) = false := beq_false_of_ne hz3
    have hq_zero : Q.equiv (Q.add (qShOf st1) (Q.add (qShOf st2) (qShOf st3))) (Q.ofInt 0) := by
      unfold qShOf; simp only [hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte]
      have h2 := Q.mul_equiv_congr (Q.equiv_refl (Q.neg halfQ)) (Q.mul_equiv_congr (Q.equiv_refl gParam) (Q.mul_equiv_congr (Q.equiv_refl st2.sig.toQ) (Q.equiv_symm ht12)))
      have h3 := Q.mul_equiv_congr (Q.equiv_refl (Q.neg halfQ)) (Q.mul_equiv_congr (Q.equiv_refl gParam) (Q.mul_equiv_congr (Q.equiv_refl st3.sig.toQ) (Q.equiv_symm ht13)))
      have hc := Q.add_equiv_congr (Q.equiv_refl (Q.mul (Q.neg halfQ) (Q.mul gParam (Q.mul st1.sig.toQ st1.t)))) (Q.add_equiv_congr h2 h3)
      have hf : Q.equiv (Q.add (Q.mul (Q.neg halfQ) (Q.mul gParam (Q.mul st1.sig.toQ st1.t)))
                               (Q.add (Q.mul (Q.neg halfQ) (Q.mul gParam (Q.mul st2.sig.toQ st1.t)))
                                      (Q.mul (Q.neg halfQ) (Q.mul gParam (Q.mul st3.sig.toQ st1.t)))))
                        (Q.mul (Q.mul (Q.neg halfQ) (Q.mul gParam st1.t)) (Q.add st1.sig.toQ (Q.add st2.sig.toQ st3.sig.toQ))) := by
        unfold Q.equiv Q.add Q.mul Q.neg; simp only [Int.natCast_mul]; grind
      have h0 : Q.equiv (Q.mul (Q.mul (Q.neg halfQ) (Q.mul gParam st1.t)) (Q.add st1.sig.toQ (Q.add st2.sig.toQ st3.sig.toQ))) (Q.ofInt 0) := by
        have hm := Q.mul_equiv_congr (Q.equiv_refl (Q.mul (Q.neg halfQ) (Q.mul gParam st1.t))) hsig_sum
        have hz0 : Q.equiv (Q.mul (Q.mul (Q.neg halfQ) (Q.mul gParam st1.t)) (Q.ofInt 0)) (Q.ofInt 0) := by unfold Q.equiv Q.mul Q.ofInt; simp
        exact Q.equiv_trans hm hz0
      exact Q.equiv_trans hc (Q.equiv_trans hf h0)
    have hd12 : Q.equiv (deltaOf st1.t) (deltaOf st2.t) :=
      Q.mul_equiv_congr (Q.equiv_refl _) (Q.sub_equiv_congr (Q.equiv_refl _) (Q.mul_equiv_congr ht12 (Q.equiv_refl _)))
    have hd13 : Q.equiv (deltaOf st1.t) (deltaOf st3.t) :=
      Q.mul_equiv_congr (Q.equiv_refl _) (Q.sub_equiv_congr (Q.equiv_refl _) (Q.mul_equiv_congr ht13 (Q.equiv_refl _)))
    have hb12 : Q.equiv (bOf st1.t) (bOf st2.t) :=
      Q.sub_equiv_congr (Q.mul_equiv_congr (Q.equiv_refl _) (Q.sub_equiv_congr (Q.equiv_refl _) (Q.mul_equiv_congr (Q.equiv_refl _) ht12)))
                        (Q.mul_equiv_congr (Q.equiv_refl _) hd12)
    have hb13 : Q.equiv (bOf st1.t) (bOf st3.t) :=
      Q.sub_equiv_congr (Q.mul_equiv_congr (Q.equiv_refl _) (Q.sub_equiv_congr (Q.equiv_refl _) (Q.mul_equiv_congr (Q.equiv_refl _) ht13)))
                        (Q.mul_equiv_congr (Q.equiv_refl _) hd13)
    have hu_zero : Q.equiv (Q.add (uOf st1) (Q.add (uOf st2) (uOf st3))) (Q.ofInt 0) := by
      unfold uOf; simp only [hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte]
      have hu2 : Q.equiv (Q.sub (Q.mul (Q.mul halfQ (Q.sub (bOf st2.t) gParam)) st2.x) (Q.mul st2.sig.toQ (deltaOf st2.t)))
                         (Q.sub (Q.mul (Q.mul halfQ (Q.sub (bOf st1.t) gParam)) st2.x) (Q.mul st2.sig.toQ (deltaOf st1.t))) :=
        Q.sub_equiv_congr (Q.mul_equiv_congr (Q.mul_equiv_congr (Q.equiv_refl _) (Q.sub_equiv_congr (Q.equiv_symm hb12) (Q.equiv_refl _))) (Q.equiv_refl _))
                          (Q.mul_equiv_congr (Q.equiv_refl _) (Q.equiv_symm hd12))
      have hu3 : Q.equiv (Q.sub (Q.mul (Q.mul halfQ (Q.sub (bOf st3.t) gParam)) st3.x) (Q.mul st3.sig.toQ (deltaOf st3.t)))
                         (Q.sub (Q.mul (Q.mul halfQ (Q.sub (bOf st1.t) gParam)) st3.x) (Q.mul st3.sig.toQ (deltaOf st1.t))) :=
        Q.sub_equiv_congr (Q.mul_equiv_congr (Q.mul_equiv_congr (Q.equiv_refl _) (Q.sub_equiv_congr (Q.equiv_symm hb13) (Q.equiv_refl _))) (Q.equiv_refl _))
                          (Q.mul_equiv_congr (Q.equiv_refl _) (Q.equiv_symm hd13))
      have hc := Q.add_equiv_congr (Q.equiv_refl (Q.sub (Q.mul (Q.mul halfQ (Q.sub (bOf st1.t) gParam)) st1.x) (Q.mul st1.sig.toQ (deltaOf st1.t)))) (Q.add_equiv_congr hu2 hu3)
      have hf : Q.equiv (Q.add (Q.sub (Q.mul (Q.mul halfQ (Q.sub (bOf st1.t) gParam)) st1.x) (Q.mul st1.sig.toQ (deltaOf st1.t)))
                               (Q.add (Q.sub (Q.mul (Q.mul halfQ (Q.sub (bOf st1.t) gParam)) st2.x) (Q.mul st2.sig.toQ (deltaOf st1.t)))
                                      (Q.sub (Q.mul (Q.mul halfQ (Q.sub (bOf st1.t) gParam)) st3.x) (Q.mul st3.sig.toQ (deltaOf st1.t)))))
                        (Q.sub (Q.mul (Q.mul halfQ (Q.sub (bOf st1.t) gParam)) (Q.add st1.x (Q.add st2.x st3.x)))
                               (Q.mul (Q.add st1.sig.toQ (Q.add st2.sig.toQ st3.sig.toQ)) (deltaOf st1.t))) := by
        generalize Q.mul halfQ (Q.sub (bOf st1.t) gParam) = c
        generalize deltaOf st1.t = d
        simp only [Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, Int.natCast_mul]; grind
      have h0a : Q.equiv (Q.mul (Q.mul halfQ (Q.sub (bOf st1.t) gParam)) (Q.add st1.x (Q.add st2.x st3.x))) (Q.ofInt 0) := by
        have hm := Q.mul_equiv_congr (Q.equiv_refl (Q.mul halfQ (Q.sub (bOf st1.t) gParam))) hx_sum
        have hz0 : Q.equiv (Q.mul (Q.mul halfQ (Q.sub (bOf st1.t) gParam)) (Q.ofInt 0)) (Q.ofInt 0) := by unfold Q.equiv Q.mul Q.ofInt; simp
        exact Q.equiv_trans hm hz0
      have h0b : Q.equiv (Q.mul (Q.add st1.sig.toQ (Q.add st2.sig.toQ st3.sig.toQ)) (deltaOf st1.t)) (Q.ofInt 0) := by
        have hm := Q.mul_equiv_congr hsig_sum (Q.equiv_refl (deltaOf st1.t))
        have hz0 : Q.equiv (Q.mul (Q.ofInt 0) (deltaOf st1.t)) (Q.ofInt 0) := by unfold Q.equiv Q.mul Q.ofInt; simp
        exact Q.equiv_trans hm hz0
      have h0 : Q.equiv (Q.sub (Q.mul (Q.mul halfQ (Q.sub (bOf st1.t) gParam)) (Q.add st1.x (Q.add st2.x st3.x)))
                               (Q.mul (Q.add st1.sig.toQ (Q.add st2.sig.toQ st3.sig.toQ)) (deltaOf st1.t))) (Q.ofInt 0) :=
        Q.equiv_trans (Q.sub_equiv_congr h0a h0b) (by decide)
      exact Q.equiv_trans hc (Q.equiv_trans hf h0)
    have hqu_zero : Q.equiv (Q.add (Q.add (qShOf st1) (uOf st1))
                                   (Q.add (Q.add (qShOf st2) (uOf st2)) (Q.add (qShOf st3) (uOf st3)))) (Q.ofInt 0) := by
      have hre : Q.equiv (Q.add (Q.add (qShOf st1) (uOf st1))
                                (Q.add (Q.add (qShOf st2) (uOf st2)) (Q.add (qShOf st3) (uOf st3))))
                         (Q.add (Q.add (qShOf st1) (Q.add (qShOf st2) (qShOf st3)))
                                (Q.add (uOf st1) (Q.add (uOf st2) (uOf st3)))) := by
        unfold Q.equiv Q.add; simp only [Int.natCast_mul]; grind
      exact Q.equiv_trans hre (Q.equiv_trans (Q.add_equiv_congr hq_zero hu_zero) (by decide))
    exact ⟨Q.le_of_equiv (Q.equiv_symm hq_zero), Q.le_of_equiv hqu_zero, Q.le_of_equiv hx_sum⟩

private theorem sigma_asymmetric_carry_exclusion_aux :
    ∀ (d : Nat) (st1 st2 st3 : TowerState)
      (P1 P2 P3 W1 W2 W3 : Fin d → Q),
      ValidState st1 → ValidState st2 → ValidState st3 →
      Q.equiv (Q.add (zOf st1) (Q.add (zOf st2) (zOf st3))) (Q.ofInt 0) →
      Q.le (Q.ofInt 0) (Q.add st1.h (Q.add st2.h st3.h)) →
      ((Q.equiv st1.t st2.t ∧ Q.equiv st2.t st3.t ∧
          ((st1.sig = .low ∧ st2.sig = .low ∧ st3.sig = .high) ∨
           (st1.sig = .low ∧ st2.sig = .high ∧ st3.sig = .low) ∨
           (st1.sig = .high ∧ st2.sig = .low ∧ st3.sig = .low))) ∨
       ((Q.equiv st1.t (Q.ofInt 0) ∨ st1.sig = .low) ∧
        (Q.equiv st2.t (Q.ofInt 0) ∨ st2.sig = .low) ∧
        (Q.equiv st3.t (Q.ofInt 0) ∨ st3.sig = .low))) →
      TowerWitness d st1 P1 W1 → TowerWitness d st2 P2 W2 → TowerWitness d st3 P3 W3 →
      (∀ i : Fin d, Q.ModOneEq (Q.add (P1 i) (Q.add (P2 i) (P3 i))) halfQ) →
      False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _ => nomatch h1
  | 1, st1, st2, st3, P1, P2, P3, W1, W2, W3, _, _, _, _, _, _, h1, h2, h3, hsum => by
    cases h1 with
    | base _ _ _ w1 hlo1 hhi1 hm1 _ =>
      cases h2 with
      | base _ _ _ w2 hlo2 hhi2 hm2 _ =>
        cases h3 with
        | base _ _ _ w3 hlo3 hhi3 hm3 _ =>
          have hmod := hsum ⟨0, Nat.zero_lt_one⟩
          have hwm : Q.ModOneEq (Q.add w1 (Q.add w2 w3)) halfQ :=
            Q.modOneEq_trans (Q.modOneEq_symm (Q.modOneEq_add hm1 (Q.modOneEq_add hm2 hm3))) hmod
          rcases hwm with ⟨k, hk⟩
          have hgt : Q.lt halfQ (Q.add w1 (Q.add w2 w3)) :=
            Q.lt_of_equiv_left (by decide : Q.equiv (Q.add sixthQ (Q.add sixthQ sixthQ)) halfQ)
              (Q.add_lt_add hlo1 (Q.add_lt_add hlo2 hlo3))
          have hlt : Q.lt (Q.add w1 (Q.add w2 w3)) (Q.mkPos 3 2 Q.pos_2) :=
            Q.lt_of_equiv_right (by decide : Q.equiv (Q.add halfQ (Q.add halfQ halfQ)) (Q.mkPos 3 2 Q.pos_2))
              (Q.add_lt_add hhi1 (Q.add_lt_add hhi2 hhi3))
          have hk0 : 0 < k := Q.modOneEq_int_gt_of_gt hk (Q.sub_pos_of_lt hgt)
          have hk1 : k < 1 := Q.modOneEq_int_lt_of_lt hk (by
            have := Q.sub_lt_sub_of_lt_of_le hlt (Q.le_refl halfQ)
            exact Q.lt_of_equiv_right (by decide : Q.equiv (Q.sub (Q.mkPos 3 2 Q.pos_2) halfQ) (Q.ofInt 1)) this)
          omega
  | d + 2, st1, st2, st3, P1, P2, P3, W1, W2, W3, hv1, hv2, hv3, hz, hh, hcase, h1, h2, h3, hsum => by
    -- Extract the 3 inequalities: sum q_sh >= 0, sum (q_sh + u) <= 0, sum x <= 0
    have ⟨hqsum, hqusum, hxsum⟩ :
        Q.le (Q.ofInt 0) (Q.add (qShOf st1) (Q.add (qShOf st2) (qShOf st3))) ∧
        Q.le (Q.add (Q.add (qShOf st1) (uOf st1))
                    (Q.add (Q.add (qShOf st2) (uOf st2)) (Q.add (qShOf st3) (uOf st3)))) (Q.ofInt 0) ∧
        Q.le (Q.add st1.x (Q.add st2.x st3.x)) (Q.ofInt 0) := by
      rcases hcase with ⟨ht12, ht23, hsig⟩ | ⟨hs1, hs2, hs3⟩
      · exact case1_triple_sums hz ht12 ht23 hsig
      · have ⟨q1, u1, x1⟩ := case2_single_bound hv1 hs1
        have ⟨q2, u2, x2⟩ := case2_single_bound hv2 hs2
        have ⟨q3, u3, x3⟩ := case2_single_bound hv3 hs3
        refine ⟨?_, ?_, ?_⟩
        · have h0 : Q.equiv (Q.add (Q.ofInt 0) (Q.add (Q.ofInt 0) (Q.ofInt 0))) (Q.ofInt 0) := by decide
          exact Q.le_of_equiv_left h0 (Q.add_le_add q1 (Q.add_le_add q2 q3))
        · have hadd := Q.add_le_add u1 (Q.add_le_add u2 u3)
          have hfact : Q.equiv (Q.add (Q.mul aParam (zOf st1)) (Q.add (Q.mul aParam (zOf st2)) (Q.mul aParam (zOf st3))))
                               (Q.mul aParam (Q.add (zOf st1) (Q.add (zOf st2) (zOf st3)))) := by
            unfold Q.equiv Q.add Q.mul; simp only [Int.natCast_mul]; grind
          have h0 : Q.equiv (Q.mul aParam (Q.add (zOf st1) (Q.add (zOf st2) (zOf st3)))) (Q.ofInt 0) := by
            have hm := Q.mul_equiv_congr (Q.equiv_refl aParam) hz
            have hz0 : Q.equiv (Q.mul aParam (Q.ofInt 0)) (Q.ofInt 0) := by unfold Q.equiv Q.mul Q.ofInt; simp
            exact Q.equiv_trans hm hz0
          exact Q.le_of_equiv_right (Q.equiv_trans hfact h0) hadd
        · exact Q.le_of_equiv_right hz (Q.add_le_add x1 (Q.add_le_add x2 x3))
    -- Sum of p_i >= 1/2 * sum h_i >= 0
    have hpsum : Q.le (Q.ofInt 0) (Q.add (pOf st1) (Q.add (pOf st2) (pOf st3))) := by
      have hp1 := Q.le_maxQ_left (Q.mul halfQ st1.h) (Q.minQ (Q.sub (uOf st1) quarterQ) (Q.mul halfQ (Q.sub tMax (Q.mul gParam st1.x))))
      have hp2 := Q.le_maxQ_left (Q.mul halfQ st2.h) (Q.minQ (Q.sub (uOf st2) quarterQ) (Q.mul halfQ (Q.sub tMax (Q.mul gParam st2.x))))
      have hp3 := Q.le_maxQ_left (Q.mul halfQ st3.h) (Q.minQ (Q.sub (uOf st3) quarterQ) (Q.mul halfQ (Q.sub tMax (Q.mul gParam st3.x))))
      have hhalf := Q.mul_nonneg (by decide : Q.le (Q.ofInt 0) halfQ) hh
      have hfact : Q.equiv (Q.mul halfQ (Q.add st1.h (Q.add st2.h st3.h)))
                           (Q.add (Q.mul halfQ st1.h) (Q.add (Q.mul halfQ st2.h) (Q.mul halfQ st3.h))) := by
        unfold Q.equiv Q.add Q.mul; simp only [Int.natCast_mul]; grind
      exact Q.le_trans (Q.le_of_equiv_right hfact hhalf) (Q.add_le_add hp1 (Q.add_le_add hp2 hp3))
    -- Common extraction lemma for stepLow/stepHigh at coordinate 0:
    have extract_step :
        ∀ (st : TowerState) (P W : Fin (d + 2) → Q),
          TowerWitness (d + 2) st P W →
          ∃ w : Q,
            let y := Q.sub w (qShOf st)
            Q.lt (pOf st) y ∧
            Q.lt y (Q.minQ (Q.add threeQuartersQ (pOf st)) (Q.add halfQ (uOf st))) ∧
            Q.ModOneEq (P ⟨0, Nat.zero_lt_succ (d + 1)⟩) w ∧
            ((Q.lt y (Q.add halfQ (pOf st)) ∧ TowerWitness (d + 1) (lowChild st y) (fun i => P i.succ) (fun i => W i.succ)) ∨
             Q.lt (Q.add halfQ (pOf st)) y) := by
      intro st P W hw
      cases hw with
      | stepLow _ _ _ _ w hlo hhi hbr hm _ hsub => exact ⟨w, hlo, hhi, hm, Or.inl ⟨hbr, hsub⟩⟩
      | stepHigh _ _ _ _ _ w hlo hhi hbr hm _ _ _ => exact ⟨w, hlo, hhi, hm, Or.inr hbr⟩
    rcases extract_step st1 P1 W1 h1 with ⟨w1, hlo1, hhi1, hm1, hbr1⟩
    rcases extract_step st2 P2 W2 h2 with ⟨w2, hlo2, hhi2, hm2, hbr2⟩
    rcases extract_step st3 P3 W3 h3 with ⟨w3, hlo3, hhi3, hm3, hbr3⟩
    let y1 := Q.sub w1 (qShOf st1)
    let y2 := Q.sub w2 (qShOf st2)
    let y3 := Q.sub w3 (qShOf st3)
    -- Show 0 < w1 + w2 + w3 < 3/2, hence w1 + w2 + w3 = 1/2!
    have hw_gt0 : Q.lt (Q.ofInt 0) (Q.add w1 (Q.add w2 w3)) := by
      have hysum : Q.lt (Q.ofInt 0) (Q.add y1 (Q.add y2 y3)) :=
        Q.lt_of_le_of_lt hpsum (Q.add_lt_add hlo1 (Q.add_lt_add hlo2 hlo3))
      have hadd := Q.add_lt_add_of_le_of_lt hqsum hysum
      have heq0 : Q.equiv (Q.add (Q.ofInt 0) (Q.ofInt 0)) (Q.ofInt 0) := by decide
      have heqR : Q.equiv (Q.add (Q.add (qShOf st1) (Q.add (qShOf st2) (qShOf st3))) (Q.add y1 (Q.add y2 y3)))
                          (Q.add w1 (Q.add w2 w3)) := by
        simp only [y1, y2, y3, Q.equiv, Q.sub, Q.add, Q.neg, Int.natCast_mul]; grind
      exact Q.lt_of_equiv_left heq0 (Q.lt_of_equiv_right heqR hadd)
    have hw_lt32 : Q.lt (Q.add w1 (Q.add w2 w3)) (Q.mkPos 3 2 Q.pos_2) := by
      have hu1 := Q.lt_of_lt_of_le hhi1 (Q.minQ_le_right _ _)
      have hu2 := Q.lt_of_lt_of_le hhi2 (Q.minQ_le_right _ _)
      have hu3 := Q.lt_of_lt_of_le hhi3 (Q.minQ_le_right _ _)
      have hadd := Q.add_lt_add hu1 (Q.add_lt_add hu2 hu3)
      have hadd2 := Q.add_lt_add_of_le_of_lt (Q.le_refl (Q.add (qShOf st1) (Q.add (qShOf st2) (qShOf st3)))) hadd
      have heqL : Q.equiv (Q.add (Q.add (qShOf st1) (Q.add (qShOf st2) (qShOf st3))) (Q.add y1 (Q.add y2 y3)))
                          (Q.add w1 (Q.add w2 w3)) := by
        simp only [y1, y2, y3, Q.equiv, Q.sub, Q.add, Q.neg, Int.natCast_mul]; grind
      have heqR : Q.equiv (Q.add (Q.add (qShOf st1) (Q.add (qShOf st2) (qShOf st3)))
                                 (Q.add (Q.add halfQ (uOf st1)) (Q.add (Q.add halfQ (uOf st2)) (Q.add halfQ (uOf st3)))))
                          (Q.add (Q.mkPos 3 2 Q.pos_2)
                                 (Q.add (Q.add (qShOf st1) (uOf st1))
                                        (Q.add (Q.add (qShOf st2) (uOf st2)) (Q.add (qShOf st3) (uOf st3))))) := by
        unfold Q.equiv Q.add halfQ Q.mkPos; simp only [Int.natCast_mul]; grind
      have hlt' := Q.lt_of_equiv_left heqL (Q.lt_of_equiv_right heqR hadd2)
      have hleR : Q.le (Q.add (Q.mkPos 3 2 Q.pos_2)
                              (Q.add (Q.add (qShOf st1) (uOf st1))
                                     (Q.add (Q.add (qShOf st2) (uOf st2)) (Q.add (qShOf st3) (uOf st3)))))
                       (Q.mkPos 3 2 Q.pos_2) := by
        have h3 := Q.add_le_add (Q.le_refl (Q.mkPos 3 2 Q.pos_2)) hqusum
        have heq0 : Q.equiv (Q.add (Q.mkPos 3 2 Q.pos_2) (Q.ofInt 0)) (Q.mkPos 3 2 Q.pos_2) := by decide
        exact Q.le_of_equiv_right heq0 h3
      exact Q.lt_of_lt_of_le hlt' hleR
    have hwm : Q.ModOneEq (Q.add w1 (Q.add w2 w3)) halfQ :=
      Q.modOneEq_trans (Q.modOneEq_symm (Q.modOneEq_add hm1 (Q.modOneEq_add hm2 hm3))) (hsum ⟨0, Nat.zero_lt_succ (d + 1)⟩)
    rcases hwm with ⟨k, hk⟩
    have hk_gt : -1 < k := Q.modOneEq_int_gt_of_gt hk (by
      have := Q.sub_lt_sub_of_lt_of_le hw_gt0 (Q.le_refl halfQ)
      have h1 : Q.lt (Q.ofInt (-1)) (Q.sub (Q.ofInt 0) halfQ) := by decide
      exact Q.lt_trans h1 this)
    have hk_lt : k < 1 := Q.modOneEq_int_lt_of_lt hk (by
      have := Q.sub_lt_sub_of_lt_of_le hw_lt32 (Q.le_refl halfQ)
      exact Q.lt_of_equiv_right (by decide : Q.equiv (Q.sub (Q.mkPos 3 2 Q.pos_2) halfQ) (Q.ofInt 1)) this)
    have hk0 : k = 0 := by omega
    rw [hk0] at hk
    have hw_half : Q.equiv (Q.add w1 (Q.add w2 w3)) halfQ := by
      simp only [Q.equiv, Q.sub, Q.add, Q.neg, Q.ofInt, Int.ofNat_one, Int.zero_mul, Int.mul_one, Int.neg_mul] at hk ⊢
      omega
    -- Hence y1 + y2 + y3 <= 1/2!
    have hy_le_half : Q.le (Q.add y1 (Q.add y2 y3)) halfQ := by
      have heq : Q.equiv (Q.add y1 (Q.add y2 y3))
                         (Q.sub (Q.add w1 (Q.add w2 w3)) (Q.add (qShOf st1) (Q.add (qShOf st2) (qShOf st3)))) := by
        simp only [y1, y2, y3, Q.equiv, Q.sub, Q.add, Q.neg, Int.natCast_mul]; grind
      have hsub := Q.sub_le_sub (Q.le_of_equiv hw_half) hqsum
      have hz0 : Q.equiv (Q.sub halfQ (Q.ofInt 0)) halfQ := by decide
      exact Q.le_of_equiv_left (Q.equiv_symm heq) (Q.le_of_equiv_right hz0 hsub)
    -- Therefore NONE of the three points can take the high branch!
    have no_high : ∀ (a b c pa pb pc : Q),
        Q.le (Q.ofInt 0) (Q.add pa (Q.add pb pc)) →
        Q.lt (Q.add halfQ pa) a → Q.lt pb b → Q.lt pc c →
        Q.le (Q.add a (Q.add b c)) halfQ → False := by
      intro a b c pa pb pc hp ha hb hc hle
      have h1 := Q.add_lt_add ha (Q.add_lt_add hb hc)
      have heq : Q.equiv (Q.add (Q.add halfQ pa) (Q.add pb pc))
                         (Q.add halfQ (Q.add pa (Q.add pb pc))) := by
        unfold Q.equiv Q.add; simp only [Int.natCast_mul]; grind
      have h2 := Q.lt_of_equiv_left heq h1
      have h3 : Q.le halfQ (Q.add halfQ (Q.add pa (Q.add pb pc))) := by
        have := Q.add_le_add (Q.le_refl halfQ) hp
        exact Q.le_of_equiv_left (by decide : Q.equiv (Q.add halfQ (Q.ofInt 0)) halfQ) this
      have hlt := Q.lt_of_le_of_lt h3 h2
      have hcontra := Q.lt_of_lt_of_le hlt hle
      unfold Q.lt at hcontra; omega
    have hlow1 : Q.lt y1 (Q.add halfQ (pOf st1)) ∧ TowerWitness (d + 1) (lowChild st1 y1) (fun i => P1 i.succ) (fun i => W1 i.succ) := by
      rcases hbr1 with hl | hr
      · exact hl
      · exact False.elim (no_high y1 y2 y3 (pOf st1) (pOf st2) (pOf st3) hpsum hr hlo2 hlo3 hy_le_half)
    have hlow2 : Q.lt y2 (Q.add halfQ (pOf st2)) ∧ TowerWitness (d + 1) (lowChild st2 y2) (fun i => P2 i.succ) (fun i => W2 i.succ) := by
      rcases hbr2 with hl | hr
      · exact hl
      · have hp' : Q.le (Q.ofInt 0) (Q.add (pOf st2) (Q.add (pOf st1) (pOf st3))) := by
          have heq : Q.equiv (Q.add (pOf st1) (Q.add (pOf st2) (pOf st3)))
                             (Q.add (pOf st2) (Q.add (pOf st1) (pOf st3))) := by
            unfold Q.equiv Q.add; simp only [Int.natCast_mul]; grind
          exact Q.le_of_equiv_right heq hpsum
        have hy' : Q.le (Q.add y2 (Q.add y1 y3)) halfQ := by
          have heq : Q.equiv (Q.add y1 (Q.add y2 y3)) (Q.add y2 (Q.add y1 y3)) := by
            unfold Q.equiv Q.add; simp only [Int.natCast_mul]; grind
          exact Q.le_of_equiv_left heq hy_le_half
        exact False.elim (no_high y2 y1 y3 (pOf st2) (pOf st1) (pOf st3) hp' hr hlo1 hlo3 hy')
    have hlow3 : Q.lt y3 (Q.add halfQ (pOf st3)) ∧ TowerWitness (d + 1) (lowChild st3 y3) (fun i => P3 i.succ) (fun i => W3 i.succ) := by
      rcases hbr3 with hl | hr
      · exact hl
      · have hp' : Q.le (Q.ofInt 0) (Q.add (pOf st3) (Q.add (pOf st1) (pOf st2))) := by
          have heq : Q.equiv (Q.add (pOf st1) (Q.add (pOf st2) (pOf st3)))
                             (Q.add (pOf st3) (Q.add (pOf st1) (pOf st2))) := by
            unfold Q.equiv Q.add; simp only [Int.natCast_mul]; grind
          exact Q.le_of_equiv_right heq hpsum
        have hy' : Q.le (Q.add y3 (Q.add y1 y2)) halfQ := by
          have heq : Q.equiv (Q.add y1 (Q.add y2 y3)) (Q.add y3 (Q.add y1 y2)) := by
            unfold Q.equiv Q.add; simp only [Int.natCast_mul]; grind
          exact Q.le_of_equiv_left heq hy_le_half
        exact False.elim (no_high y3 y1 y2 (pOf st3) (pOf st1) (pOf st2) hp' hr hlo1 hlo2 hy')
    -- Domain invariance gives ValidState for all 3 low children and h'_i >= -kappa * x_i!
    have inv1 := tower_domain_invariance st1 w1 hv1 hlo1 hhi1
    have inv2 := tower_domain_invariance st2 w2 hv2 hlo2 hhi2
    have inv3 := tower_domain_invariance st3 w3 hv3 hlo3 hhi3
    have hvc1 : ValidState (lowChild st1 y1) := inv1.2.2.2.1 hlow1.1
    have hvc2 : ValidState (lowChild st2 y2) := inv2.2.2.2.1 hlow2.1
    have hvc3 : ValidState (lowChild st3 y3) := inv3.2.2.2.1 hlow3.1
    -- Sum of z'_i = g * sum z_i + 2 * sum w_i - 1 = 0!
    have hz' : Q.equiv (Q.add (zOf (lowChild st1 y1)) (Q.add (zOf (lowChild st2 y2)) (zOf (lowChild st3 y3)))) (Q.ofInt 0) := by
      have hc := Q.add_equiv_congr (zNext_low st1 w1) (Q.add_equiv_congr (zNext_low st2 w2) (zNext_low st3 w3))
      have hre : Q.equiv
          (Q.add (Q.sub (Q.add (Q.mul gParam (zOf st1)) (Q.mul (Q.ofInt 2) w1)) thirdQ)
                 (Q.add (Q.sub (Q.add (Q.mul gParam (zOf st2)) (Q.mul (Q.ofInt 2) w2)) thirdQ)
                        (Q.sub (Q.add (Q.mul gParam (zOf st3)) (Q.mul (Q.ofInt 2) w3)) thirdQ)))
          (Q.sub (Q.add (Q.mul gParam (Q.add (zOf st1) (Q.add (zOf st2) (zOf st3))))
                        (Q.mul (Q.ofInt 2) (Q.add w1 (Q.add w2 w3))))
                 (Q.ofInt 1)) := by
        simp only [Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, thirdQ, Q.ofInt, Q.mkPos, Int.natCast_mul, Int.ofNat_one]; grind
      have hgz0 : Q.equiv (Q.mul gParam (Q.add (zOf st1) (Q.add (zOf st2) (zOf st3)))) (Q.ofInt 0) := by
        have hm := Q.mul_equiv_congr (Q.equiv_refl gParam) hz
        have hz0 : Q.equiv (Q.mul gParam (Q.ofInt 0)) (Q.ofInt 0) := by unfold Q.equiv Q.mul Q.ofInt; simp
        exact Q.equiv_trans hm hz0
      have h2w1 : Q.equiv (Q.mul (Q.ofInt 2) (Q.add w1 (Q.add w2 w3))) (Q.ofInt 1) :=
        Q.equiv_trans (Q.mul_equiv_congr (Q.equiv_refl _) hw_half) (by decide)
      exact Q.equiv_trans hc (Q.equiv_trans hre (Q.equiv_trans (Q.sub_equiv_congr (Q.add_equiv_congr hgz0 h2w1) (Q.equiv_refl _)) (by decide)))
    -- Each h'_i >= -kappa * x_i, so sum h'_i >= -kappa * sum x_i >= 0!
    have hh_each : ∀ (st : TowerState) (w : Q),
        ValidState st →
        (Q.lt (Q.ofInt 0) (tNextOf st) → Q.lt (Q.ofInt 0) st.x) →
        Q.le (Q.mul (Q.neg kapParam) st.x) (lowChild st (Q.sub w (qShOf st))).h := by
      intro st w _ htx
      unfold lowChild lowChildWith
      by_cases ht0 : (tNextOf st).num = 0
      · simp only [ht0, beq_self_eq_true, ↓reduceIte]; exact Q.le_refl _
      · have hbf : ((tNextOf st).num == 0) = false := beq_false_of_ne ht0
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have htpos : Q.lt (Q.ofInt 0) (tNextOf st) := by
          have hge : Q.le (Q.ofInt 0) (tNextOf st) := Q.le_maxQ_left _ _
          unfold Q.le Q.ofInt at hge; simp at hge
          unfold Q.lt Q.ofInt; simp; omega
        have hxpos := htx htpos
        have hm := Q.mul_le_mul_of_nonpos_left (Q.le_of_lt hxpos) (by decide : Q.le (Q.neg kapParam) (Q.ofInt 0))
        have hz0 : Q.equiv (Q.mul (Q.neg kapParam) (Q.ofInt 0)) (Q.ofInt 0) := by unfold Q.equiv Q.mul Q.ofInt; simp
        exact Q.le_of_equiv_right hz0 hm
    have hh' : Q.le (Q.ofInt 0) (Q.add (lowChild st1 y1).h (Q.add (lowChild st2 y2).h (lowChild st3 y3).h)) := by
      have h1' := hh_each st1 w1 hv1 inv1.2.2.1
      have h2' := hh_each st2 w2 hv2 inv2.2.2.1
      have h3' := hh_each st3 w3 hv3 inv3.2.2.1
      have hadd := Q.add_le_add h1' (Q.add_le_add h2' h3')
      have hneg := Q.mul_le_mul_of_nonpos_left hxsum (by decide : Q.le (Q.neg kapParam) (Q.ofInt 0))
      have hz0 : Q.equiv (Q.mul (Q.neg kapParam) (Q.ofInt 0)) (Q.ofInt 0) := by unfold Q.equiv Q.mul Q.ofInt; simp
      have hfact : Q.equiv (Q.mul (Q.neg kapParam) (Q.add st1.x (Q.add st2.x st3.x)))
                           (Q.add (Q.mul (Q.neg kapParam) st1.x)
                                  (Q.add (Q.mul (Q.neg kapParam) st2.x) (Q.mul (Q.neg kapParam) st3.x))) := by
        unfold Q.equiv Q.add Q.mul Q.neg; simp only [Int.natCast_mul]; grind
      exact Q.le_trans (Q.le_of_equiv_left hz0 (Q.le_of_equiv_right hfact hneg)) hadd
    -- Recurse on d + 1 in Case 2 (all 3 children have sig = .low)!
    exact sigma_asymmetric_carry_exclusion_aux (d + 1)
      (lowChild st1 y1) (lowChild st2 y2) (lowChild st3 y3)
      (fun i => P1 i.succ) (fun i => P2 i.succ) (fun i => P3 i.succ)
      (fun i => W1 i.succ) (fun i => W2 i.succ) (fun i => W3 i.succ)
      hvc1 hvc2 hvc3 hz' hh'
      (Or.inr ⟨Or.inr rfl, Or.inr rfl, Or.inr rfl⟩)
      hlow1.2 hlow2.2 hlow3.2 (fun i => hsum i.succ)

theorem sigma_asymmetric_carry_exclusion (d : Nat) (hd : 1 ≤ d)
    (st1 st2 st3 : TowerState)
    (hv1 : ValidState st1) (hv2 : ValidState st2) (hv3 : ValidState st3)
    (hz : Q.equiv (Q.add (zOf st1) (Q.add (zOf st2) (zOf st3))) (Q.ofInt 0))
    (hh : Q.le (Q.ofInt 0) (Q.add st1.h (Q.add st2.h st3.h)))
    (hcase :
      (Q.equiv st1.t st2.t ∧ Q.equiv st2.t st3.t ∧
        ((st1.sig = .low ∧ st2.sig = .low ∧ st3.sig = .high) ∨
         (st1.sig = .low ∧ st2.sig = .high ∧ st3.sig = .low) ∨
         (st1.sig = .high ∧ st2.sig = .low ∧ st3.sig = .low))) ∨
      ((Q.equiv st1.t (Q.ofInt 0) ∨ st1.sig = .low) ∧
       (Q.equiv st2.t (Q.ofInt 0) ∨ st2.sig = .low) ∧
       (Q.equiv st3.t (Q.ofInt 0) ∨ st3.sig = .low)))
    (P1 P2 P3 : Fin d → Q)
    (hP1 : InTower d st1 P1) (hP2 : InTower d st2 P2) (hP3 : InTower d st3 P3)
    (hsum : ∀ i : Fin d, Q.ModOneEq (Q.add (P1 i) (Q.add (P2 i) (P3 i))) halfQ) :
    False := by
  have _ := hd
  rcases hP1 with ⟨W1, hW1⟩
  rcases hP2 with ⟨W2, hW2⟩
  rcases hP3 with ⟨W3, hW3⟩
  exact sigma_asymmetric_carry_exclusion_aux d st1 st2 st3 P1 P2 P3 W1 W2 W3 hv1 hv2 hv3 hz hh hcase hW1 hW2 hW3 hsum

theorem tower_no_carry_minus_one_three_ap (d : Nat) (hd : 1 ≤ d)
    (st : TowerState) (hv : ValidState st)
    (X Y Z WX WY WZ : Fin d → Q)
    (hX : TowerWitness d st X WX) (hY : TowerWitness d st Y WY) (hZ : TowerWitness d st Z WZ)
    (hap : ∀ i : Fin d, Q.ModOneEq (Q.add (X i) (Z i)) (Q.mul (Q.ofInt 2) (Y i)))
    (hcarry : Q.equiv (Q.add (WX ⟨0, hd⟩) (WZ ⟨0, hd⟩))
                      (Q.sub (Q.mul (Q.ofInt 2) (WY ⟨0, hd⟩)) (Q.ofInt 1))) :
    False := by
  cases d with
  | zero => omega
  | succ d' =>
    cases d' with
    | zero =>
      cases hX with
      | base _ _ _ wx hlox hhix _ hwx =>
        cases hY with
        | base _ _ _ wy hloy hhiy _ hwy =>
          cases hZ with
          | base _ _ _ wz hloz hhiz _ hwz =>
            have hc := Q.equiv_trans (Q.equiv_symm (Q.add_equiv_congr hwx hwz))
              (Q.equiv_trans hcarry (Q.sub_equiv_congr (Q.mul_equiv_congr (Q.equiv_refl _) hwy) (Q.equiv_refl _)))
            -- wx + wz > 1/3, while 2*wy - 1 < 0, contradiction!
            have h1 : Q.lt thirdQ (Q.add wx wz) :=
              Q.lt_of_equiv_left (by decide : Q.equiv (Q.add sixthQ sixthQ) thirdQ) (Q.add_lt_add hlox hloz)
            have h2 : Q.lt (Q.sub (Q.mul (Q.ofInt 2) wy) (Q.ofInt 1)) (Q.ofInt 0) :=
              Q.lt_of_lt_of_le (Q.sub_lt_sub_of_lt_of_le (Q.mul_lt_mul_of_pos_left hhiy (by decide)) (Q.le_refl _)) (by decide)
            have h3 := Q.lt_trans (Q.lt_trans (by decide : Q.lt (Q.ofInt 0) thirdQ) h1) (Q.lt_of_equiv_left (Q.equiv_symm hc) h2)
            exact Q.lt_irrefl _ h3
    | succ d'' =>
      have extract_step :
          ∀ (P W : Fin (d'' + 2) → Q),
            TowerWitness (d'' + 2) st P W →
            ∃ w : Q,
              let y := Q.sub w (qShOf st)
              Q.lt (pOf st) y ∧
              Q.lt y (Q.minQ (Q.add threeQuartersQ (pOf st)) (Q.add halfQ (uOf st))) ∧
              Q.equiv (W ⟨0, Nat.zero_lt_succ (d'' + 1)⟩) w ∧
              ((Q.lt y (Q.add halfQ (pOf st)) ∧ TowerWitness (d'' + 1) (lowChild st y) (fun i => P i.succ) (fun i => W i.succ)) ∨
               (Q.lt (Q.add halfQ (pOf st)) y ∧
                ∃ P' : Fin (d'' + 1) → Q,
                  (∀ i, Q.ModOneEq (P' i) (Q.sub halfQ (Q.mul (Q.ofInt 2) (P i.succ)))) ∧
                  TowerWitness (d'' + 1) (highChild st y) P' (fun i => W i.succ))) := by
        intro P W hw
        cases hw with
        | stepLow _ _ _ _ w hlo hhi hbr _ heqw hsub => exact ⟨w, hlo, hhi, heqw, Or.inl ⟨hbr, hsub⟩⟩
        | stepHigh _ _ _ _ P' w hlo hhi hbr _ heqw hm' hsub => exact ⟨w, hlo, hhi, heqw, Or.inr ⟨hbr, P', hm', hsub⟩⟩
      rcases extract_step X WX hX with ⟨wx, hlox, hhix, hwx, hbrx⟩
      rcases extract_step Y WY hY with ⟨wy, hloy, hhiy, hwy, hbry⟩
      rcases extract_step Z WZ hZ with ⟨wz, hloz, hhiz, hwz, hbrz⟩
      let yx := Q.sub wx (qShOf st)
      let yy := Q.sub wy (qShOf st)
      let yz := Q.sub wz (qShOf st)
      let p := pOf st
      have hcW : Q.equiv (Q.add wx wz) (Q.sub (Q.mul (Q.ofInt 2) wy) (Q.ofInt 1)) :=
        Q.equiv_trans (Q.equiv_symm (Q.add_equiv_congr hwx hwz))
          (Q.equiv_trans hcarry (Q.sub_equiv_congr (Q.mul_equiv_congr (Q.equiv_refl _) hwy) (Q.equiv_refl _)))
      have hcY : Q.equiv (Q.add yx yz) (Q.sub (Q.mul (Q.ofInt 2) yy) (Q.ofInt 1)) := by
        have h1 : Q.equiv (Q.add yx yz) (Q.sub (Q.add wx wz) (Q.mul (Q.ofInt 2) (qShOf st))) := by
          simp only [yx, yz, Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, Q.ofInt, Int.natCast_mul, Int.ofNat_one]; grind
        have h2 : Q.equiv (Q.sub (Q.sub (Q.mul (Q.ofInt 2) wy) (Q.ofInt 1)) (Q.mul (Q.ofInt 2) (qShOf st)))
                          (Q.sub (Q.mul (Q.ofInt 2) yy) (Q.ofInt 1)) := by
          simp only [yy, Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, Q.ofInt, Int.natCast_mul, Int.ofNat_one]; grind
        exact Q.equiv_trans h1 (Q.equiv_trans (Q.sub_equiv_congr hcW (Q.equiv_refl _)) h2)
      -- Force yy > 1/2 + p (high) and yx, yz < 1/2 + p (low)!
      have hhy : Q.lt (Q.add halfQ p) yy := by
        -- 2*yy - 1 = yx + yz > 2*p => 2*yy > 1 + 2*p => yy > 1/2 + p
        have h1 := Q.lt_of_equiv_right hcY (Q.add_lt_add hlox hloz)
        have h2 : Q.lt (Q.mul (Q.ofInt 2) (Q.add halfQ p)) (Q.mul (Q.ofInt 2) yy) := by
          have ha := Q.add_lt_add_of_lt_of_le h1 (Q.le_refl (Q.ofInt 1))
          have eL : Q.equiv (Q.add (Q.add p p) (Q.ofInt 1)) (Q.mul (Q.ofInt 2) (Q.add halfQ p)) := by
            unfold Q.equiv Q.add Q.mul halfQ Q.ofInt Q.mkPos; simp only [Int.natCast_mul, Int.ofNat_one]; grind
          have eR : Q.equiv (Q.add (Q.sub (Q.mul (Q.ofInt 2) yy) (Q.ofInt 1)) (Q.ofInt 1)) (Q.mul (Q.ofInt 2) yy) := by
            simp only [Q.equiv, Q.sub, Q.add, Q.neg, Q.ofInt, Int.natCast_mul, Int.ofNat_one]; grind
          exact Q.lt_of_equiv_left eL (Q.lt_of_equiv_right eR ha)
        unfold Q.lt Q.mul Q.ofInt at h2
        unfold Q.lt
        simp only [Int.natCast_mul, Int.ofNat_one, Int.one_mul, Int.mul_assoc] at h2
        omega
      have hlx : Q.lt yx (Q.add halfQ p) := by
        -- yx = 2*yy - 1 - yz < 2*(3/4 + p) - 1 - p = 1/2 + p!
        have hhiy' := Q.lt_of_lt_of_le hhiy (Q.minQ_le_left _ _)
        have h1 : Q.lt (Q.add yx p) (Q.add yx yz) := Q.add_lt_add_of_le_of_lt (Q.le_refl yx) hloz
        have h2 : Q.lt (Q.add yx p) (Q.sub (Q.mul (Q.ofInt 2) (Q.add threeQuartersQ p)) (Q.ofInt 1)) :=
          Q.lt_trans (Q.lt_of_equiv_right hcY h1) (Q.sub_lt_sub_of_lt_of_le (Q.mul_lt_mul_of_pos_left hhiy' (by decide)) (Q.le_refl _))
        have h3 := Q.sub_lt_sub_of_lt_of_le h2 (Q.le_refl p)
        have eL : Q.equiv (Q.sub (Q.add yx p) p) yx := by
          simp only [Q.equiv, Q.sub, Q.add, Q.neg, Int.natCast_mul]; grind
        have eR : Q.equiv (Q.sub (Q.sub (Q.mul (Q.ofInt 2) (Q.add threeQuartersQ p)) (Q.ofInt 1)) p) (Q.add halfQ p) := by
          unfold Q.equiv Q.sub Q.add Q.neg Q.mul halfQ threeQuartersQ Q.ofInt Q.mkPos
          simp only [Int.natCast_mul, Int.ofNat_one]; grind
        exact Q.lt_of_equiv_left eL (Q.lt_of_equiv_right eR h3)
      have hlz : Q.lt yz (Q.add halfQ p) := by
        have hhiy' := Q.lt_of_lt_of_le hhiy (Q.minQ_le_left _ _)
        have h1 : Q.lt (Q.add p yz) (Q.add yx yz) := Q.add_lt_add_of_lt_of_le hlox (Q.le_refl yz)
        have h2 : Q.lt (Q.add p yz) (Q.sub (Q.mul (Q.ofInt 2) (Q.add threeQuartersQ p)) (Q.ofInt 1)) :=
          Q.lt_trans (Q.lt_of_equiv_right hcY h1) (Q.sub_lt_sub_of_lt_of_le (Q.mul_lt_mul_of_pos_left hhiy' (by decide)) (Q.le_refl _))
        have h3 := Q.sub_lt_sub_of_lt_of_le h2 (Q.le_refl p)
        have eL : Q.equiv (Q.sub (Q.add p yz) p) yz := by
          simp only [Q.equiv, Q.sub, Q.add, Q.neg, Int.natCast_mul]; grind
        have eR : Q.equiv (Q.sub (Q.sub (Q.mul (Q.ofInt 2) (Q.add threeQuartersQ p)) (Q.ofInt 1)) p) (Q.add halfQ p) := by
          unfold Q.equiv Q.sub Q.add Q.neg Q.mul halfQ threeQuartersQ Q.ofInt Q.mkPos
          simp only [Int.natCast_mul, Int.ofNat_one]; grind
        exact Q.lt_of_equiv_left eL (Q.lt_of_equiv_right eR h3)
      have hwx_sub : TowerWitness (d'' + 1) (lowChild st yx) (fun i => X i.succ) (fun i => WX i.succ) := by
        rcases hbrx with ⟨_, hs⟩ | ⟨hgt, _⟩
        · exact hs
        · exact False.elim (Q.lt_irrefl _ (Q.lt_trans hlx hgt))
      have hwz_sub : TowerWitness (d'' + 1) (lowChild st yz) (fun i => Z i.succ) (fun i => WZ i.succ) := by
        rcases hbrz with ⟨_, hs⟩ | ⟨hgt, _⟩
        · exact hs
        · exact False.elim (Q.lt_irrefl _ (Q.lt_trans hlz hgt))
      have ⟨Y', hY'm, hwy_sub⟩ :
          ∃ Y' : Fin (d'' + 1) → Q,
            (∀ i, Q.ModOneEq (Y' i) (Q.sub halfQ (Q.mul (Q.ofInt 2) (Y i.succ)))) ∧
            TowerWitness (d'' + 1) (highChild st yy) Y' (fun i => WY i.succ) := by
        rcases hbry with ⟨hlt, _⟩ | ⟨_, Y', hm', hs⟩
        · exact False.elim (Q.lt_irrefl _ (Q.lt_trans hhy hlt))
        · exact ⟨Y', hm', hs⟩
      -- Domain invariance gives ValidState for all 3 child states
      have hvcX := (tower_domain_invariance st wx hv hlox hhix).2.2.2.1 hlx
      have hvcZ := (tower_domain_invariance st wz hv hloz hhiz).2.2.2.1 hlz
      have hvcY := (tower_domain_invariance st wy hv hloy hhiy).2.2.2.2 hhy
      -- Sum of z' = 2*(wx + wz - 2*wy) + 2 = 0!
      have hz' : Q.equiv (Q.add (zOf (lowChild st yx)) (Q.add (zOf (lowChild st yz)) (zOf (highChild st yy)))) (Q.ofInt 0) := by
        have hc := Q.add_equiv_congr (zNext_low st wx) (Q.add_equiv_congr (zNext_low st wz) (zNext_high st wy))
        have hre : Q.equiv
            (Q.add (Q.sub (Q.add (Q.mul gParam (zOf st)) (Q.mul (Q.ofInt 2) wx)) thirdQ)
                   (Q.add (Q.sub (Q.add (Q.mul gParam (zOf st)) (Q.mul (Q.ofInt 2) wz)) thirdQ)
                          (Q.sub (Q.add (Q.mul (Q.ofInt (-2)) (Q.mul gParam (zOf st))) (Q.mkPos 8 3 Q.pos_3))
                                 (Q.mul (Q.ofInt 4) wy))))
            (Q.add (Q.mul (Q.ofInt 2) (Q.sub (Q.add wx wz) (Q.sub (Q.mul (Q.ofInt 2) wy) (Q.ofInt 1)))) (Q.ofInt 0)) := by
          simp only [Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, thirdQ, Q.ofInt, Q.mkPos, Int.natCast_mul, Int.ofNat_one]; grind
        have h0 : Q.equiv (Q.sub (Q.add wx wz) (Q.sub (Q.mul (Q.ofInt 2) wy) (Q.ofInt 1))) (Q.ofInt 0) := by
          have := Q.sub_equiv_congr hcW (Q.equiv_refl (Q.sub (Q.mul (Q.ofInt 2) wy) (Q.ofInt 1)))
          have hz0 : Q.equiv (Q.sub (Q.sub (Q.mul (Q.ofInt 2) wy) (Q.ofInt 1)) (Q.sub (Q.mul (Q.ofInt 2) wy) (Q.ofInt 1))) (Q.ofInt 0) := by
            simp only [Q.equiv, Q.sub, Q.add, Q.neg, Q.ofInt, Int.natCast_mul, Int.ofNat_one]; grind
          exact Q.equiv_trans this hz0
        have h20 : Q.equiv (Q.add (Q.mul (Q.ofInt 2) (Q.sub (Q.add wx wz) (Q.sub (Q.mul (Q.ofInt 2) wy) (Q.ofInt 1)))) (Q.ofInt 0)) (Q.ofInt 0) :=
          Q.equiv_trans (Q.add_equiv_congr (Q.equiv_trans (Q.mul_equiv_congr (Q.equiv_refl _) h0) (by decide : Q.equiv (Q.mul (Q.ofInt 2) (Q.ofInt 0)) (Q.ofInt 0))) (Q.equiv_refl (Q.ofInt 0))) (by decide : Q.equiv (Q.add (Q.ofInt 0) (Q.ofInt 0)) (Q.ofInt 0))
        exact Q.equiv_trans hc (Q.equiv_trans hre h20)
      -- Sum of h' = 0 (all 3 share tNextOf st)!
      have hh' : Q.le (Q.ofInt 0) (Q.add (lowChild st yx).h (Q.add (lowChild st yz).h (highChild st yy).h)) := by
        unfold lowChild lowChildWith highChild highChildWith
        by_cases ht0 : (tNextOf st).num = 0
        · simp only [ht0, beq_self_eq_true, ↓reduceIte]
          have h0 : Q.equiv (Q.add (Q.mul (Q.neg kapParam) st.x)
                                   (Q.add (Q.mul (Q.neg kapParam) st.x) (Q.mul (Q.ofInt 2) (Q.mul kapParam st.x)))) (Q.ofInt 0) := by
            unfold Q.equiv Q.add Q.neg Q.mul Q.ofInt; simp only [Int.natCast_mul, Int.ofNat_one]; grind
          exact Q.le_of_equiv (Q.equiv_symm h0)
        · have hbf : ((tNextOf st).num == 0) = false := beq_false_of_ne ht0
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          decide
      -- Tail points X_succ + Z_succ + Y' == 1/2 (mod 1)!
      have hsum' : ∀ i : Fin (d'' + 1), Q.ModOneEq (Q.add (X i.succ) (Q.add (Z i.succ) (Y' i))) halfQ := by
        intro i
        have h1 := Q.modOneEq_add (Q.modOneEq_of_equiv (Q.equiv_refl (X i.succ)))
                     (Q.modOneEq_add (Q.modOneEq_of_equiv (Q.equiv_refl (Z i.succ))) (hY'm i))
        have h2 : Q.ModOneEq (Q.add (X i.succ) (Q.add (Z i.succ) (Q.sub halfQ (Q.mul (Q.ofInt 2) (Y i.succ)))))
                             (Q.add (Q.sub (Q.add (X i.succ) (Z i.succ)) (Q.mul (Q.ofInt 2) (Y i.succ))) halfQ) := by
          apply Q.modOneEq_of_equiv
          simp only [Q.equiv, Q.sub, Q.add, Q.neg, Int.natCast_mul]; grind
        have h3 : Q.ModOneEq (Q.sub (Q.add (X i.succ) (Z i.succ)) (Q.mul (Q.ofInt 2) (Y i.succ))) (Q.ofInt 0) := by
          rcases hap i.succ with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have hz0 : Q.equiv (Q.sub (Q.sub (Q.add (X i.succ) (Z i.succ)) (Q.mul (Q.ofInt 2) (Y i.succ))) (Q.ofInt 0))
                             (Q.sub (Q.add (X i.succ) (Z i.succ)) (Q.mul (Q.ofInt 2) (Y i.succ))) := by
            unfold Q.equiv Q.sub Q.add Q.neg Q.ofInt; simp only [Int.natCast_mul, Int.ofNat_one]; grind
          exact Q.equiv_trans hz0 hk
        have h4 := Q.modOneEq_add h3 (Q.modOneEq_of_equiv (Q.equiv_refl halfQ))
        have h5 : Q.ModOneEq (Q.add (Q.ofInt 0) halfQ) halfQ := Q.modOneEq_of_equiv (by decide)
        exact Q.modOneEq_trans h1 (Q.modOneEq_trans h2 (Q.modOneEq_trans h4 h5))
      exact sigma_asymmetric_carry_exclusion (d'' + 1) (Nat.succ_pos d'')
        (lowChild st yx) (lowChild st yz) (highChild st yy)
        hvcX hvcZ hvcY hz' hh'
        (Or.inl ⟨Q.equiv_refl _, Q.equiv_refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩)
        (fun i => X i.succ) (fun i => Z i.succ) Y'
        ⟨fun i => WX i.succ, hwx_sub⟩ ⟨fun i => WZ i.succ, hwz_sub⟩ ⟨fun i => WY i.succ, hwy_sub⟩
        hsum'

-- ============================================================================
-- SECTION 4: LEMMA 3 (ODD-GRID HEIGHT POTENTIAL) & BASE-2M NoThreeAP TRANSFER
-- ============================================================================

private theorem onGrid_of_modOneEq {M : Nat} {a b : Q} (_hM : 0 < M)
    (h : Q.ModOneEq a b) (ha : Q.OnGrid M a) : Q.OnGrid M b := by
  rcases h with ⟨k1, hk1⟩
  rcases ha with ⟨k2, hk2⟩
  refine ⟨k2 - k1 * (M : Int), ?_⟩
  unfold Q.equiv Q.sub Q.add Q.neg Q.ofInt at hk1
  simp only [Int.ofNat_one, Int.mul_one, Int.natCast_mul] at hk1
  have had := Q.den_pos_int a
  have hm : (b.num * (M : Int) - (k2 - k1 * (M : Int)) * (b.den : Int)) * (a.den : Int) = 0 := by
    have e1 : (a.num * (b.den : Int) + -b.num * (a.den : Int)) * (M : Int) = k1 * ((a.den : Int) * (b.den : Int)) * (M : Int) := by rw [hk1]
    have e2 : a.num * (M : Int) * (b.den : Int) = k2 * (a.den : Int) * (b.den : Int) := by rw [hk2]
    grind
  have := Int.mul_eq_zero.mp hm
  omega

private theorem onGrid_mul_int (c : Int) {M : Nat} {a : Q} (ha : Q.OnGrid M a) :
    Q.OnGrid M (Q.mul (Q.ofInt c) a) := by
  rcases ha with ⟨k, hk⟩
  refine ⟨c * k, ?_⟩
  unfold Q.mul Q.ofInt
  simp only [Int.natCast_mul, Int.ofNat_one, Int.one_mul]
  have e : c * (a.num * (M : Int)) = c * (k * (a.den : Int)) := by rw [hk]
  grind

private theorem odd_modOneEq_of_double {m : Nat} {a b : Q}
    (hgrid : Q.OnGrid (2 * m + 1) (Q.sub a b))
    (h2 : Q.ModOneEq (Q.mul (Q.ofInt 2) a) (Q.mul (Q.ofInt 2) b)) :
    Q.ModOneEq a b := by
  rcases hgrid with ⟨k, hk⟩
  rcases h2 with ⟨j, hj⟩
  -- 2 * (a - b) = j (integer) and (a - b) = k / (2m + 1), so 2*k = j*(2m + 1) => (2m+1) | k!
  have h2k : 2 * k = j * ((2 * m + 1 : Nat) : Int) := by
    simp only [Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, Q.ofInt, Int.natCast_mul, Int.ofNat_one, Int.mul_one, Int.one_mul] at hj hk
    have ha := Q.den_pos_int a
    have hb := Q.den_pos_int b
    have hm : (2 * k - j * ((2 * m + 1 : Nat) : Int)) * ((a.den : Int) * (b.den : Int)) = 0 := by
      have e1 : 2 * ((a.num * (b.den : Int) + -b.num * (a.den : Int)) * ((2 * m + 1 : Nat) : Int)) =
                2 * (k * ((a.den : Int) * (b.den : Int))) := by rw [hk]
      have e2 : (2 * a.num * (b.den : Int) + -(2 * b.num) * (a.den : Int)) * ((2 * m + 1 : Nat) : Int) =
                j * ((a.den : Int) * (b.den : Int)) * ((2 * m + 1 : Nat) : Int) := by rw [hj]
      grind
    have hpos : (0 : Int) < (a.den : Int) * (b.den : Int) := Int.mul_pos ha hb
    have := Int.mul_eq_zero.mp hm
    omega
  have h2k' : 2 * k = 2 * (j * (m : Int)) + j := by
    simp only [Int.natCast_add, Int.natCast_mul] at h2k; grind
  have hj_even : j % 2 = 0 := by omega
  let q := j / 2
  have hq2 : j = 2 * q := by omega
  have hkq : k = q * ((2 * m + 1 : Nat) : Int) := by
    simp only [Int.natCast_add, Int.natCast_mul] at h2k ⊢; grind
  refine ⟨q, ?_⟩
  unfold Q.equiv Q.ofInt
  simp only [Int.ofNat_one, Int.mul_one]
  have hm : ((Q.sub a b).num - q * ((Q.sub a b).den : Int)) * ((2 * m + 1 : Nat) : Int) = 0 := by
    rw [hkq] at hk; grind
  have hMpos : (0 : Int) < ((2 * m + 1 : Nat) : Int) := by omega
  have := Int.mul_eq_zero.mp hm
  omega

private theorem witness_coords_bounds :
    ∀ (d : Nat) (st : TowerState) (P W : Fin d → Q),
      ValidState st → TowerWitness d st P W →
      ∀ i : Fin d, Q.lt (Q.mkPos (-1) 100 Q.pos_100) (W i) ∧ Q.lt (W i) (Q.ofInt 1)
  | 0, _, _, _, _, hw, i => Fin.elim0 i
  | 1, st, P, W, _, hw, i => by
    cases hw with
    | base _ _ _ w hlo hhi _ heq =>
      have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      rw [hi0]
      exact ⟨Q.lt_of_equiv_right (Q.equiv_symm heq) (Q.lt_trans (by decide) hlo),
             Q.lt_of_equiv_left (Q.equiv_symm heq) (Q.lt_trans hhi (by decide))⟩
  | d + 2, st, P, W, hst, hw, i => by
    cases hw with
    | stepLow _ _ _ _ w hlo hhi hbr _ heq hsub =>
      have inv := tower_domain_invariance st w hst hlo hhi
      by_cases hi0 : i.val = 0
      · have h0 : i = ⟨0, Nat.zero_lt_succ (d + 1)⟩ := Fin.ext hi0
        rw [h0]
        exact ⟨Q.lt_of_equiv_right (Q.equiv_symm heq) inv.1,
               Q.lt_of_equiv_left (Q.equiv_symm heq) inv.2.1⟩
      · let j : Fin (d + 1) := ⟨i.val - 1, by omega⟩
        have hj : i = j.succ := Fin.ext (by simp [j, Fin.succ]; omega)
        rw [hj]
        exact witness_coords_bounds (d + 1) _ _ _ (inv.2.2.2.1 hbr) hsub j
    | stepHigh _ _ _ _ P' w hlo hhi hbr _ heq _ hsub =>
      have inv := tower_domain_invariance st w hst hlo hhi
      by_cases hi0 : i.val = 0
      · have h0 : i = ⟨0, Nat.zero_lt_succ (d + 1)⟩ := Fin.ext hi0
        rw [h0]
        exact ⟨Q.lt_of_equiv_right (Q.equiv_symm heq) inv.1,
               Q.lt_of_equiv_left (Q.equiv_symm heq) inv.2.1⟩
      · let j : Fin (d + 1) := ⟨i.val - 1, by omega⟩
        have hj : i = j.succ := Fin.ext (by simp [j, Fin.succ]; omega)
        rw [hj]
        exact witness_coords_bounds (d + 1) _ _ _ (inv.2.2.2.2 hbr) hsub j

private theorem heightPotential_bounds :
    ∀ {d : Nat} (rho : Q) (W : Fin d → Q),
      Q.le (Q.ofInt 0) rho → Q.le rho (Q.mkPos 1 10 Q.pos_10) →
      (∀ i : Fin d, Q.lt (Q.ofInt (-1)) (W i) ∧ Q.lt (W i) (Q.ofInt 1)) →
      Q.le (Q.ofInt 0) (heightPotential rho W) ∧
      Q.le (heightPotential rho W) (Q.mkPos 10 9 Q.pos_9)
  | 0, _, _, _, _, _ => by unfold heightPotential; exact ⟨Q.le_refl _, by decide⟩
  | d + 1, rho, W, hrho0, hrho10, hW => by
    have ⟨ih0, ihub⟩ := heightPotential_bounds rho (fun i => W i.succ) hrho0 hrho10 (fun i => hW i.succ)
    have hw0 := hW ⟨0, Nat.zero_lt_succ d⟩
    have hsq_nn : Q.le (Q.ofInt 0) (Q.mul (W ⟨0, Nat.zero_lt_succ d⟩) (W ⟨0, Nat.zero_lt_succ d⟩)) := Q.sq_nonneg _
    have hsq_le1 : Q.le (Q.mul (W ⟨0, Nat.zero_lt_succ d⟩) (W ⟨0, Nat.zero_lt_succ d⟩)) (Q.ofInt 1) := by
      have ⟨hl, hr⟩ := hw0
      unfold Q.lt Q.ofInt at hl hr
      unfold Q.le Q.mul Q.ofInt
      simp only [Int.natCast_mul, Int.ofNat_one, Int.mul_one] at hl hr ⊢
      have hd := Q.den_pos_int (W ⟨0, Nat.zero_lt_succ d⟩)
      have h1 : 0 < (W ⟨0, Nat.zero_lt_succ d⟩).den - (W ⟨0, Nat.zero_lt_succ d⟩).num := by omega
      have h2 : 0 < (W ⟨0, Nat.zero_lt_succ d⟩).den + (W ⟨0, Nat.zero_lt_succ d⟩).num := by omega
      have hp := Int.mul_pos h1 h2
      grind
    unfold heightPotential
    constructor
    · have hm := Q.mul_nonneg hrho0 ih0
      have h0 : Q.equiv (Q.add (Q.ofInt 0) (Q.ofInt 0)) (Q.ofInt 0) := by decide
      exact Q.le_of_equiv_left h0 (Q.add_le_add hsq_nn hm)
    · have hm1 := Q.mul_le_mul_of_nonneg_left ihub hrho0
      have hm2 := Q.mul_le_mul_of_nonneg_right hrho10 (by decide : Q.le (Q.ofInt 0) (Q.mkPos 10 9 Q.pos_9))
      have hle9 : Q.le (Q.mul rho (heightPotential rho (fun i => W i.succ))) (Q.mkPos 1 9 Q.pos_9) :=
        Q.le_trans hm1 (Q.le_of_equiv_right (by decide : Q.equiv (Q.mul (Q.mkPos 1 10 Q.pos_10) (Q.mkPos 10 9 Q.pos_9)) (Q.mkPos 1 9 Q.pos_9)) hm2)
      have h109 : Q.equiv (Q.add (Q.ofInt 1) (Q.mkPos 1 9 Q.pos_9)) (Q.mkPos 10 9 Q.pos_9) := by decide
      exact Q.le_of_equiv_right h109 (Q.add_le_add hsq_le1 hle9)

private theorem pot_tail_gt_neg_gap {d m : Nat} (hm : 1 ≤ m)
    {WX WY WZ : Fin d → Q}
    (hX : ∀ i : Fin d, Q.lt (Q.ofInt (-1)) (WX i) ∧ Q.lt (WX i) (Q.ofInt 1))
    (hY : ∀ i : Fin d, Q.lt (Q.ofInt (-1)) (WY i) ∧ Q.lt (WY i) (Q.ofInt 1))
    (hZ : ∀ i : Fin d, Q.lt (Q.ofInt (-1)) (WZ i) ∧ Q.lt (WZ i) (Q.ofInt 1)) :
    let M := 2 * m + 1
    let rho : Q := ⟨1, 5 * (M * M), Nat.mul_pos Q.pos_5 (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩
    let gap : Q := ⟨1, 2 * (M * M), Nat.mul_pos Q.pos_2 (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩
    Q.lt (Q.neg gap)
         (Q.mul rho (Q.sub (Q.add (heightPotential rho WX) (heightPotential rho WZ))
                           (Q.mul (Q.ofInt 2) (heightPotential rho WY)))) := by
  intro M rho gap
  have hM3 : 3 ≤ M := by omega
  have hM2 : 9 ≤ M * M := Nat.mul_le_mul hM3 hM3
  have hrho0 : Q.le (Q.ofInt 0) rho := by unfold Q.le rho Q.ofInt; simp
  have hrho10 : Q.le rho (Q.mkPos 1 10 Q.pos_10) := by
    unfold Q.le rho Q.mkPos; dsimp only; omega
  have ⟨hx0, _⟩ := heightPotential_bounds rho WX hrho0 hrho10 hX
  have ⟨_, hyub⟩ := heightPotential_bounds rho WY hrho0 hrho10 hY
  have ⟨hz0, _⟩ := heightPotential_bounds rho WZ hrho0 hrho10 hZ
  have hsum0 : Q.le (Q.ofInt 0) (Q.add (heightPotential rho WX) (heightPotential rho WZ)) :=
    Q.le_of_equiv_left (by decide : Q.equiv (Q.add (Q.ofInt 0) (Q.ofInt 0)) (Q.ofInt 0)) (Q.add_le_add hx0 hz0)
  have h2y : Q.le (Q.mul (Q.ofInt 2) (heightPotential rho WY)) (Q.mkPos 20 9 Q.pos_9) :=
    Q.le_of_equiv_right (by decide : Q.equiv (Q.mul (Q.ofInt 2) (Q.mkPos 10 9 Q.pos_9)) (Q.mkPos 20 9 Q.pos_9))
      (Q.mul_le_mul_of_nonneg_left hyub (by decide : Q.le (Q.ofInt 0) (Q.ofInt 2)))
  have hdiff : Q.le (Q.mkPos (-20) 9 Q.pos_9)
                    (Q.sub (Q.add (heightPotential rho WX) (heightPotential rho WZ))
                           (Q.mul (Q.ofInt 2) (heightPotential rho WY))) :=
    Q.le_of_equiv_left (by decide : Q.equiv (Q.sub (Q.ofInt 0) (Q.mkPos 20 9 Q.pos_9)) (Q.mkPos (-20) 9 Q.pos_9))
      (Q.sub_le_sub hsum0 h2y)
  have hmul := Q.mul_le_mul_of_nonneg_left hdiff hrho0
  have hstrict : Q.lt (Q.neg gap) (Q.mul rho (Q.mkPos (-20) 9 Q.pos_9)) := by
    unfold Q.lt Q.neg Q.mul gap rho Q.mkPos
    simp only [Int.natCast_mul]
    have hM2pos : (0 : Int) < ((M * M : Nat) : Int) := by omega
    grind
  exact Q.lt_of_lt_of_le hstrict hmul

-- State equivalence (transport TowerWitness across Q.equiv state representatives)
private def StateEquiv (s1 s2 : TowerState) : Prop :=
  Q.equiv s1.x s2.x ∧ Q.equiv s1.t s2.t ∧ s1.sig = s2.sig ∧ Q.equiv s1.h s2.h

private theorem minQ_equiv_congr {a a' b b' : Q} (h1 : Q.equiv a a') (h2 : Q.equiv b b') :
    Q.equiv (Q.minQ a b) (Q.minQ a' b') := by
  rcases Q.le_total a b with hab | hba
  · have hab' : Q.le a' b' := Q.le_of_equiv_left h1 (Q.le_of_equiv_right h2 hab)
    exact Q.equiv_trans (Q.minQ_eq_left hab) (Q.equiv_trans h1 (Q.equiv_symm (Q.minQ_eq_left hab')))
  · have hba' : Q.le b' a' := Q.le_of_equiv_left h2 (Q.le_of_equiv_right h1 hba)
    exact Q.equiv_trans (Q.minQ_eq_right hba) (Q.equiv_trans h2 (Q.equiv_symm (Q.minQ_eq_right hba')))

private theorem maxQ_equiv_congr {a a' b b' : Q} (h1 : Q.equiv a a') (h2 : Q.equiv b b') :
    Q.equiv (Q.maxQ a b) (Q.maxQ a' b') := by
  rcases Q.le_total a b with hab | hba
  · have hab' : Q.le a' b' := Q.le_of_equiv_left h1 (Q.le_of_equiv_right h2 hab)
    exact Q.equiv_trans (Q.maxQ_eq_right hab) (Q.equiv_trans h2 (Q.equiv_symm (Q.maxQ_eq_right hab')))
  · have hba' : Q.le b' a' := Q.le_of_equiv_left h2 (Q.le_of_equiv_right h1 hba)
    exact Q.equiv_trans (Q.maxQ_eq_left hba) (Q.equiv_trans h1 (Q.equiv_symm (Q.maxQ_eq_left hba')))

private theorem deltaOf_congr {t1 t2 : Q} (h : Q.equiv t1 t2) : Q.equiv (deltaOf t1) (deltaOf t2) :=
  Q.mul_equiv_congr (Q.equiv_refl _) (Q.sub_equiv_congr (Q.equiv_refl _) (Q.mul_equiv_congr h (Q.equiv_refl _)))

private theorem bOf_congr {t1 t2 : Q} (h : Q.equiv t1 t2) : Q.equiv (bOf t1) (bOf t2) :=
  Q.sub_equiv_congr
    (Q.mul_equiv_congr (Q.equiv_refl _) (Q.sub_equiv_congr (Q.equiv_refl _) (Q.mul_equiv_congr (Q.equiv_refl _) h)))
    (Q.mul_equiv_congr (Q.equiv_refl _) (deltaOf_congr h))

private theorem uOf_congr {s1 s2 : TowerState} (hs : StateEquiv s1 s2) : Q.equiv (uOf s1) (uOf s2) := by
  rcases hs with ⟨hx, ht, hsig, _⟩
  unfold uOf
  by_cases hz1 : s1.t.num = 0
  · have hz2 : s2.t.num = 0 := (Q.equiv_zero_iff s2.t).mp (Q.equiv_trans (Q.equiv_symm ht) ((Q.equiv_zero_iff s1.t).mpr hz1))
    simp only [hz1, hz2, beq_self_eq_true, ↓reduceIte]
    exact Q.mul_equiv_congr (Q.equiv_refl _) hx
  · have hz2 : s2.t.num ≠ 0 := fun h => hz1 ((Q.equiv_zero_iff s1.t).mp (Q.equiv_trans ht ((Q.equiv_zero_iff s2.t).mpr h)))
    have hb1 : (s1.t.num == 0) = false := beq_false_of_ne hz1
    have hb2 : (s2.t.num == 0) = false := beq_false_of_ne hz2
    simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, hsig]
    exact Q.sub_equiv_congr
      (Q.mul_equiv_congr (Q.mul_equiv_congr (Q.equiv_refl _) (Q.sub_equiv_congr (bOf_congr ht) (Q.equiv_refl _))) hx)
      (Q.mul_equiv_congr (Q.equiv_refl _) (deltaOf_congr ht))

private theorem qShOf_congr {s1 s2 : TowerState} (hs : StateEquiv s1 s2) : Q.equiv (qShOf s1) (qShOf s2) := by
  rcases hs with ⟨_, ht, hsig, _⟩
  unfold qShOf
  by_cases hz1 : s1.t.num = 0
  · have hz2 : s2.t.num = 0 := (Q.equiv_zero_iff s2.t).mp (Q.equiv_trans (Q.equiv_symm ht) ((Q.equiv_zero_iff s1.t).mpr hz1))
    simp only [hz1, hz2, beq_self_eq_true, ↓reduceIte]
    exact Q.equiv_refl _
  · have hz2 : s2.t.num ≠ 0 := fun h => hz1 ((Q.equiv_zero_iff s1.t).mp (Q.equiv_trans ht ((Q.equiv_zero_iff s2.t).mpr h)))
    have hb1 : (s1.t.num == 0) = false := beq_false_of_ne hz1
    have hb2 : (s2.t.num == 0) = false := beq_false_of_ne hz2
    simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, hsig]
    exact Q.mul_equiv_congr (Q.equiv_refl _) (Q.mul_equiv_congr (Q.equiv_refl _) (Q.mul_equiv_congr (Q.equiv_refl _) ht))

private theorem vOf_congr {s1 s2 : TowerState} (hs : StateEquiv s1 s2) : Q.equiv (vOf s1) (vOf s2) :=
  Q.add_equiv_congr (Q.mul_equiv_congr (Q.equiv_refl _) (uOf_congr hs)) (Q.mul_equiv_congr (Q.equiv_refl _) hs.1)

private theorem pOf_congr {s1 s2 : TowerState} (hs : StateEquiv s1 s2) : Q.equiv (pOf s1) (pOf s2) :=
  maxQ_equiv_congr
    (Q.mul_equiv_congr (Q.equiv_refl _) hs.2.2.2)
    (minQ_equiv_congr
      (Q.sub_equiv_congr (uOf_congr hs) (Q.equiv_refl _))
      (Q.mul_equiv_congr (Q.equiv_refl _) (Q.sub_equiv_congr (Q.equiv_refl _) (Q.mul_equiv_congr (Q.equiv_refl _) hs.1))))

private theorem tNextOf_congr {s1 s2 : TowerState} (hs : StateEquiv s1 s2) : Q.equiv (tNextOf s1) (tNextOf s2) :=
  maxQ_equiv_congr (Q.equiv_refl _) (minQ_equiv_congr (Q.equiv_refl _) (Q.sub_equiv_congr (vOf_congr hs) (Q.equiv_refl _)))

private theorem lowChild_h_congr {x1 x2 t1 t2 : Q}
    (hx : Q.equiv x1 x2) (ht : Q.equiv t1 t2) :
    Q.equiv (if t1.num == 0 then Q.mul (Q.neg kapParam) x1 else Q.ofInt 0)
            (if t2.num == 0 then Q.mul (Q.neg kapParam) x2 else Q.ofInt 0) := by
  by_cases hz1 : t1.num = 0
  · have hz2 : t2.num = 0 := (Q.equiv_zero_iff _).mp (Q.equiv_trans (Q.equiv_symm ht) ((Q.equiv_zero_iff _).mpr hz1))
    simp only [hz1, hz2, beq_self_eq_true, ↓reduceIte]
    exact Q.mul_equiv_congr (Q.equiv_refl _) hx
  · have hz2 : t2.num ≠ 0 := fun h => hz1 ((Q.equiv_zero_iff _).mp (Q.equiv_trans ht ((Q.equiv_zero_iff _).mpr h)))
    have hb1 : (t1.num == 0) = false := beq_false_of_ne hz1
    have hb2 : (t2.num == 0) = false := beq_false_of_ne hz2
    simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]
    exact Q.equiv_refl _

private theorem highChild_h_congr {x1 x2 t1 t2 : Q}
    (hx : Q.equiv x1 x2) (ht : Q.equiv t1 t2) :
    Q.equiv (if t1.num == 0 then Q.mul (Q.ofInt 2) (Q.mul kapParam x1) else Q.ofInt 0)
            (if t2.num == 0 then Q.mul (Q.ofInt 2) (Q.mul kapParam x2) else Q.ofInt 0) := by
  by_cases hz1 : t1.num = 0
  · have hz2 : t2.num = 0 := (Q.equiv_zero_iff _).mp (Q.equiv_trans (Q.equiv_symm ht) ((Q.equiv_zero_iff _).mpr hz1))
    simp only [hz1, hz2, beq_self_eq_true, ↓reduceIte]
    exact Q.mul_equiv_congr (Q.equiv_refl _) (Q.mul_equiv_congr (Q.equiv_refl _) hx)
  · have hz2 : t2.num ≠ 0 := fun h => hz1 ((Q.equiv_zero_iff _).mp (Q.equiv_trans ht ((Q.equiv_zero_iff _).mpr h)))
    have hb1 : (t1.num == 0) = false := beq_false_of_ne hz1
    have hb2 : (t2.num == 0) = false := beq_false_of_ne hz2
    simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]
    exact Q.equiv_refl _

private theorem lowChildWith_congr {s1 s2 : TowerState} {y1 y2 t1 t2 : Q}
    (hs : StateEquiv s1 s2) (hy : Q.equiv y1 y2) (ht : Q.equiv t1 t2) :
    StateEquiv (lowChildWith s1 y1 t1) (lowChildWith s2 y2 t2) :=
  ⟨Q.sub_equiv_congr
     (Q.sub_equiv_congr (Q.add_equiv_congr (Q.mul_equiv_congr (Q.equiv_refl _) hs.1) (Q.mul_equiv_congr (Q.equiv_refl _) hy)) (Q.equiv_refl _))
     ht,
   ht, rfl, lowChild_h_congr hs.1 ht⟩

private theorem highChildWith_congr {s1 s2 : TowerState} {y1 y2 t1 t2 : Q}
    (hs : StateEquiv s1 s2) (hy : Q.equiv y1 y2) (ht : Q.equiv t1 t2) :
    StateEquiv (highChildWith s1 y1 t1) (highChildWith s2 y2 t2) :=
  ⟨Q.add_equiv_congr
     (Q.sub_equiv_congr
       (Q.add_equiv_congr (Q.mul_equiv_congr (Q.equiv_refl _) (Q.mul_equiv_congr (Q.equiv_refl _) hs.1)) (Q.equiv_refl _))
       (Q.mul_equiv_congr (Q.equiv_refl _) hy))
     (Q.mul_equiv_congr (Q.equiv_refl _) ht),
   ht, rfl, highChild_h_congr hs.1 ht⟩

private theorem lowChild_congr {s1 s2 : TowerState} {y1 y2 : Q}
    (hs : StateEquiv s1 s2) (hy : Q.equiv y1 y2) : StateEquiv (lowChild s1 y1) (lowChild s2 y2) :=
  lowChildWith_congr hs hy (tNextOf_congr hs)

private theorem highChild_congr {s1 s2 : TowerState} {y1 y2 : Q}
    (hs : StateEquiv s1 s2) (hy : Q.equiv y1 y2) : StateEquiv (highChild s1 y1) (highChild s2 y2) :=
  highChildWith_congr hs hy (tNextOf_congr hs)

private theorem towerWitness_congr_state :
    ∀ {d : Nat} {s1 s2 : TowerState} {P W : Fin d → Q},
      StateEquiv s1 s2 → TowerWitness d s1 P W → TowerWitness d s2 P W
  | 0, _, _, _, _, _, hw => nomatch hw
  | 1, _, s2, P, W, _, hw => by
    cases hw with
    | base _ _ _ w h1 h2 h3 h4 => exact .base s2 P W w h1 h2 h3 h4
  | d + 2, s1, s2, P, W, hs, hw => by
    have hq := qShOf_congr hs
    have hp := pOf_congr hs
    have hu := uOf_congr hs
    cases hw with
    | stepLow _ _ _ _ w hlo hhi hbr hm heq hsub =>
      have hy : Q.equiv (Q.sub w (qShOf s1)) (Q.sub w (qShOf s2)) := Q.sub_equiv_congr (Q.equiv_refl w) hq
      have hlo' : Q.lt (pOf s2) (Q.sub w (qShOf s2)) := Q.lt_of_equiv_left hp (Q.lt_of_equiv_right hy hlo)
      have hmin_eq := minQ_equiv_congr (Q.add_equiv_congr (Q.equiv_refl threeQuartersQ) hp) (Q.add_equiv_congr (Q.equiv_refl halfQ) hu)
      have hhi' := Q.lt_of_equiv_left hy (Q.lt_of_equiv_right hmin_eq hhi)
      have hbr' := Q.lt_of_equiv_left hy (Q.lt_of_equiv_right (Q.add_equiv_congr (Q.equiv_refl halfQ) hp) hbr)
      exact .stepLow d s2 P W w hlo' hhi' hbr' hm heq
        (towerWitness_congr_state (lowChild_congr hs hy) hsub)
    | stepHigh _ _ _ _ P' w hlo hhi hbr hm heq hm' hsub =>
      have hy : Q.equiv (Q.sub w (qShOf s1)) (Q.sub w (qShOf s2)) := Q.sub_equiv_congr (Q.equiv_refl w) hq
      have hlo' : Q.lt (pOf s2) (Q.sub w (qShOf s2)) := Q.lt_of_equiv_left hp (Q.lt_of_equiv_right hy hlo)
      have hmin_eq := minQ_equiv_congr (Q.add_equiv_congr (Q.equiv_refl threeQuartersQ) hp) (Q.add_equiv_congr (Q.equiv_refl halfQ) hu)
      have hhi' := Q.lt_of_equiv_left hy (Q.lt_of_equiv_right hmin_eq hhi)
      have hbr' := Q.lt_of_equiv_left (Q.add_equiv_congr (Q.equiv_refl halfQ) hp) (Q.lt_of_equiv_right hy hbr)
      exact .stepHigh d s2 P W P' w hlo' hhi' hbr' hm heq hm'
        (towerWitness_congr_state (highChild_congr hs hy) hsub)

private theorem equiv_of_mul_pos_left {r a b : Q} (hr : Q.lt (Q.ofInt 0) r)
    (h : Q.equiv (Q.mul r a) (Q.mul r b)) : Q.equiv a b := by
  unfold Q.lt Q.ofInt at hr
  unfold Q.equiv Q.mul at h; unfold Q.equiv
  simp only [Int.natCast_mul, Int.ofNat_one, Int.zero_mul, Int.mul_one] at hr h
  have hrd := Q.den_pos_int r
  have hpos : (0 : Int) < r.num * (r.den : Int) := Int.mul_pos hr hrd
  have hm : (a.num * (b.den : Int) - b.num * (a.den : Int)) * (r.num * (r.den : Int)) = 0 := by grind
  have := Int.mul_eq_zero.mp hm
  omega

private theorem hp_aux (m : Nat) (hm : 1 ≤ m) :
    ∀ (d : Nat) (st : TowerState) (X Y Z WX WY WZ : Fin d → Q),
      ValidState st →
      TowerWitness d st X WX → TowerWitness d st Y WY → TowerWitness d st Z WZ →
      (∀ i : Fin d, Q.OnGrid (2 * m + 1) (Q.sub (X i) (Z i))) →
      (∀ i : Fin d, Q.OnGrid (2 * m + 1) (Q.sub (X i) (Y i))) →
      (∀ i : Fin d, Q.ModOneEq (Q.add (X i) (Z i)) (Q.mul (Q.ofInt 2) (Y i))) →
      (let rho : Q := ⟨1, 5 * ((2 * m + 1) * (2 * m + 1)),
         Nat.mul_pos Q.pos_5 (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩
       Q.equiv (Q.add (heightPotential rho WX) (heightPotential rho WZ))
               (Q.mul (Q.ofInt 2) (heightPotential rho WY))) →
      ∀ i : Fin d, Q.ModOneEq (X i) (Z i)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, i => Fin.elim0 i
  | 1, st, X, Y, Z, WX, WY, WZ, _, hX, hY, hZ, _, _, hap, hpot, i => by
    cases hX with
    | base _ _ _ wx hlox hhix hmx hwx =>
      cases hY with
      | base _ _ _ wy hloy hhiy hmy hwy =>
        cases hZ with
        | base _ _ _ wz hloz hhiz hmz hwz =>
          have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
          rw [hi0]
          -- Show wx + wz = 2*wy (since both in (1/3, 1) => diff in (-2/3, 2/3))
          have hmodW : Q.ModOneEq (Q.add wx wz) (Q.mul (Q.ofInt 2) wy) :=
            Q.modOneEq_trans (Q.modOneEq_symm (Q.modOneEq_add hmx hmz))
              (Q.modOneEq_trans (hap ⟨0, Nat.zero_lt_one⟩) (Q.modOneEq_mul_int 2 hmy))
          rcases hmodW with ⟨k, hk⟩
          have hloD : Q.lt (Q.ofInt (-1)) (Q.sub (Q.add wx wz) (Q.mul (Q.ofInt 2) wy)) := by
            have h1 : Q.lt thirdQ (Q.add wx wz) :=
              Q.lt_of_equiv_left (by decide : Q.equiv (Q.add sixthQ sixthQ) thirdQ) (Q.add_lt_add hlox hloz)
            have h2 : Q.lt (Q.mul (Q.ofInt 2) wy) (Q.ofInt 1) :=
              Q.lt_of_equiv_right (by decide : Q.equiv (Q.mul (Q.ofInt 2) halfQ) (Q.ofInt 1))
                (Q.mul_lt_mul_of_pos_left hhiy (by decide))
            have h3 := Q.sub_lt_sub_of_lt_of_le h1 (Q.le_of_lt h2)
            exact Q.lt_trans (by decide : Q.lt (Q.ofInt (-1)) (Q.sub thirdQ (Q.ofInt 1))) h3
          have hhiD : Q.lt (Q.sub (Q.add wx wz) (Q.mul (Q.ofInt 2) wy)) (Q.ofInt 1) := by
            have h1 : Q.lt (Q.add wx wz) (Q.ofInt 1) :=
              Q.lt_of_equiv_right (by decide : Q.equiv (Q.add halfQ halfQ) (Q.ofInt 1)) (Q.add_lt_add hhix hhiz)
            have h2 : Q.lt thirdQ (Q.mul (Q.ofInt 2) wy) :=
              Q.lt_of_equiv_left (by decide : Q.equiv (Q.mul (Q.ofInt 2) sixthQ) thirdQ)
                (Q.mul_lt_mul_of_pos_left hloy (by decide))
            have h3 := Q.sub_lt_sub_of_lt_of_le h1 (Q.le_of_lt h2)
            exact Q.lt_trans h3 (by decide : Q.lt (Q.sub (Q.ofInt 1) thirdQ) (Q.ofInt 1))
          have hk0 : k = 0 := by
            have hgt := Q.modOneEq_int_gt_of_gt hk hloD
            have hlt := Q.modOneEq_int_lt_of_lt hk hhiD
            omega
          rw [hk0] at hk
          have hlin : Q.equiv (Q.add wx wz) (Q.mul (Q.ofInt 2) wy) := by
            simp only [Q.equiv, Q.sub, Q.add, Q.neg, Q.ofInt, Int.ofNat_one, Int.zero_mul, Int.mul_one, Int.neg_mul] at hk ⊢; omega
          -- From hpot: wx^2 + wz^2 = 2*wy^2
          let rho : Q := ⟨1, 5 * ((2 * m + 1) * (2 * m + 1)),
            Nat.mul_pos Q.pos_5 (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩
          have hpot' : Q.equiv (Q.add (heightPotential rho WX) (heightPotential rho WZ))
                               (Q.mul (Q.ofInt 2) (heightPotential rho WY)) := hpot
          unfold heightPotential at hpot'
          have hsq : Q.equiv (Q.add (Q.mul wx wx) (Q.mul wz wz)) (Q.mul (Q.ofInt 2) (Q.mul wy wy)) := by
            have hz0 : Q.equiv (Q.mul rho (Q.ofInt 0)) (Q.ofInt 0) := by unfold Q.equiv Q.mul Q.ofInt; simp
            have hx0 : Q.equiv (Q.add (Q.mul (WX ⟨0, Nat.zero_lt_one⟩) (WX ⟨0, Nat.zero_lt_one⟩)) (Q.mul rho (Q.ofInt 0))) (Q.mul wx wx) :=
              Q.equiv_trans (Q.add_equiv_congr (Q.mul_equiv_congr hwx hwx) hz0) (by unfold Q.equiv Q.add Q.ofInt; simp)
            have hy0 : Q.equiv (Q.add (Q.mul (WY ⟨0, Nat.zero_lt_one⟩) (WY ⟨0, Nat.zero_lt_one⟩)) (Q.mul rho (Q.ofInt 0))) (Q.mul wy wy) :=
              Q.equiv_trans (Q.add_equiv_congr (Q.mul_equiv_congr hwy hwy) hz0) (by unfold Q.equiv Q.add Q.ofInt; simp)
            have hz0' : Q.equiv (Q.add (Q.mul (WZ ⟨0, Nat.zero_lt_one⟩) (WZ ⟨0, Nat.zero_lt_one⟩)) (Q.mul rho (Q.ofInt 0))) (Q.mul wz wz) :=
              Q.equiv_trans (Q.add_equiv_congr (Q.mul_equiv_congr hwz hwz) hz0) (by unfold Q.equiv Q.add Q.ofInt; simp)
            exact Q.equiv_trans (Q.equiv_symm (Q.add_equiv_congr hx0 hz0'))
              (Q.equiv_trans hpot' (Q.mul_equiv_congr (Q.equiv_refl _) hy0))
          -- Hence (wx - wz)^2 = 0 => wx = wz!
          have hwxz : Q.equiv wx wz := by
            simp only [Q.equiv, Q.add, Q.mul, Q.ofInt, Int.natCast_mul, Int.ofNat_one, Int.one_mul] at hlin hsq ⊢
            have hy_d := Q.den_pos_int wy
            have hm : (wx.num * (wz.den : Int) - wz.num * (wx.den : Int)) ^ 2 * ((wy.den : Int) ^ 2) = 0 := by
              have e1 : (wx.num * (wz.den : Int) + wz.num * (wx.den : Int)) ^ 2 * ((wy.den : Int) ^ 2) =
                        (2 * wy.num * ((wx.den : Int) * (wz.den : Int))) ^ 2 := by
                have := congrArg (fun t => t * t) hlin; grind
              have e2 : 2 * ((wx.num * wx.num * ((wz.den : Int) * (wz.den : Int)) +
                              wz.num * wz.num * ((wx.den : Int) * (wx.den : Int))) * ((wy.den : Int) * (wy.den : Int))) =
                        2 * (2 * (wy.num * wy.num) * ((wx.den : Int) * (wx.den : Int) * ((wz.den : Int) * (wz.den : Int)))) := by
                rw [hsq]
              grind
            have h1 := Int.mul_eq_zero.mp hm
            have hy2 : (wy.den : Int) ^ 2 ≠ 0 := by
              have : (0 : Int) < (wy.den : Int) * (wy.den : Int) := Int.mul_pos hy_d hy_d
              grind
            have hsq0 : (wx.num * (wz.den : Int) - wz.num * (wx.den : Int)) *
                        (wx.num * (wz.den : Int) - wz.num * (wx.den : Int)) = 0 := by
              rcases h1 with ha | hb
              · grind
              · exact absurd hb hy2
            have h2 := Int.mul_eq_zero.mp hsq0
            omega
          exact Q.modOneEq_trans hmx (Q.modOneEq_trans (Q.modOneEq_of_equiv hwxz) (Q.modOneEq_symm hmz))
  | d + 2, st, X, Y, Z, WX, WY, WZ, hv, hX, hY, hZ, hgridXZ, hgridXY, hap, hpot, i => by
    let M := 2 * m + 1
    let rho : Q := ⟨1, 5 * (M * M), Nat.mul_pos Q.pos_5 (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩
    let gap : Q := ⟨1, 2 * (M * M), Nat.mul_pos Q.pos_2 (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩
    have extract_step :
        ∀ (P W : Fin (d + 2) → Q),
          TowerWitness (d + 2) st P W →
          ∃ w : Q,
            let y := Q.sub w (qShOf st)
            Q.lt (pOf st) y ∧
            Q.lt y (Q.minQ (Q.add threeQuartersQ (pOf st)) (Q.add halfQ (uOf st))) ∧
            Q.ModOneEq (P ⟨0, Nat.zero_lt_succ (d + 1)⟩) w ∧
            Q.equiv (W ⟨0, Nat.zero_lt_succ (d + 1)⟩) w ∧
            ((Q.lt y (Q.add halfQ (pOf st)) ∧ TowerWitness (d + 1) (lowChild st y) (fun j => P j.succ) (fun j => W j.succ)) ∨
             (Q.lt (Q.add halfQ (pOf st)) y ∧
              ∃ P' : Fin (d + 1) → Q,
                (∀ j, Q.ModOneEq (P' j) (Q.sub halfQ (Q.mul (Q.ofInt 2) (P j.succ)))) ∧
                TowerWitness (d + 1) (highChild st y) P' (fun j => W j.succ))) := by
      intro P W hw
      cases hw with
      | stepLow _ _ _ _ w hlo hhi hbr hm heqw hsub => exact ⟨w, hlo, hhi, hm, heqw, Or.inl ⟨hbr, hsub⟩⟩
      | stepHigh _ _ _ _ P' w hlo hhi hbr hm heqw hm' hsub => exact ⟨w, hlo, hhi, hm, heqw, Or.inr ⟨hbr, P', hm', hsub⟩⟩
    rcases extract_step X WX hX with ⟨wx, hlox, hhix, hmx, hwx, hbrx⟩
    rcases extract_step Y WY hY with ⟨wy, hloy, hhiy, hmy, hwy, hbry⟩
    rcases extract_step Z WZ hZ with ⟨wz, hloz, hhiz, hmz, hwz, hbrz⟩
    let yx := Q.sub wx (qShOf st)
    let yy := Q.sub wy (qShOf st)
    let yz := Q.sub wz (qShOf st)
    let p := pOf st
    -- Coordinate bounds (-1, 1) on tail witnesses:
    have hX_bnd : ∀ j : Fin (d + 1), Q.lt (Q.ofInt (-1)) (WX j.succ) ∧ Q.lt (WX j.succ) (Q.ofInt 1) := by
      intro j
      have hb := witness_coords_bounds (d + 2) st X WX hv hX j.succ
      exact ⟨Q.lt_trans (by decide : Q.lt (Q.ofInt (-1)) (Q.mkPos (-1) 100 Q.pos_100)) hb.1, hb.2⟩
    have hY_bnd : ∀ j : Fin (d + 1), Q.lt (Q.ofInt (-1)) (WY j.succ) ∧ Q.lt (WY j.succ) (Q.ofInt 1) := by
      intro j
      have hb := witness_coords_bounds (d + 2) st Y WY hv hY j.succ
      exact ⟨Q.lt_trans (by decide : Q.lt (Q.ofInt (-1)) (Q.mkPos (-1) 100 Q.pos_100)) hb.1, hb.2⟩
    have hZ_bnd : ∀ j : Fin (d + 1), Q.lt (Q.ofInt (-1)) (WZ j.succ) ∧ Q.lt (WZ j.succ) (Q.ofInt 1) := by
      intro j
      have hb := witness_coords_bounds (d + 2) st Z WZ hv hZ j.succ
      exact ⟨Q.lt_trans (by decide : Q.lt (Q.ofInt (-1)) (Q.mkPos (-1) 100 Q.pos_100)) hb.1, hb.2⟩
    -- Common contradiction closer: if wx^2 + wz^2 - 2*wy^2 >= gap, then hpot is impossible!
    have close_via_gap :
        Q.le gap (Q.sub (Q.add (Q.mul wx wx) (Q.mul wz wz)) (Q.mul (Q.ofInt 2) (Q.mul wy wy))) → False := by
      intro hD0
      have htail : Q.lt (Q.neg gap)
          (Q.mul rho (Q.sub (Q.add (heightPotential rho (fun j => WX j.succ))
                                   (heightPotential rho (fun j => WZ j.succ)))
                            (Q.mul (Q.ofInt 2) (heightPotential rho (fun j => WY j.succ))))) :=
        pot_tail_gt_neg_gap hm hX_bnd hY_bnd hZ_bnd
      have hsum_pos : Q.lt (Q.ofInt 0)
          (Q.add (Q.sub (Q.add (Q.mul wx wx) (Q.mul wz wz)) (Q.mul (Q.ofInt 2) (Q.mul wy wy)))
                 (Q.mul rho (Q.sub (Q.add (heightPotential rho (fun j => WX j.succ))
                                          (heightPotential rho (fun j => WZ j.succ)))
                                   (Q.mul (Q.ofInt 2) (heightPotential rho (fun j => WY j.succ)))))) := by
        have h1 := Q.add_lt_add_of_le_of_lt hD0 htail
        have h0 : Q.equiv (Q.add gap (Q.neg gap)) (Q.ofInt 0) := by
          unfold Q.equiv Q.add Q.neg Q.ofInt; simp only [Int.natCast_mul, Int.ofNat_one]; grind
        exact Q.lt_of_equiv_left h0 h1
      -- Connect sum to heightPotential WX + heightPotential WZ - 2*heightPotential WY = 0
      dsimp only at hpot
      unfold heightPotential at hpot
      have hWX0 := Q.mul_equiv_congr hwx hwx
      have hWY0 := Q.mul_equiv_congr hwy hwy
      have hWZ0 := Q.mul_equiv_congr hwz hwz
      have hsub0 : Q.equiv (Q.sub (Q.add (Q.mul (WX ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WX ⟨0, Nat.zero_lt_succ (d + 1)⟩))
                                         (Q.mul (WZ ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WZ ⟨0, Nat.zero_lt_succ (d + 1)⟩)))
                                  (Q.mul (Q.ofInt 2) (Q.mul (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩))))
                           (Q.sub (Q.add (Q.mul wx wx) (Q.mul wz wz)) (Q.mul (Q.ofInt 2) (Q.mul wy wy))) :=
        Q.sub_equiv_congr (Q.add_equiv_congr hWX0 hWZ0) (Q.mul_equiv_congr (Q.equiv_refl _) hWY0)
      have hsplit : Q.equiv
          (Q.sub (Q.add (Q.add (Q.mul (WX ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WX ⟨0, Nat.zero_lt_succ (d + 1)⟩))
                               (Q.mul rho (heightPotential rho (fun j => WX j.succ))))
                        (Q.add (Q.mul (WZ ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WZ ⟨0, Nat.zero_lt_succ (d + 1)⟩))
                               (Q.mul rho (heightPotential rho (fun j => WZ j.succ)))))
                 (Q.mul (Q.ofInt 2)
                        (Q.add (Q.mul (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩))
                               (Q.mul rho (heightPotential rho (fun j => WY j.succ))))))
          (Q.add (Q.sub (Q.add (Q.mul (WX ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WX ⟨0, Nat.zero_lt_succ (d + 1)⟩))
                               (Q.mul (WZ ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WZ ⟨0, Nat.zero_lt_succ (d + 1)⟩)))
                        (Q.mul (Q.ofInt 2) (Q.mul (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩))))
                 (Q.mul rho (Q.sub (Q.add (heightPotential rho (fun j => WX j.succ))
                                          (heightPotential rho (fun j => WZ j.succ)))
                                   (Q.mul (Q.ofInt 2) (heightPotential rho (fun j => WY j.succ)))))) := by
        simp only [Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, Q.ofInt, Int.natCast_mul]; grind
      have hpot0 : Q.equiv
          (Q.sub (Q.add (Q.add (Q.mul (WX ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WX ⟨0, Nat.zero_lt_succ (d + 1)⟩))
                               (Q.mul rho (heightPotential rho (fun j => WX j.succ))))
                        (Q.add (Q.mul (WZ ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WZ ⟨0, Nat.zero_lt_succ (d + 1)⟩))
                               (Q.mul rho (heightPotential rho (fun j => WZ j.succ)))))
                 (Q.mul (Q.ofInt 2)
                        (Q.add (Q.mul (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩))
                               (Q.mul rho (heightPotential rho (fun j => WY j.succ))))))
          (Q.ofInt 0) := by
        have h1 := Q.sub_equiv_congr hpot (Q.equiv_refl (Q.mul (Q.ofInt 2) (Q.add (Q.mul (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩))
                                                          (Q.mul rho (heightPotential rho (fun j => WY j.succ))))))
        have h2 : Q.equiv (Q.sub (Q.mul (Q.ofInt 2) (Q.add (Q.mul (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩))
                                                          (Q.mul rho (heightPotential rho (fun j => WY j.succ)))))
                                 (Q.mul (Q.ofInt 2) (Q.add (Q.mul (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩))
                                                          (Q.mul rho (heightPotential rho (fun j => WY j.succ)))))) (Q.ofInt 0) := by
          simp only [Q.equiv, Q.sub, Q.add, Q.neg, Q.ofInt, Int.natCast_mul, Int.ofNat_one]; grind
        exact Q.equiv_trans h1 h2
      have hzero : Q.equiv
          (Q.add (Q.sub (Q.add (Q.mul wx wx) (Q.mul wz wz)) (Q.mul (Q.ofInt 2) (Q.mul wy wy)))
                 (Q.mul rho (Q.sub (Q.add (heightPotential rho (fun j => WX j.succ))
                                          (heightPotential rho (fun j => WZ j.succ)))
                                   (Q.mul (Q.ofInt 2) (heightPotential rho (fun j => WY j.succ))))))
          (Q.ofInt 0) :=
        Q.equiv_trans (Q.equiv_symm (Q.add_equiv_congr hsub0 (Q.equiv_refl _)))
          (Q.equiv_trans (Q.equiv_symm hsplit) hpot0)
      have hcontra := Q.lt_of_equiv_right hzero hsum_pos
      unfold Q.lt at hcontra; omega
    -- Compute carry k in (-1, 0, 1) using yx, yy, yz in (p, p + 3/4)
    have hmodW : Q.ModOneEq (Q.add wx wz) (Q.mul (Q.ofInt 2) wy) :=
      Q.modOneEq_trans (Q.modOneEq_symm (Q.modOneEq_add hmx hmz))
        (Q.modOneEq_trans (hap ⟨0, Nat.zero_lt_succ (d + 1)⟩) (Q.modOneEq_mul_int 2 hmy))
    rcases hmodW with ⟨k, hk⟩
    have hwy_eq : Q.equiv (Q.sub (Q.add wx wz) (Q.mul (Q.ofInt 2) wy))
                          (Q.sub (Q.add yx yz) (Q.mul (Q.ofInt 2) yy)) := by
      simp only [yx, yy, yz, Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, Q.ofInt, Int.natCast_mul, Int.ofNat_one]; grind
    have hhix' := Q.lt_of_lt_of_le hhix (Q.minQ_le_left _ _)
    have hhiy' := Q.lt_of_lt_of_le hhiy (Q.minQ_le_left _ _)
    have hhiz' := Q.lt_of_lt_of_le hhiz (Q.minQ_le_left _ _)
    have hk_gt : -2 < k := Q.modOneEq_int_gt_of_gt hk (by
      have h1 := Q.add_lt_add hlox hloz
      have h2 := Q.mul_lt_mul_of_pos_left hhiy' (by decide : Q.lt (Q.ofInt 0) (Q.ofInt 2))
      have h3 := Q.sub_lt_sub_of_lt_of_le h1 (Q.le_of_lt h2)
      have hL : Q.lt (Q.ofInt (-2)) (Q.sub (Q.add p p) (Q.mul (Q.ofInt 2) (Q.add threeQuartersQ p))) := by
        have heq : Q.equiv (Q.sub (Q.add p p) (Q.mul (Q.ofInt 2) (Q.add threeQuartersQ p))) (Q.mkPos (-3) 2 Q.pos_2) := by
          unfold Q.equiv Q.sub Q.add Q.neg Q.mul threeQuartersQ Q.ofInt Q.mkPos
          simp only [Int.natCast_mul, Int.ofNat_one]; grind
        exact Q.lt_of_equiv_right (Q.equiv_symm heq) (by decide)
      exact Q.lt_of_equiv_right (Q.equiv_symm hwy_eq) (Q.lt_trans hL h3))
    have hk_lt : k < 2 := Q.modOneEq_int_lt_of_lt hk (by
      have h1 := Q.add_lt_add hhix' hhiz'
      have h2 := Q.mul_lt_mul_of_pos_left hloy (by decide : Q.lt (Q.ofInt 0) (Q.ofInt 2))
      have h3 := Q.sub_lt_sub_of_lt_of_le h1 (Q.le_of_lt h2)
      have hR : Q.lt (Q.sub (Q.add (Q.add threeQuartersQ p) (Q.add threeQuartersQ p)) (Q.mul (Q.ofInt 2) p)) (Q.ofInt 2) := by
        have heq : Q.equiv (Q.sub (Q.add (Q.add threeQuartersQ p) (Q.add threeQuartersQ p)) (Q.mul (Q.ofInt 2) p)) (Q.mkPos 3 2 Q.pos_2) := by
          unfold Q.equiv Q.sub Q.add Q.neg Q.mul threeQuartersQ Q.ofInt Q.mkPos
          simp only [Int.natCast_mul, Int.ofNat_one]; grind
        exact Q.lt_of_equiv_left (Q.equiv_symm heq) (by decide)
      exact Q.lt_of_equiv_left (Q.equiv_symm hwy_eq) (Q.lt_trans h3 hR))
    have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hk_cases with hkm1 | hk0 | hkp1
    · -- Carry k = -1: impossible by Lemma 2!
      rw [hkm1] at hk
      have hcarry : Q.equiv (Q.add (WX ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WZ ⟨0, Nat.zero_lt_succ (d + 1)⟩))
                            (Q.sub (Q.mul (Q.ofInt 2) (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩)) (Q.ofInt 1)) := by
        have h1 : Q.equiv (Q.add wx wz) (Q.sub (Q.mul (Q.ofInt 2) wy) (Q.ofInt 1)) := by
          unfold Q.equiv Q.sub Q.add Q.neg Q.ofInt at hk ⊢
          simp only [Int.natCast_mul, Int.ofNat_one, Int.mul_one] at hk ⊢; grind
        exact Q.equiv_trans (Q.add_equiv_congr hwx hwz)
          (Q.equiv_trans h1 (Q.sub_equiv_congr (Q.mul_equiv_congr (Q.equiv_refl _) (Q.equiv_symm hwy)) (Q.equiv_refl _)))
      exact False.elim (tower_no_carry_minus_one_three_ap (d + 2) (Nat.succ_pos (d + 1)) st hv X Y Z WX WY WZ hX hY hZ hap hcarry)
    · -- Carry k = 0: wx + wz = 2*wy
      rw [hk0] at hk
      have hlin : Q.equiv (Q.add wx wz) (Q.mul (Q.ofInt 2) wy) := by
        simp only [Q.equiv, Q.sub, Q.add, Q.neg, Q.ofInt, Int.ofNat_one, Int.zero_mul, Int.mul_one, Int.neg_mul] at hk ⊢; omega
      by_cases hxz : Q.equiv wx wz
      · -- wx = wz = wy: same branch, recurse!
        have hxy : Q.equiv wx wy := by
          simp only [Q.equiv, Q.add, Q.mul, Q.ofInt, Int.natCast_mul, Int.ofNat_one, Int.one_mul] at hlin hxz ⊢
          have hz_d := Q.den_pos_int wz
          have hm : (wx.num * (wy.den : Int) - wy.num * (wx.den : Int)) * (2 * (wz.den : Int)) = 0 := by
            have e1 : (wx.num * (wz.den : Int)) * (wy.den : Int) = (wz.num * (wx.den : Int)) * (wy.den : Int) := by rw [hxz]
            grind
          have := Int.mul_eq_zero.mp hm
          omega
        have hyz : Q.equiv wy wz := Q.equiv_trans (Q.equiv_symm hxy) hxz
        have hy_xy : Q.equiv yx yy := Q.sub_equiv_congr hxy (Q.equiv_refl _)
        have hy_xz : Q.equiv yx yz := Q.sub_equiv_congr hxz (Q.equiv_refl _)
        -- Cancel head square term and rho from hpot:
        have hpot_tail :
            Q.equiv (Q.add (heightPotential rho (fun j => WX j.succ))
                           (heightPotential rho (fun j => WZ j.succ)))
                    (Q.mul (Q.ofInt 2) (heightPotential rho (fun j => WY j.succ))) := by
          apply equiv_of_mul_pos_left (by unfold Q.lt rho Q.ofInt; simp : Q.lt (Q.ofInt 0) rho)
          dsimp only at hpot
          unfold heightPotential at hpot
          have hWXWY : Q.equiv (WX ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩) :=
            Q.equiv_trans hwx (Q.equiv_trans hxy (Q.equiv_symm hwy))
          have hWZWY : Q.equiv (WZ ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩) :=
            Q.equiv_trans hwz (Q.equiv_trans (Q.equiv_symm hyz) (Q.equiv_symm hwy))
          have hsqX := Q.mul_equiv_congr hWXWY hWXWY
          have hsqZ := Q.mul_equiv_congr hWZWY hWZWY
          have hhead : Q.equiv (Q.add (Q.mul (WX ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WX ⟨0, Nat.zero_lt_succ (d + 1)⟩))
                                      (Q.mul (WZ ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WZ ⟨0, Nat.zero_lt_succ (d + 1)⟩)))
                               (Q.mul (Q.ofInt 2) (Q.mul (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩))) := by
            have h1 := Q.add_equiv_congr hsqX hsqZ
            have h2 : Q.equiv (Q.add (Q.mul (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩))
                                     (Q.mul (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩)))
                              (Q.mul (Q.ofInt 2) (Q.mul (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩))) := by
              unfold Q.equiv Q.add Q.mul Q.ofInt; simp only [Int.natCast_mul, Int.ofNat_one]; grind
            exact Q.equiv_trans h1 h2
          -- Subtract hhead from hpot:
          have hsub := Q.sub_equiv_congr hpot hhead
          have hL : Q.equiv
              (Q.sub (Q.add (Q.add (Q.mul (WX ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WX ⟨0, Nat.zero_lt_succ (d + 1)⟩))
                                   (Q.mul rho (heightPotential rho (fun j => WX j.succ))))
                            (Q.add (Q.mul (WZ ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WZ ⟨0, Nat.zero_lt_succ (d + 1)⟩))
                                   (Q.mul rho (heightPotential rho (fun j => WZ j.succ)))))
                     (Q.add (Q.mul (WX ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WX ⟨0, Nat.zero_lt_succ (d + 1)⟩))
                            (Q.mul (WZ ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WZ ⟨0, Nat.zero_lt_succ (d + 1)⟩))))
              (Q.mul rho (Q.add (heightPotential rho (fun j => WX j.succ))
                                (heightPotential rho (fun j => WZ j.succ)))) := by
            unfold Q.equiv Q.sub Q.add Q.neg Q.mul; simp only [Int.natCast_mul]; grind
          have hR : Q.equiv
              (Q.sub (Q.mul (Q.ofInt 2) (Q.add (Q.mul (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩))
                                               (Q.mul rho (heightPotential rho (fun j => WY j.succ)))))
                     (Q.mul (Q.ofInt 2) (Q.mul (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩) (WY ⟨0, Nat.zero_lt_succ (d + 1)⟩))))
              (Q.mul rho (Q.mul (Q.ofInt 2) (heightPotential rho (fun j => WY j.succ)))) := by
            unfold Q.equiv Q.sub Q.add Q.neg Q.mul Q.ofInt; simp only [Int.natCast_mul, Int.ofNat_one]; grind
          exact Q.equiv_trans (Q.equiv_symm hL) (Q.equiv_trans hsub hR)
        -- Split coordinate i into 0 vs succ
        by_cases hi0 : i.val = 0
        · have h0 : i = ⟨0, Nat.zero_lt_succ (d + 1)⟩ := Fin.ext hi0
          rw [h0]
          exact Q.modOneEq_trans hmx (Q.modOneEq_trans (Q.modOneEq_of_equiv hxz) (Q.modOneEq_symm hmz))
        · let j : Fin (d + 1) := ⟨i.val - 1, by omega⟩
          have hj : i = j.succ := Fin.ext (by simp [j, Fin.succ]; omega)
          rw [hj]
          rcases hbrx with ⟨hxl, hXsub⟩ | ⟨hxh, X', hX'm, hXsub⟩
          · -- All three take low branch!
            have hYsub : TowerWitness (d + 1) (lowChild st yx) (fun k => Y k.succ) (fun k => WY k.succ) := by
              rcases hbry with ⟨_, hs⟩ | ⟨hyh, _⟩
              · exact towerWitness_congr_state (lowChild_congr ⟨Q.equiv_refl _, Q.equiv_refl _, rfl, Q.equiv_refl _⟩ (Q.equiv_symm hy_xy)) hs
              · exact False.elim (Q.lt_irrefl _ (Q.lt_trans (Q.lt_of_equiv_left hy_xy hxl) hyh))
            have hZsub : TowerWitness (d + 1) (lowChild st yx) (fun k => Z k.succ) (fun k => WZ k.succ) := by
              rcases hbrz with ⟨_, hs⟩ | ⟨hzh, _⟩
              · exact towerWitness_congr_state (lowChild_congr ⟨Q.equiv_refl _, Q.equiv_refl _, rfl, Q.equiv_refl _⟩ (Q.equiv_symm hy_xz)) hs
              · exact False.elim (Q.lt_irrefl _ (Q.lt_trans (Q.lt_of_equiv_left hy_xz hxl) hzh))
            have hvc := (tower_domain_invariance st wx hv hlox hhix).2.2.2.1 hxl
            exact hp_aux m hm (d + 1) (lowChild st yx)
              (fun k => X k.succ) (fun k => Y k.succ) (fun k => Z k.succ)
              (fun k => WX k.succ) (fun k => WY k.succ) (fun k => WZ k.succ)
              hvc hXsub hYsub hZsub
              (fun k => hgridXZ k.succ) (fun k => hgridXY k.succ) (fun k => hap k.succ) hpot_tail j
          · -- All three take high branch!
            have ⟨Y', hY'm, hYsub⟩ :
                ∃ Y' : Fin (d + 1) → Q,
                  (∀ k, Q.ModOneEq (Y' k) (Q.sub halfQ (Q.mul (Q.ofInt 2) (Y k.succ)))) ∧
                  TowerWitness (d + 1) (highChild st yx) Y' (fun k => WY k.succ) := by
              rcases hbry with ⟨hyl, _⟩ | ⟨_, Y', hm', hs⟩
              · exact False.elim (Q.lt_irrefl _ (Q.lt_trans (Q.lt_of_equiv_right hy_xy hxh) hyl))
              · exact ⟨Y', hm', towerWitness_congr_state (highChild_congr ⟨Q.equiv_refl _, Q.equiv_refl _, rfl, Q.equiv_refl _⟩ (Q.equiv_symm hy_xy)) hs⟩
            have ⟨Z', hZ'm, hZsub⟩ :
                ∃ Z' : Fin (d + 1) → Q,
                  (∀ k, Q.ModOneEq (Z' k) (Q.sub halfQ (Q.mul (Q.ofInt 2) (Z k.succ)))) ∧
                  TowerWitness (d + 1) (highChild st yx) Z' (fun k => WZ k.succ) := by
              rcases hbrz with ⟨hzl, _⟩ | ⟨_, Z', hm', hs⟩
              · exact False.elim (Q.lt_irrefl _ (Q.lt_trans (Q.lt_of_equiv_right hy_xz hxh) hzl))
              · exact ⟨Z', hm', towerWitness_congr_state (highChild_congr ⟨Q.equiv_refl _, Q.equiv_refl _, rfl, Q.equiv_refl _⟩ (Q.equiv_symm hy_xz)) hs⟩
            have hvc := (tower_domain_invariance st wx hv hlox hhix).2.2.2.2 hxh
            have hgridXZ' : ∀ k : Fin (d + 1), Q.OnGrid (2 * m + 1) (Q.sub (X' k) (Z' k)) := by
              intro k
              have hdiff := Q.modOneEq_sub (hX'm k) (hZ'm k)
              have heq : Q.ModOneEq (Q.sub (Q.sub halfQ (Q.mul (Q.ofInt 2) (X k.succ)))
                                           (Q.sub halfQ (Q.mul (Q.ofInt 2) (Z k.succ))))
                                    (Q.mul (Q.ofInt (-2)) (Q.sub (X k.succ) (Z k.succ))) := by
                apply Q.modOneEq_of_equiv
                unfold Q.equiv Q.sub Q.add Q.neg Q.mul Q.ofInt; simp only [Int.natCast_mul, Int.ofNat_one]; grind
              exact onGrid_of_modOneEq (Nat.succ_pos _) (Q.modOneEq_symm (Q.modOneEq_trans hdiff heq))
                (onGrid_mul_int (-2) (hgridXZ k.succ))
            have hgridXY' : ∀ k : Fin (d + 1), Q.OnGrid (2 * m + 1) (Q.sub (X' k) (Y' k)) := by
              intro k
              have hdiff := Q.modOneEq_sub (hX'm k) (hY'm k)
              have heq : Q.ModOneEq (Q.sub (Q.sub halfQ (Q.mul (Q.ofInt 2) (X k.succ)))
                                           (Q.sub halfQ (Q.mul (Q.ofInt 2) (Y k.succ))))
                                    (Q.mul (Q.ofInt (-2)) (Q.sub (X k.succ) (Y k.succ))) := by
                apply Q.modOneEq_of_equiv
                unfold Q.equiv Q.sub Q.add Q.neg Q.mul Q.ofInt; simp only [Int.natCast_mul, Int.ofNat_one]; grind
              exact onGrid_of_modOneEq (Nat.succ_pos _) (Q.modOneEq_symm (Q.modOneEq_trans hdiff heq))
                (onGrid_mul_int (-2) (hgridXY k.succ))
            have hap' : ∀ k : Fin (d + 1), Q.ModOneEq (Q.add (X' k) (Z' k)) (Q.mul (Q.ofInt 2) (Y' k)) := by
              intro k
              have h1 := Q.modOneEq_add (hX'm k) (hZ'm k)
              have h2 : Q.ModOneEq (Q.add (Q.sub halfQ (Q.mul (Q.ofInt 2) (X k.succ)))
                                          (Q.sub halfQ (Q.mul (Q.ofInt 2) (Z k.succ))))
                                   (Q.add (Q.ofInt 1) (Q.mul (Q.ofInt (-2)) (Q.add (X k.succ) (Z k.succ)))) := by
                apply Q.modOneEq_of_equiv
                simp only [Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, halfQ, Q.ofInt, Q.mkPos, Int.natCast_mul, Int.ofNat_one]; grind
              have h3 := Q.modOneEq_add (Q.modOneEq_of_equiv (Q.equiv_refl (Q.ofInt 1)))
                           (Q.modOneEq_mul_int (-2) (hap k.succ))
              have h4 : Q.ModOneEq (Q.add (Q.ofInt 1) (Q.mul (Q.ofInt (-2)) (Q.mul (Q.ofInt 2) (Y k.succ))))
                                   (Q.mul (Q.ofInt 2) (Q.sub halfQ (Q.mul (Q.ofInt 2) (Y k.succ)))) := by
                apply Q.modOneEq_of_equiv
                simp only [Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, halfQ, Q.ofInt, Q.mkPos, Int.natCast_mul, Int.ofNat_one]; grind
              have h5 := Q.modOneEq_symm (Q.modOneEq_mul_int 2 (hY'm k))
              exact Q.modOneEq_trans h1 (Q.modOneEq_trans h2 (Q.modOneEq_trans h3 (Q.modOneEq_trans h4 h5)))
            have hXZ' := hp_aux m hm (d + 1) (highChild st yx) X' Y' Z'
              (fun k => WX k.succ) (fun k => WY k.succ) (fun k => WZ k.succ)
              hvc hXsub hYsub hZsub hgridXZ' hgridXY' hap' hpot_tail j
            -- X' j == Z' j (mod 1) => 2*X j.succ == 2*Z j.succ (mod 1) => X j.succ == Z j.succ (mod 1) since M is odd!
            have h2eq : Q.ModOneEq (Q.mul (Q.ofInt 2) (X j.succ)) (Q.mul (Q.ofInt 2) (Z j.succ)) := by
              have hsub := Q.modOneEq_trans (Q.modOneEq_symm (hX'm j)) (Q.modOneEq_trans hXZ' (hZ'm j))
              rcases hsub with ⟨q, hq⟩
              refine ⟨-q, ?_⟩
              simp only [Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, halfQ, Q.ofInt, Q.mkPos, Int.natCast_mul, Int.ofNat_one, Int.mul_one, Int.one_mul] at hq ⊢
              grind
            exact odd_modOneEq_of_double (hgridXZ j.succ) h2eq
      · -- Carry 0 with wx ≠ wz: (wx - wz)^2 / 2 >= 1 / (2*M^2) = gap!
        exfalso
        apply close_via_gap
        have hgrid_w : Q.OnGrid M (Q.sub wx wz) :=
          onGrid_of_modOneEq (Nat.succ_pos _) (Q.modOneEq_sub hmx hmz) (hgridXZ ⟨0, Nat.zero_lt_succ (d + 1)⟩)
        rcases hgrid_w with ⟨j, hj⟩
        have hj_ne : j ≠ 0 := by
          intro h0; rw [h0] at hj
          apply hxz
          simp only [Q.equiv, Q.sub, Q.add, Q.neg, Int.neg_mul] at hj ⊢
          have hMpos : (0 : Int) < (M : Int) := by omega
          have : (wx.num * (wz.den : Int) - wz.num * (wx.den : Int)) * (M : Int) = 0 := by grind
          have := Int.mul_eq_zero.mp this
          omega
        have hj2 : (1 : Int) ≤ j * j := by
          by_cases hpos : 0 < j
          · exact Int.mul_le_mul hpos hpos (by omega) (by omega)
          · have hneg : 1 ≤ -j := by omega
            have := Int.mul_le_mul hneg hneg (by omega) (by omega)
            grind
        -- Exact algebraic identity: since wx + wz = 2*wy, wx^2 + wz^2 - 2*wy^2 = (wx - wz)^2 / 2!
        have hid : Q.equiv (Q.sub (Q.add (Q.mul wx wx) (Q.mul wz wz)) (Q.mul (Q.ofInt 2) (Q.mul wy wy)))
                           (Q.mul halfQ (Q.mul (Q.sub wx wz) (Q.sub wx wz))) := by
          simp only [Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, halfQ, Q.ofInt, Q.mkPos, Int.natCast_mul, Int.ofNat_one, Int.one_mul] at hlin ⊢
          have e1 : (wx.num * (wz.den : Int) + wz.num * (wx.den : Int)) * (wy.den : Int) =
                    2 * wy.num * ((wx.den : Int) * (wz.den : Int)) := hlin
          have e2 := congrArg (fun t => t * t) e1
          grind
        have hsq_ge : Q.le gap (Q.mul halfQ (Q.mul (Q.sub wx wz) (Q.sub wx wz))) := by
          unfold Q.le gap Q.mul halfQ Q.mkPos
          simp only [Int.natCast_mul]
          have hM2pos : (0 : Int) < ((M * M : Nat) : Int) := by
            have : 0 < M * M := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
            omega
          have hsub_d := Q.den_pos_int (Q.sub wx wz)
          have hsq_eq : (Q.sub wx wz).num * (Q.sub wx wz).num * ((M : Int) * (M : Int)) =
                        j * j * ((Q.sub wx wz).den * (Q.sub wx wz).den) := by
            have := congrArg (fun t => t * t) hj; grind
          have hge1 : ((Q.sub wx wz).den : Int) * ((Q.sub wx wz).den : Int) ≤
                      j * j * (((Q.sub wx wz).den : Int) * ((Q.sub wx wz).den : Int)) := by
            have hd2 : (0 : Int) ≤ ((Q.sub wx wz).den : Int) * ((Q.sub wx wz).den : Int) :=
              Int.mul_nonneg (Int.le_of_lt hsub_d) (Int.le_of_lt hsub_d)
            have := Int.mul_le_mul_of_nonneg_right hj2 hd2
            grind
          grind
        exact Q.le_of_equiv_right (Q.equiv_symm hid) hsq_ge
    · -- Carry k = +1: wx + wz = 2*wy + 1 => wx^2 + wz^2 - 2*wy^2 = (wx-wz)^2/2 + 2*wy + 1/2 > 12/25 >= gap!
      exfalso
      apply close_via_gap
      rw [hkp1] at hk
      have hlin : Q.equiv (Q.add wx wz) (Q.add (Q.mul (Q.ofInt 2) wy) (Q.ofInt 1)) := by
        simp only [Q.equiv, Q.sub, Q.add, Q.neg, Q.ofInt, Int.natCast_mul, Int.ofNat_one, Int.mul_one] at hk ⊢; grind
      have hid : Q.equiv (Q.sub (Q.add (Q.mul wx wx) (Q.mul wz wz)) (Q.mul (Q.ofInt 2) (Q.mul wy wy)))
                         (Q.add (Q.mul halfQ (Q.mul (Q.sub wx wz) (Q.sub wx wz)))
                                (Q.add (Q.mul (Q.ofInt 2) wy) halfQ)) := by
        simp only [Q.equiv, Q.sub, Q.add, Q.neg, Q.mul, halfQ, Q.ofInt, Q.mkPos, Int.natCast_mul, Int.ofNat_one, Int.one_mul] at hlin ⊢
        have e2 := congrArg (fun t => t * t) hlin
        grind
      have hwy_lo : Q.lt (Q.mkPos (-1) 100 Q.pos_100) wy := (tower_domain_invariance st wy hv hloy hhiy).1
      have hlin_ge : Q.le (Q.mkPos 48 100 Q.pos_100) (Q.add (Q.mul (Q.ofInt 2) wy) halfQ) := by
        have h1 := Q.add_le_add (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hwy_lo) (by decide : Q.le (Q.ofInt 0) (Q.ofInt 2))) (Q.le_refl halfQ)
        exact Q.le_of_equiv_left (by decide : Q.equiv (Q.add (Q.mul (Q.ofInt 2) (Q.mkPos (-1) 100 Q.pos_100)) halfQ) (Q.mkPos 48 100 Q.pos_100)) h1
      have hsq_nn : Q.le (Q.ofInt 0) (Q.mul halfQ (Q.mul (Q.sub wx wz) (Q.sub wx wz))) :=
        Q.mul_nonneg (by decide) (Q.sq_nonneg _)
      have htot := Q.add_le_add hsq_nn hlin_ge
      have hgap_le : Q.le gap (Q.mkPos 48 100 Q.pos_100) := by
        unfold Q.le gap Q.mkPos; dsimp only
        have hM3 : 3 ≤ M := by omega
        have hM2 : 9 ≤ M * M := Nat.mul_le_mul hM3 hM3
        omega
      have h0r : Q.equiv (Q.add (Q.ofInt 0) (Q.mkPos 48 100 Q.pos_100)) (Q.mkPos 48 100 Q.pos_100) := by decide
      exact Q.le_of_equiv_right (Q.equiv_symm hid) (Q.le_trans hgap_le (Q.le_of_equiv_left h0r htot))

theorem tower_height_potential_slice_no_three_ap_torus (d m : Nat) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (st : TowerState) (hv : ValidState st)
    (X Y Z WX WY WZ : Fin d → Q)
    (hX : TowerWitness d st X WX) (hY : TowerWitness d st Y WY) (hZ : TowerWitness d st Z WZ)
    (hgridXZ : ∀ i : Fin d, Q.OnGrid (2 * m + 1) (Q.sub (X i) (Z i)))
    (hgridXY : ∀ i : Fin d, Q.OnGrid (2 * m + 1) (Q.sub (X i) (Y i)))
    (hap : ∀ i : Fin d, Q.ModOneEq (Q.add (X i) (Z i)) (Q.mul (Q.ofInt 2) (Y i)))
    (hpot : let rho : Q := ⟨1, 5 * ((2 * m + 1) * (2 * m + 1)),
              Nat.mul_pos Q.pos_5 (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩
            Q.equiv (Q.add (heightPotential rho WX) (heightPotential rho WZ))
                    (Q.mul (Q.ofInt 2) (heightPotential rho WY))) :
    ∀ i : Fin d, Q.ModOneEq (X i) (Z i) :=
  have _ := hd; hp_aux m hm d st X Y Z WX WY WZ hv hX hY hZ hgridXZ hgridXY hap hpot

-- Base-(2*M) encoding properties:
private theorem encodeBase_lt :
    ∀ {d : Nat} (base : Nat) (dig : Fin d → Nat),
      (∀ i : Fin d, dig i < base) → encodeBase base dig < base ^ d
  | 0, _, _, _ => by unfold encodeBase; simp
  | d + 1, base, dig, hlt => by
    unfold encodeBase
    have h0 := hlt ⟨0, Nat.zero_lt_succ d⟩
    have ih := encodeBase_lt base (fun i => dig i.succ) (fun i => hlt i.succ)
    have hpow : base ^ (d + 1) = base * base ^ d := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have h1 : dig ⟨0, Nat.zero_lt_succ d⟩ + base * encodeBase base (fun i => dig i.succ) <
              base + base * encodeBase base (fun i => dig i.succ) := Nat.add_lt_add_right h0 _
    have h2 : base + base * encodeBase base (fun i => dig i.succ) =
              base * (encodeBase base (fun i => dig i.succ) + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have h3 : base * (encodeBase base (fun i => dig i.succ) + 1) ≤ base * base ^ d :=
      Nat.mul_le_mul_left base ih
    exact Nat.lt_of_lt_of_le (by rw [← h2]; exact h1) h3

private theorem encodeBase_inj :
    ∀ {d : Nat} (base : Nat) (d1 d2 : Fin d → Nat),
      (∀ i : Fin d, d1 i < base) → (∀ i : Fin d, d2 i < base) →
      encodeBase base d1 = encodeBase base d2 → d1 = d2
  | 0, _, d1, d2, _, _, _ => funext (fun i => Fin.elim0 i)
  | d + 1, base, d1, d2, h1, h2, heq => by
    unfold encodeBase at heq
    have ha := h1 ⟨0, Nat.zero_lt_succ d⟩
    have hb := h2 ⟨0, Nat.zero_lt_succ d⟩
    have hhead : d1 ⟨0, Nat.zero_lt_succ d⟩ = d2 ⟨0, Nat.zero_lt_succ d⟩ := by
      have hmod := congrArg (· % base) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
      exact hmod
    have htail : encodeBase base (fun i => d1 i.succ) = encodeBase base (fun i => d2 i.succ) := by
      have hdiv := congrArg (· / base) heq
      have hpos : 0 < base := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
      rw [Nat.add_mul_div_left _ _ hpos, Nat.add_mul_div_left _ _ hpos,
          Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.zero_add, Nat.zero_add] at hdiv
      exact hdiv
    have ih := encodeBase_inj base (fun i => d1 i.succ) (fun i => d2 i.succ)
      (fun i => h1 i.succ) (fun i => h2 i.succ) htail
    funext i
    by_cases hi0 : i.val = 0
    · have h0 : i = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext hi0; rw [h0]; exact hhead
    · let j : Fin d := ⟨i.val - 1, by omega⟩
      have hj : i = j.succ := Fin.ext (by simp [j, Fin.succ]; omega)
      rw [hj]; exact congrFun ih j

private theorem encodeBase_ap_digitwise :
    ∀ {d : Nat} (M : Nat) (dX dY dZ : Fin d → Nat),
      (∀ i : Fin d, dX i < M) → (∀ i : Fin d, dY i < M) → (∀ i : Fin d, dZ i < M) →
      encodeBase (2 * M) dX + encodeBase (2 * M) dZ = 2 * encodeBase (2 * M) dY →
      ∀ i : Fin d, dX i + dZ i = 2 * dY i
  | 0, _, _, _, _, _, _, _, _, i => Fin.elim0 i
  | d + 1, M, dX, dY, dZ, hX, hY, hZ, heq, i => by
    unfold encodeBase at heq
    have hx0 := hX ⟨0, Nat.zero_lt_succ d⟩
    have hy0 := hY ⟨0, Nat.zero_lt_succ d⟩
    have hz0 := hZ ⟨0, Nat.zero_lt_succ d⟩
    have hL : dX ⟨0, Nat.zero_lt_succ d⟩ + dZ ⟨0, Nat.zero_lt_succ d⟩ < 2 * M := by omega
    have hR : 2 * dY ⟨0, Nat.zero_lt_succ d⟩ < 2 * M := by omega
    have hre : (dX ⟨0, Nat.zero_lt_succ d⟩ + dZ ⟨0, Nat.zero_lt_succ d⟩) +
               (2 * M) * (encodeBase (2 * M) (fun j => dX j.succ) + encodeBase (2 * M) (fun j => dZ j.succ)) =
               (2 * dY ⟨0, Nat.zero_lt_succ d⟩) +
               (2 * M) * (2 * encodeBase (2 * M) (fun j => dY j.succ)) := by grind
    have hhead : dX ⟨0, Nat.zero_lt_succ d⟩ + dZ ⟨0, Nat.zero_lt_succ d⟩ = 2 * dY ⟨0, Nat.zero_lt_succ d⟩ := by
      have hmod := congrArg (· % (2 * M)) hre
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hL, Nat.mod_eq_of_lt hR] at hmod
      exact hmod
    have htail : encodeBase (2 * M) (fun j => dX j.succ) + encodeBase (2 * M) (fun j => dZ j.succ) =
                 2 * encodeBase (2 * M) (fun j => dY j.succ) := by
      have hpos : 0 < 2 * M := by omega
      have hdiv := congrArg (· / (2 * M)) hre
      rw [Nat.add_mul_div_left _ _ hpos, Nat.add_mul_div_left _ _ hpos,
          Nat.div_eq_of_lt hL, Nat.div_eq_of_lt hR, Nat.zero_add, Nat.zero_add] at hdiv
      exact hdiv
    by_cases hi0 : i.val = 0
    · have h0 : i = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext hi0; rw [h0]; exact hhead
    · let j : Fin d := ⟨i.val - 1, by omega⟩
      have hj : i = j.succ := Fin.ext (by simp [j, Fin.succ]; omega)
      rw [hj]
      exact encodeBase_ap_digitwise M (fun k => dX k.succ) (fun k => dY k.succ) (fun k => dZ k.succ)
        (fun k => hX k.succ) (fun k => hY k.succ) (fun k => hZ k.succ) htail j

private theorem nodup_map_on {α β : Type} (f : α → β) :
    ∀ (L : List α), L.Nodup → (∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) → (L.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: t, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_on f t hnd.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    have hba := hinj b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) hfb
    rw [hba] at hb
    exact hnd.1 hb

private theorem rootState_valid : ValidState rootState := by
  refine ⟨by decide, by decide, Or.inl ⟨by decide, by decide, by decide, by decide, by decide⟩⟩

theorem tower_grid_slice_gives_integer_no_three_ap (d m : Nat) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (R : Q) (pts : List (Fin d → Nat))
    (hnd : pts.Nodup)
    (hbound : ∀ dig ∈ pts, ∀ i : Fin d, dig i < 2 * m + 1)
    (hin : let M := 2 * m + 1
           let rho : Q := ⟨1, 5 * (M * M),
             Nat.mul_pos Q.pos_5 (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩
           ∀ dig ∈ pts,
             ∃ W : Fin d → Q,
               TowerWitness d rootState
                 (fun i => ⟨(dig i : Int), M, Nat.succ_pos _⟩) W ∧
               Q.equiv (heightPotential rho W) R) :
    let S := pts.map (encodeBase (2 * (2 * m + 1)))
    NoThreeAP S ∧
    S.length = pts.length ∧
    ∀ x ∈ S, x < (2 * (2 * m + 1)) ^ d := by
  intro S
  let M := 2 * m + 1
  let rho : Q := ⟨1, 5 * (M * M), Nat.mul_pos Q.pos_5 (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩
  have hS_nd : S.Nodup := by
    apply nodup_map_on (encodeBase (2 * M)) pts hnd
    intro a ha b hb heq
    exact encodeBase_inj (2 * M) a b
      (fun i => Nat.lt_of_lt_of_le (hbound a ha i) (by omega))
      (fun i => Nat.lt_of_lt_of_le (hbound b hb i) (by omega)) heq
  refine ⟨⟨hS_nd, ?_⟩, List.length_map .., ?_⟩
  · intro x hx y hy z hz hap_nat
    rcases List.mem_map.mp hx with ⟨dX, hdX, rfl⟩
    rcases List.mem_map.mp hy with ⟨dY, hdY, rfl⟩
    rcases List.mem_map.mp hz with ⟨dZ, hdZ, rfl⟩
    have hdig_ap := encodeBase_ap_digitwise M dX dY dZ (hbound dX hdX) (hbound dY hdY) (hbound dZ hdZ) hap_nat
    rcases hin dX hdX with ⟨WX, hWX, hpotX⟩
    rcases hin dY hdY with ⟨WY, hWY, hpotY⟩
    rcases hin dZ hdZ with ⟨WZ, hWZ, hpotZ⟩
    let X : Fin d → Q := fun i => ⟨(dX i : Int), M, Nat.succ_pos _⟩
    let Y : Fin d → Q := fun i => ⟨(dY i : Int), M, Nat.succ_pos _⟩
    let Z : Fin d → Q := fun i => ⟨(dZ i : Int), M, Nat.succ_pos _⟩
    have hgridXZ : ∀ i : Fin d, Q.OnGrid M (Q.sub (X i) (Z i)) := by
      intro i
      refine ⟨(dX i : Int) - (dZ i : Int), ?_⟩
      unfold X Z Q.sub Q.add Q.neg; simp only [Int.natCast_mul]; grind
    have hgridXY : ∀ i : Fin d, Q.OnGrid M (Q.sub (X i) (Y i)) := by
      intro i
      refine ⟨(dX i : Int) - (dY i : Int), ?_⟩
      unfold X Y Q.sub Q.add Q.neg; simp only [Int.natCast_mul]; grind
    have hapQ : ∀ i : Fin d, Q.ModOneEq (Q.add (X i) (Z i)) (Q.mul (Q.ofInt 2) (Y i)) := by
      intro i
      apply Q.modOneEq_of_equiv
      have hi := hdig_ap i
      unfold X Y Z Q.equiv Q.add Q.mul Q.ofInt
      simp only [Int.natCast_mul, Int.ofNat_one, Int.one_mul]
      have : ((dX i : Int) + (dZ i : Int)) = 2 * (dY i : Int) := by omega
      grind
    have hpot : Q.equiv (Q.add (heightPotential rho WX) (heightPotential rho WZ))
                        (Q.mul (Q.ofInt 2) (heightPotential rho WY)) := by
      have h1 := Q.add_equiv_congr hpotX hpotZ
      have h2 : Q.equiv (Q.add R R) (Q.mul (Q.ofInt 2) R) := by
        unfold Q.equiv Q.add Q.mul Q.ofInt; simp only [Int.natCast_mul, Int.ofNat_one]; grind
      exact Q.equiv_trans h1 (Q.equiv_trans h2 (Q.mul_equiv_congr (Q.equiv_refl _) (Q.equiv_symm hpotY)))
    have hmod := tower_height_potential_slice_no_three_ap_torus d m hd hm rootState rootState_valid
      X Y Z WX WY WZ hWX hWY hWZ hgridXZ hgridXY hapQ hpot
    have heq_fun : dX = dZ := by
      funext i
      rcases hmod i with ⟨k, hk⟩
      unfold X Z Q.equiv Q.sub Q.add Q.neg Q.ofInt at hk
      simp only [Int.natCast_mul, Int.ofNat_one, Int.mul_one] at hk
      have hMpos : (0 : Int) < (M : Int) := by omega
      have h1 : (((dX i : Int) - (dZ i : Int)) - k * (M : Int)) * (M : Int) = 0 := by grind
      have h2 := Int.mul_eq_zero.mp h1
      have h3 : (dX i : Int) - (dZ i : Int) = k * (M : Int) := by omega
      have hbx := hbound dX hdX i
      have hbz := hbound dZ hdZ i
      have hk0 : k = 0 := by
        by_cases hkp : 1 ≤ k
        · have : (M : Int) ≤ k * (M : Int) := by
            have := Int.mul_le_mul_of_nonneg_right hkp (Int.le_of_lt hMpos); grind
          omega
        · by_cases hkn : k ≤ -1
          · have : k * (M : Int) ≤ -(M : Int) := by
              have := Int.mul_le_mul_of_nonneg_right hkn (Int.le_of_lt hMpos); grind
            omega
          · omega
      rw [hk0] at h3; omega
    rw [heq_fun]
  · intro x hx
    rcases List.mem_map.mp hx with ⟨dig, hdig, rfl⟩
    exact encodeBase_lt (2 * M) dig (fun i => Nat.lt_of_lt_of_le (hbound dig hdig i) (by omega))

-- ============================================================================
-- SECTION 5: TOWER NONEMPTINESS (ALL d >= 1) & EXACT RATIONAL LOG BRACKET
-- ============================================================================

private theorem lowChild_root_sixth : StateEquiv (lowChild rootState sixthQ) rootState := by
  refine ⟨by decide, by decide, rfl, by decide⟩

private theorem tower_nonempty_aux :
    ∀ (d : Nat), 1 ≤ d → ∃ P W : Fin d → Q, TowerWitness d rootState P W
  | 0, hd => by omega
  | 1, _ =>
    ⟨fun _ => thirdQ, fun _ => thirdQ,
     TowerWitness.base rootState (fun _ => thirdQ) (fun _ => thirdQ) thirdQ
       (by decide) (by decide) (Q.modOneEq_of_equiv (Q.equiv_refl _)) (Q.equiv_refl _)⟩
  | d + 2, _ => by
    rcases tower_nonempty_aux (d + 1) (Nat.succ_pos d) with ⟨P', W', hw'⟩
    have hw_low : TowerWitness (d + 1) (lowChild rootState (Q.sub sixthQ (qShOf rootState))) P' W' := by
      have hse : StateEquiv rootState (lowChild rootState (Q.sub sixthQ (qShOf rootState))) :=
        ⟨by decide, by decide, rfl, by decide⟩
      exact towerWitness_congr_state hse hw'
    let P : Fin (d + 2) → Q := fun i => if h : i.val = 0 then sixthQ else P' ⟨i.val - 1, by omega⟩
    let W : Fin (d + 2) → Q := fun i => if h : i.val = 0 then sixthQ else W' ⟨i.val - 1, by omega⟩
    have hPs : (fun i : Fin (d + 1) => P i.succ) = P' := by
      funext i; simp [P, Fin.succ]
    have hWs : (fun i : Fin (d + 1) => W i.succ) = W' := by
      funext i; simp [W, Fin.succ]
    refine ⟨P, W, TowerWitness.stepLow d rootState P W sixthQ (by decide) (by decide) (by decide)
      (Q.modOneEq_of_equiv (by simp [P]; exact Q.equiv_refl _))
      (by simp [W]; exact Q.equiv_refl _)
      (by rw [hPs, hWs]; exact hw_low)⟩

theorem tower_nonempty_all_dimensions (d : Nat) (hd : 1 ≤ d) :
    ∃ P : Fin d → Q, InTower d rootState P := by
  rcases tower_nonempty_aux d hd with ⟨P, W, hw⟩
  exact ⟨P, W, hw⟩

theorem behrend_constant_exact_rational_log_bracket :
    let lamRec : Q := Q.mkPos 4644147 8000000 Q.pos_8000000
    let lamGu  : Q := Q.mkPos 14512951 25000000 Q.pos_25000000
    let zRec : Q := Q.mkPos 3355853 12644147 Q.pos_12644147
    let zTwo : Q := Q.mkPos 1 3 Q.pos_3
    let lnRecUb : Q :=
      Q.mul (Q.ofInt 2)
        (Q.add (atanhSum zRec 16)
          (let zp := Q.pow zRec 33
           Q.mul ⟨zp.num, zp.den * 33, Nat.mul_pos zp.den_pos Q.pos_33⟩
                 (Q.mkPos (12644147 * 12644147) (12644147 * 12644147 - 3355853 * 3355853) Q.pos_zRecDen)))
    let lnTwoLb : Q := Q.mul (Q.ofInt 2) (atanhSum zTwo 22)
    let c12 : Q := Q.mkPos 2505332491812 1000000000000 Q.pos_1e12
    let c9  : Q := Q.mkPos 2505332492 1000000000 Q.pos_1e9
    Q.lt lamGu lamRec ∧
    Q.equiv (Q.sub lamRec lamGu) (Q.mkPos 67 200000000 Q.pos_200000000) ∧
    Q.lt (Q.ofInt 0) lnTwoLb ∧
    Q.lt (Q.mul (Q.ofInt 8) lnRecUb) (Q.mul (Q.mul c12 c12) lnTwoLb) ∧
    Q.lt c12 c9 := by
  decide

end C4cBehrendTower
