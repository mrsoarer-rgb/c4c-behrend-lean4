/-
  PalomarChallenge.lean
  Standalone zero-Mathlib Lean 4.35.0 formal challenge specifying the carry
  exclusion, domain invariance, height-potential 3-AP-freeness, integer
  NoThreeAP transfer, nonemptiness, and exact rational Behrend constant
  bracket of the sigma-asymmetric marked torus tower construction (C_4c).

  Companion Zenodo archive: https://doi.org/10.5281/zenodo.25235911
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

/-- Domain invariance & representative bounds: every transition from a valid
    state preserves ValidState, satisfies -1/100 < w < 1, and ensures x > 0
    whenever the next mark t' > 0. -/
theorem tower_domain_invariance (st : TowerState) (w : Q) (hst : ValidState st)
    (hlo : Q.lt (pOf st) (Q.sub w (qShOf st)))
    (hhi : Q.lt (Q.sub w (qShOf st)) (Q.minQ (Q.add threeQuartersQ (pOf st)) (Q.add halfQ (uOf st)))) :
    let y := Q.sub w (qShOf st)
    Q.lt (Q.mkPos (-1) 100 Q.pos_100) w ∧
    Q.lt w (Q.ofInt 1) ∧
    (Q.lt (Q.ofInt 0) (tNextOf st) → Q.lt (Q.ofInt 0) st.x) ∧
    (Q.lt y (Q.add halfQ (pOf st)) → ValidState (lowChild st y)) ∧
    (Q.lt (Q.add halfQ (pOf st)) y → ValidState (highChild st y)) := by
  sorry

/-- Lemma 1 (Sigma-Asymmetric Carry Exclusion, all dimensions d >= 1):
    For any three valid states with sum z_i = 0, sum h_i >= 0, and either
    Case 1 (equal t_i and sign permutation of (1, 1, -2)) or Case 2
    (sigma_i = +1 whenever t_i > 0), no three points P_1, P_2, P_3 in the
    tower satisfy P_1 + P_2 + P_3 = (1/2, ..., 1/2) (mod 1). -/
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
  sorry

/-- Lemma 2 (No Carry -1 Three-Term Arithmetic Progressions, all d >= 1):
    For any valid state and any X, Y, Z in K_d(st) with X + Z = 2 * Y (mod 1),
    their first-coordinate representatives cannot satisfy w_X + w_Z = 2 * w_Y - 1. -/
theorem tower_no_carry_minus_one_three_ap (d : Nat) (hd : 1 ≤ d)
    (st : TowerState) (hv : ValidState st)
    (X Y Z WX WY WZ : Fin d → Q)
    (hX : TowerWitness d st X WX) (hY : TowerWitness d st Y WY) (hZ : TowerWitness d st Z WZ)
    (hap : ∀ i : Fin d, Q.ModOneEq (Q.add (X i) (Z i)) (Q.mul (Q.ofInt 2) (Y i)))
    (hcarry : Q.equiv (Q.add (WX ⟨0, hd⟩) (WZ ⟨0, hd⟩))
                      (Q.sub (Q.mul (Q.ofInt 2) (WY ⟨0, hd⟩)) (Q.ofInt 1))) :
    False := by
  sorry

/-- Lemma 3 (Height-Potential 3-AP-Freeness on Odd Grids, all d >= 1, all odd M >= 3):
    For any odd modulus M = 2*m + 1 >= 3 and geometric weight rho = 1 / (5 * M^2),
    any three points X, Y, Z in K_d(st) with grid differences in (1/M)*Z satisfying
    X + Z = 2 * Y (mod 1) and F_rho(W_X) + F_rho(W_Z) = 2 * F_rho(W_Y)
    (in particular, any constant height-potential slice F_rho = R)
    must coincide modulo 1 (X = Z mod 1). -/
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
    ∀ i : Fin d, Q.ModOneEq (X i) (Z i) := by
  sorry

/-- End-to-End Integer NoThreeAP Transfer (all d >= 1, all odd M >= 3):
    Encoding any duplicate-free list of grid points in K_d(0,0,1,0) on a single
    height-potential slice into `{0, ..., (2*M)^d - 1}` in base `2*M` yields a
    genuinely 3-AP-free set of natural numbers (`NoThreeAP`). -/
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
  sorry

/-- Nonemptiness of the sigma-asymmetric tower in every dimension d >= 1:
    the explicit rational point `(1/6, ..., 1/6, 1/3)` lies in `K_d(0, 0, +1, 0)`. -/
theorem tower_nonempty_all_dimensions (d : Nat) (hd : 1 ≤ d) :
    ∃ P : Fin d → Q, InTower d rootState P := by
  sorry

/-- Exact rational atanh-series inequality
    8 * lnRecUb < (2505332491812 / 10^12)^2 * lnTwoLb and (2505332491812 / 10^12) < (2505332492 / 10^9),
    together with eigenvalue comparison lamRec - lamGu = 67 / 200000000.
    Real.log is not defined in zero-Mathlib Lean; the Taylor-series bridge
    ln(8000000 / 4644147) <= lnRecUb and lnTwoLb <= ln 2 (hence 8 * log_2(8000000 / 4644147) < c12^2)
    is an informal calculus step outside Lean. -/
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
  sorry

end C4cBehrendTower
