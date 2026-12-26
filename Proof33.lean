module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- SquareComplements.Defs -/
section
namespace Squares
set_option maxHeartbeats 2000000

def Q (k : ℕ) : ℤ := 3 ^ k
@[simp] theorem qs (k : ℕ) : Q (k+1) = 3 * Q k := by unfold Q; ring
theorem qp (k : ℕ) : 0 < Q k := by unfold Q; positivity
theorem qm (k : ℕ) : Q (k+1) % 6 = 3 := by
  induction k with
  | zero => decide
  | succ k ih => rw [qs (k+1)]; omega

def U (q d : ℤ) : Prop :=
  (d % 2 = 0 ∧ (117*d ≤ 440*q ∨ d % 6 = 0) ∧ d ≤ 4*q) ∨
  (d % 2 = 1 ∧ 5*q ≤ 9*d ∧ d ≤ q) ∨
  (d % 6 = 3 ∧ 103*q ≤ 39*d ∧ d ≤ 3*q)
def V (q d : ℤ) : Prop := d ≤ q ∨ (d % 3 = 1 ∧ d ≤ 2*q) ∨ (d % 3 = 0 ∧ d ≤ 4*q)
def rule (i q d : ℤ) : Prop := if i = 2 then V q d else U q d
def ok (i q d : ℤ) : Prop := 4*q < 9*d ∧ rule i q d
def center (i b : ℤ) : Prop := ∃ k d, b = Q k * d ∧ ok i (Q k) d
def A : Set ℤ := {a | ∃ i, 0 ≤ i ∧ i ≤ 2 ∧ center i (a-i)}
theorem bounds {i q d : ℤ} (hp : 0 < q) (h : ok i q d) :
    0 < d ∧ 4*q < 9*d ∧ d ≤ 4*q := by
  unfold ok rule U V at h
  split at h <;> omega
theorem pos {a : ℤ} (h : a ∈ A) : 0 < a := by
  obtain ⟨i, hi, _, k,d,e,H⟩ := h
  have := mul_pos (qp k) (bounds (qp k) H).1
  omega
theorem scale (T : ℤ) (h : 0 < T) :
    ∃ k, 4*Q k*Q k < 9*T ∧ T ≤ 4*Q k*Q k := by
  have hg : ∀ n : ℕ, (n : ℤ) < Q n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [qs]; omega
  have ex : ∃ k, T ≤ 4*Q k*Q k := by
    refine ⟨T.toNat, ?_⟩
    have : T < Q T.toNat := by have := hg T.toNat; omega
    nlinarith
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  generalize hK : Nat.find ex = K
  cases K with
  | zero => change 4*1*1 < _; omega
  | succ k =>
    have hh := Nat.find_min ex (show k < Nat.find ex by omega)
    rw [qs]; linarith

theorem descend (i : ℤ) (k : ℕ) (d : ℤ) (hd : 0 < d)
    (h : rule i (Q k) d) : center i (Q k * d) := by
  induction k generalizing d with
  | zero => exact ⟨0,d,rfl,by change 4*1 < 9*d; omega,h⟩
  | succ k ih =>
    by_cases ht : 4*Q (k+1) < 9*d
    · exact ⟨_,_,rfl,ht,h⟩
    rw [qs] at ht ⊢
    rw [show 3*Q k*d = Q k*(3*d) by ring]
    apply ih _ (by omega)
    rw [qs] at h
    unfold rule U V at *
    split <;> rename_i hx
    · simp only [if_pos hx] at h; omega
    · simp only [if_neg hx] at h; omega
end Squares
end

/- SquareComplements.Small -/
section
namespace Squares
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
-- Entry j records (i,k,d,n) for t=j+2. The kernel evaluates every condition.
def cert : List (ℤ × ℕ × ℤ × ℤ) := [
  (0, 0, 1, 1),
  (1, 0, 1, 1),
  (2, 0, 1, 1),
  (0, 0, 1, 2),
  (1, 0, 1, 2),
  (2, 0, 1, 2),
  (1, 0, 3, 2),
  (2, 0, 3, 2),
  (0, 0, 1, 3),
  (1, 0, 1, 3),
  (2, 0, 1, 3),
  (1, 0, 3, 3),
  (2, 0, 3, 3),
  (0, 1, 2, 3),
  (1, 1, 2, 3),
  (0, 0, 1, 4),
  (1, 0, 1, 4),
  (2, 0, 1, 4),
  (1, 0, 3, 4),
  (2, 0, 3, 4),
  (0, 1, 2, 4),
  (1, 1, 2, 4),
  (2, 1, 2, 4),
  (0, 1, 3, 4),
  (0, 0, 1, 5),
  (1, 0, 1, 5),
  (2, 0, 1, 5),
  (1, 0, 3, 5),
  (2, 0, 3, 5),
  (0, 1, 2, 5),
  (1, 1, 2, 5),
  (2, 1, 2, 5),
  (0, 1, 3, 5),
  (1, 1, 3, 5),
  (2, 1, 3, 5),
  (0, 0, 1, 6),
  (1, 0, 1, 6),
  (2, 0, 1, 6),
  (1, 0, 3, 6),
  (2, 0, 3, 6),
  (0, 1, 2, 6),
  (1, 1, 2, 6),
  (2, 1, 2, 6),
  (0, 1, 3, 6),
  (1, 1, 3, 6),
  (2, 1, 3, 6),
  (0, 1, 4, 6),
  (1, 1, 4, 6),
  (0, 0, 1, 7),
  (1, 0, 1, 7),
  (2, 0, 1, 7),
  (1, 0, 3, 7),
  (2, 0, 3, 7),
  (0, 1, 2, 7),
  (1, 1, 2, 7),
  (2, 1, 2, 7),
  (0, 1, 3, 7),
  (1, 1, 3, 7),
  (2, 1, 3, 7),
  (0, 1, 4, 7),
  (1, 1, 4, 7),
  (2, 1, 4, 7),
  (1, 1, 9, 6),
  (0, 0, 1, 8),
  (1, 0, 1, 8),
  (2, 0, 1, 8),
  (1, 0, 3, 8),
  (2, 0, 3, 8),
  (0, 1, 2, 8),
  (1, 1, 2, 8),
  (2, 1, 2, 8),
  (0, 1, 3, 8),
  (1, 1, 3, 8),
  (2, 1, 3, 8),
  (0, 1, 4, 8),
  (1, 1, 4, 8),
  (2, 1, 4, 8),
  (0, 1, 10, 7),
  (1, 1, 10, 7),
  (0, 2, 5, 6),
  (0, 0, 1, 9),
  (1, 0, 1, 9),
  (2, 0, 1, 9),
  (1, 0, 3, 9),
  (2, 0, 3, 9),
  (0, 1, 2, 9),
  (1, 1, 2, 9),
  (2, 1, 2, 9),
  (0, 1, 3, 9),
  (1, 1, 3, 9),
  (2, 1, 3, 9),
  (0, 1, 4, 9),
  (1, 1, 4, 9),
  (2, 1, 4, 9),
  (2, 2, 5, 7),
  (0, 2, 8, 5),
  (1, 2, 8, 5),
  (0, 1, 6, 9),
  (1, 1, 6, 9),
  (0, 0, 1, 10),
  (1, 0, 1, 10),
  (2, 0, 1, 10),
  (1, 0, 3, 10),
  (2, 0, 3, 10),
  (0, 1, 2, 10),
  (1, 1, 2, 10),
  (2, 1, 2, 10),
  (0, 1, 3, 10),
  (1, 1, 3, 10),
  (2, 1, 3, 10),
  (0, 1, 4, 10),
  (1, 1, 4, 10),
  (2, 1, 4, 10),
  (0, 2, 10, 5),
  (1, 2, 10, 5),
  (0, 1, 12, 9),
  (0, 1, 6, 10),
  (1, 1, 6, 10),
  (2, 1, 6, 10),
  (0, 2, 8, 7),
  (0, 0, 1, 11),
  (1, 0, 1, 11),
  (2, 0, 1, 11),
  (1, 0, 3, 11),
  (2, 0, 3, 11),
  (0, 1, 2, 11),
  (1, 1, 2, 11),
  (2, 1, 2, 11),
  (0, 1, 3, 11),
  (1, 1, 3, 11),
  (2, 1, 3, 11),
  (0, 1, 4, 11),
  (1, 1, 4, 11),
  (2, 1, 4, 11),
  (0, 1, 12, 10),
  (1, 1, 12, 10),
  (2, 1, 12, 10),
  (0, 1, 6, 11),
  (1, 1, 6, 11),
  (2, 1, 6, 11),
  (0, 2, 14, 4),
  (1, 2, 14, 4),
  (0, 2, 7, 9),
  (0, 0, 1, 12),
  (1, 0, 1, 12),
  (2, 0, 1, 12),
  (1, 0, 3, 12),
  (2, 0, 3, 12),
  (0, 1, 2, 12),
  (1, 1, 2, 12),
  (2, 1, 2, 12),
  (0, 1, 3, 12),
  (1, 1, 3, 12),
  (2, 1, 3, 12),
  (0, 1, 4, 12),
  (1, 1, 4, 12),
  (2, 1, 4, 12),
  (2, 1, 12, 11),
  (0, 2, 16, 4),
  (1, 2, 16, 4),
  (0, 1, 6, 12),
  (1, 1, 6, 12),
  (2, 1, 6, 12),
  (2, 2, 7, 10),
  (0, 2, 5, 11),
  (1, 2, 5, 11),
  (0, 1, 8, 12),
  (1, 1, 8, 12),
  (0, 0, 1, 13),
  (1, 0, 1, 13),
  (2, 0, 1, 13),
  (1, 0, 3, 13),
  (2, 0, 3, 13),
  (0, 1, 2, 13),
  (1, 1, 2, 13),
  (2, 1, 2, 13),
  (0, 1, 3, 13),
  (1, 1, 3, 13),
  (2, 1, 3, 13),
  (0, 1, 4, 13),
  (1, 1, 4, 13),
  (2, 1, 4, 13),
  (0, 2, 7, 11),
  (1, 2, 7, 11),
  (2, 2, 7, 11),
  (0, 1, 6, 13),
  (1, 1, 6, 13),
  (2, 1, 6, 13),
  (1, 2, 5, 12),
  (2, 2, 5, 12),
  (2, 2, 10, 10),
  (0, 1, 8, 13),
  (1, 1, 8, 13),
  (2, 2, 8, 11),
  (0, 1, 9, 13),
  (0, 0, 1, 14),
  (1, 0, 1, 14),
  (2, 0, 1, 14),
  (1, 0, 3, 14),
  (2, 0, 3, 14),
  (0, 1, 2, 14),
  (1, 1, 2, 14),
  (2, 1, 2, 14),
  (0, 1, 3, 14),
  (1, 1, 3, 14),
  (2, 1, 3, 14),
  (0, 1, 4, 14),
  (1, 1, 4, 14),
  (2, 1, 4, 14),
  (0, 2, 10, 11),
  (1, 2, 10, 11),
  (2, 2, 10, 11),
  (0, 1, 6, 14),
  (1, 1, 6, 14),
  (2, 1, 6, 14),
  (1, 2, 8, 12),
  (2, 2, 8, 12),
  (2, 2, 13, 10),
  (0, 1, 8, 14),
  (1, 1, 8, 14),
  (2, 2, 24, 2),
  (0, 1, 9, 14),
  (1, 1, 9, 14),
  (2, 1, 9, 14),
  (0, 0, 1, 15),
  (1, 0, 1, 15),
  (2, 0, 1, 15),
  (1, 0, 3, 15),
  (2, 0, 3, 15),
  (0, 1, 2, 15),
  (1, 1, 2, 15),
  (2, 1, 2, 15),
  (0, 1, 3, 15),
  (1, 1, 3, 15),
  (2, 1, 3, 15),
  (0, 1, 4, 15),
  (1, 1, 4, 15),
  (2, 1, 4, 15),
  (2, 2, 13, 11),
  (0, 2, 5, 14),
  (1, 2, 5, 14),
  (0, 1, 6, 15),
  (1, 1, 6, 15),
  (2, 1, 6, 15),
  (2, 2, 16, 10),
  (0, 2, 14, 11),
  (1, 2, 14, 11),
  (0, 1, 8, 15),
  (1, 1, 8, 15),
  (1, 2, 6, 14),
  (0, 1, 9, 15),
  (1, 1, 9, 15),
  (2, 1, 9, 15),
  (0, 1, 10, 15),
  (1, 1, 10, 15),
  (0, 0, 1, 16),
  (1, 0, 1, 16),
  (2, 0, 1, 16),
  (1, 0, 3, 16),
  (2, 0, 3, 16),
  (0, 1, 2, 16),
  (1, 1, 2, 16),
  (2, 1, 2, 16),
  (0, 1, 3, 16),
  (1, 1, 3, 16),
  (2, 1, 3, 16),
  (0, 1, 4, 16),
  (1, 1, 4, 16),
  (2, 1, 4, 16),
  (1, 2, 5, 15),
  (2, 2, 5, 15),
  (2, 2, 30, 1),
  (0, 1, 6, 16),
  (1, 1, 6, 16),
  (2, 1, 6, 16),
  (0, 2, 9, 14),
  (1, 2, 9, 14),
  (0, 2, 6, 15),
  (0, 1, 8, 16),
  (1, 1, 8, 16),
  (2, 2, 24, 8),
  (0, 1, 9, 16),
  (1, 1, 9, 16),
  (2, 1, 9, 16),
  (0, 1, 10, 16),
  (1, 1, 10, 16),
  (0, 2, 7, 15),
  (1, 2, 7, 15),
  (0, 0, 1, 17),
  (1, 0, 1, 17),
  (2, 0, 1, 17),
  (1, 0, 3, 17),
  (2, 0, 3, 17),
  (0, 1, 2, 17),
  (1, 1, 2, 17),
  (2, 1, 2, 17),
  (0, 1, 3, 17),
  (1, 1, 3, 17),
  (2, 1, 3, 17),
  (0, 1, 4, 17),
  (1, 1, 4, 17),
  (2, 1, 4, 17),
  (0, 2, 12, 14),
  (1, 2, 12, 14),
  (0, 2, 9, 15),
  (0, 1, 6, 17),
  (1, 1, 6, 17),
  (2, 1, 6, 17),
  (0, 2, 6, 16),
  (1, 2, 6, 16),
  (2, 2, 6, 16),
  (0, 1, 8, 17),
  (1, 1, 8, 17),
  (0, 2, 10, 15),
  (0, 1, 9, 17),
  (1, 1, 9, 17),
  (2, 1, 9, 17),
  (0, 1, 10, 17),
  (1, 1, 10, 17),
  (2, 2, 7, 16),
  (0, 2, 14, 14),
  (1, 2, 14, 14),
  (0, 2, 20, 12),
  (0, 0, 1, 18),
  (1, 0, 1, 18)
]
def valid (j : ℕ) : Prop :=
  let z := cert.getD j (0,0,0,0)
  0 ≤ z.1 ∧ z.1 ≤ 2 ∧ 0 < z.2.2.2 ∧
    (j : ℤ)+2 = z.1 + Q z.2.1 * z.2.2.1 + z.2.2.2 ^ 2 ∧ ok z.1 (Q z.2.1) z.2.2.1
instance (j : ℕ) : Decidable (valid j) := by
  unfold valid ok rule V U
  dsimp only
  split <;> infer_instance
theorem certified : ∀ j : Fin 325, valid j.val := by decide +kernel

def represented (t : ℤ) : Prop := ∃ a ∈ A, ∃ n : ℤ, 0 < n ∧ t = a + n^2
theorem small (t : ℤ) (lo : 2 ≤ t) (hi : t ≤ 326) : represented t := by
  let j : Fin 325 := ⟨(t-2).toNat,by omega⟩
  have he : (j.val : ℤ)+2=t := by dsimp [j]; omega
  have h := certified j
  unfold valid at h
  let z := cert.getD j.val (0,0,0,0)
  obtain ⟨l,u,n,e,hz⟩ := h
  refine ⟨z.1+Q z.2.1*z.2.2.1,⟨z.1,l,u,z.2.1,z.2.2.1,by ring,hz⟩,z.2.2.2,n,he.symm.trans e⟩
end Squares
end

/- SquareComplements.Roots -/
section
namespace Squares
set_option maxHeartbeats 1500000
theorem lift (T : ℤ) (ht : T % 3 = 1) (k : ℕ) :
    ∃ r d : ℤ, 0 < r ∧ r < Q (k+1) ∧ r % 3 ≠ 0 ∧ T = r^2 + Q (k+1)*d := by
  induction k with
  | zero =>
    refine ⟨1,T/3,by decide,by decide,by decide,?_⟩
    change T = 1 + 3*(T/3)
    omega
  | succ k ih =>
    obtain ⟨r,d,hr,hu,hmod,e⟩ := ih
    have hm := qm k
    have choose : ∃ j : ℤ, 0 ≤ j ∧ j ≤ 2 ∧ (d - 2*r*j - Q (k+1)*j^2)%3 = 0 := by
      by_cases h0 : d%3 = 0
      · exact ⟨0, by decide, by decide, by simp [h0]⟩
      by_cases h1 : (d-2*r-Q (k+1))%3 = 0
      · exact ⟨1, by decide, by decide, by simpa using h1⟩
      exact ⟨2,by decide,by decide,by norm_num only; grind⟩
    obtain ⟨j,hj0,hj2,hj⟩ := choose
    let q := Q (k+1)
    let a := d-2*r*j-q*j^2
    have hx : 3*(a/3) = a := by change a % 3 = 0 at hj; omega
    have hp : 0 < q := qp _
    have hh : q % 3 = 0 := by dsimp [q]; omega
    have hz : (j*q)%3=0 := by rw [Int.mul_emod,hh]; simp
    rw [qs (k+1)]
    refine ⟨r+j*q,a/3,by nlinarith,by dsimp [q] at *; nlinarith,by omega,?_⟩
    calc
      T = (r+j*q)^2 + q*a := by rw [e]; dsimp [a,q]; ring
      _ = _ := by change _ = _ + 3*q*(a/3); linear_combination -q * hx

theorem smallRoot (T : ℤ) (ht : T%3 = 1) (k : ℕ) :
    ∃ r d : ℤ, 0 < r ∧ 2*r ≤ Q (k+1) ∧ r%3 ≠ 0 ∧ T = r^2 + Q (k+1)*d := by
  obtain ⟨r,d,hr,hu,hm,e⟩ := lift T ht k
  have := qm k
  by_cases hs : 2*r ≤ Q (k+1)
  · exact ⟨r,d,hr,hs,hm,e⟩
  exact ⟨Q (k+1)-r,d-Q (k+1)+2*r,by omega,by omega,by omega,by rw [e]; ring⟩

def hit (i T : ℤ) : Prop := ∃ n : ℤ, 0 < n ∧ center i (T-n^2)

theorem shift {i T r d l : ℤ} {k : ℕ} (j : ℤ) (hm : Q k % 6 = 3)
    (hr : r % 3 ≠ 0) (e : T = r^2 + (l*Q k)*d)
    (hd : 0 < l*d-2*r*j-Q k*j^2)
    (ho : rule i (Q k) (l*d-2*r*j-Q k*j^2)) : hit i T := by
  have hm' : Q k % 3 = 0 := by omega
  have hj : (j*Q k)%3=0 := by rw [Int.mul_emod,hm']; simp
  have hn : r+j*Q k ≠ 0 := by omega
  have h := descend i k _ hd ho
  have he : T - (r+j*Q k)^2 = Q k*(l*d-2*r*j-Q k*j^2) := by rw [e]; ring
  by_cases hpos : 0 < r+j*Q k
  · exact ⟨_,hpos,he.symm ▸ h⟩
  refine ⟨-(r+j*Q k),by omega,?_⟩
  rw [neg_sq,he]; exact h
end Squares
end

/- SquareComplements.Cover -/
section
namespace Squares
set_option maxHeartbeats 4000000

private theorem signChoice {q d r : ℤ} (hq : q%6=3) (hr : r%3≠0) (hd : d%3≠0) :
    (d-2*r-q)%3=0 ∨ (d+2*r-q)%3=0 := by grind
private theorem changeDigit {q d r : ℤ} (hq : q%6=3) (hr : r%3≠0) (hd : d%3=2) :
    (d+2*r-q)%3=0 ∨ (d+2*r-q)%3=1 := by grind

theorem chooseRoot (i T r d q p m : ℤ) (hr : 0 < r) (hs : 2*r ≤ q) (hm : r%3≠0)
    (eq : T = r^2 + q*d) (lo : 4*q*q < 9*T) (hi : T ≤ 4*q*q)
    (hq : q%6=3) (hp : p%6=3) (hn : m%6=3) (eqp : q=3*p) (epm : p=3*m)
    (s : ∀ j : ℤ, 0 < d-2*r*j-q*j^2 → rule i q (d-2*r*j-q*j^2) → hit i T)
    (u : ∀ j : ℤ, 0 < 3*d-2*r*j-p*j^2 → rule i p (3*d-2*r*j-p*j^2) → hit i T)
    (w : ∀ j : ℤ, 0 < 9*d-2*r*j-m*j^2 → rule i m (9*d-2*r*j-m*j^2) → hit i T) :
    hit i T := by
  have hpos : 0 < q := by omega
  have hd : 0 < d := by nlinarith [mul_nonneg (show 0 ≤ q-2*r by omega) (show 0 ≤ q+2*r by omega)]
  have top : d ≤ 4*q := by nlinarith [sq_nonneg r]
  have top' : 4*(d-q+2*r) ≤ 15*q := by nlinarith [sq_nonneg (q-2*r)]
  have low : 3*d-p-2*r ≤ 0 → d-q+2*r > 0 := by
    intro hh
    have hx : q < 3*r := by
      by_contra! h
      have hhh : 9*d - q - 6*r ≤ 0 := by omega
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hhh hpos.le,mul_nonneg (show 0 ≤ q-3*r by omega) (show 0 ≤ q+r by omega)]
    nlinarith [mul_pos (show 0 < 3*r-q by omega) (show 0 < 5*q-3*r by omega)]
  clear lo hi eq
  by_cases vi : i=2
  · simp only [rule,if_pos vi,V] at s
    by_cases h1 : d ≤ q ∨ d%3=0 ∨ (d%3=1 ∧ d≤2*q)
    · apply s 0 <;> norm_num only <;> omega
    by_cases h2 : d ≤ 2*q
    · have hh := changeDigit hq hm (show d%3=2 by omega)
      apply s (-1) <;> norm_num only <;> omega
    rcases signChoice hq hm (show d%3 ≠ 0 by omega) with h|h
    · apply s 1 <;> norm_num only <;> omega
    · apply s (-1) <;> norm_num only <;> omega
  simp only [rule,if_neg vi,U] at s u w
  by_cases ev : d%2=0
  · by_cases h1 : 117*d ≤ 440*q ∨ d%6=0
    · apply s 0 <;> norm_num only <;> omega
    by_cases h2 : 4*q < d+4*r
    · apply s (-2) <;> norm_num only <;> omega
    have ne : d%3≠0 := by omega
    rcases signChoice hq hm ne with h|h
    · have hh : (d-2*r-q)%6=3 := by grind
      apply s 1 <;> norm_num only <;> omega
    · have hh : (d+2*r-q)%6=3 := by grind
      apply s (-1) <;> norm_num only <;> omega
  by_cases h1 : 5*q ≤ 9*d
  · by_cases h2 : d ≤ q
    · apply s 0 <;> norm_num only <;> omega
    · apply s (-1) <;> norm_num only <;> omega
  by_cases h2 : 3*d-p-2*r ≤ 0
  · have := low h2
    apply s (-1) <;> norm_num only <;> omega
  by_cases h3 : 117*(3*d-p-2*r) ≤ 440*p
  · apply u 1 <;> norm_num only <;> omega
  by_cases h4 : 5*p ≤ 9*(3*d-4*r-4*p)
  · apply u 2 <;> norm_num only <;> omega
  · apply w (-7) <;> norm_num only <;> omega

theorem big (i T : ℤ) (ht : 324 < T) (hm : T%3=1) : hit i T := by
  obtain ⟨k,lo,hi⟩ := scale T (by omega)
  match k with
  | 0 | 1 | 2 => norm_num [Q] at hi; omega
  | k+3 =>
    obtain ⟨r,d,hr,hs,hu,eq⟩ := smallRoot T hm (k+2)
    apply chooseRoot i T r d (Q (k+3)) (Q (k+2)) (Q (k+1)) hr hs hu eq lo hi
      (qm _) (qm _) (qm _) (qs _) (qs _)
    · intro j
      simpa only [one_mul] using shift (i:=i) (d:=d) (l:=1) j (qm (k+2)) hu
        (show T = r^2 + 1*Q (k+3)*d by rw [one_mul]; exact eq)
    · intro j
      exact shift (i:=i) (d:=d) (l:=3) j (qm (k+1)) hu (by rw [← qs]; exact eq)
    · intro j
      exact shift (i:=i) (d:=d) (l:=9) j (qm k) hu
        (by rw [eq,qs (k+2),qs (k+1)]; ring)
end Squares
end

/- SquareComplements.Coverage -/
section
namespace Squares
theorem coverage (t : ℤ) (h : 2 ≤ t) : represented t := by
  by_cases s : t ≤ 326
  · exact small t h s
  let i := (t-1)%3
  have hi : 0 ≤ i ∧ i ≤ 2 := by unfold i; omega
  obtain ⟨n,hn,hc⟩ := big i (t-i) (by omega) (by unfold i; omega)
  refine ⟨t-n^2,⟨i,hi.1,hi.2,?_⟩,n,hn,by ring⟩
  rw [show t-n^2-i=t-i-n^2 by ring]
  exact hc
#print axioms coverage
end Squares
end

/- SquareComplements.Digits -/
section
open Finset
namespace Squares
set_option maxHeartbeats 1800000
-- An arithmetic progression cut out by L < 117*d ≤ H and d ≤ D.
def block (m r L H D : ℤ) : Finset ℤ :=
  (Ioc ((L-117*r)/(117*m)) ((min H (117*D)-117*r)/(117*m))).image (fun x => m*x+r)
def width (L H D : ℤ) := max 0 (min H (117*D)-L)
theorem bmem (m r L H D d : ℤ) (hm : m=2 ∨ m=3 ∨ m=6) (hr : 0 ≤ r ∧ r < m) :
    d ∈ block m r L H D ↔ d % m = r ∧ L < 117*d ∧ 117*d ≤ H ∧ d ≤ D := by
  simp only [block,mem_image,mem_Ioc]
  constructor
  · rintro ⟨x,⟨lo,hi⟩,rfl⟩
    rcases hm with rfl|rfl|rfl <;> omega
  · intro h
    refine ⟨d/m,?_⟩
    rcases hm with rfl|rfl|rfl <;> omega
theorem bcount (m r L H D e : ℤ) (hm : m=2 ∨ m=3 ∨ m=6) (he : 0 ≤ e ∧ e ≤ 1) :
    width L H D - 704 ≤ 117*m*((block m r (L-e) H D).card:ℤ) ∧
    117*m*((block m r (L-e) H D).card:ℤ) ≤ width L H D + 704 := by
  have hinj : Function.Injective (fun x : ℤ => m*x+r) := by
    intro x y heq
    dsimp at heq
    rcases hm with rfl|rfl|rfl <;> omega
  unfold block width
  rw [card_image_of_injective _ hinj, Int.card_Ioc]
  rcases hm with rfl|rfl|rfl <;> omega

def du (q D : ℤ) : Finset ℤ :=
  block 2 0 (52*q) (440*q) D ∪ block 6 0 (440*q) (468*q) D ∪
  block 2 1 (65*q-1) (117*q) D ∪ block 6 3 (309*q-1) (351*q) D
def dv (q D : ℤ) : Finset ℤ :=
  block 3 0 (52*q) (468*q) D ∪ block 3 1 (52*q) (234*q) D ∪ block 3 2 (52*q) (117*q) D
def digits (i q D : ℤ) := if i=2 then dv q D else du q D
theorem memd (i q D d : ℤ) (hp : 0 < q) :
    d ∈ digits i q D ↔ d ≤ D ∧ ok i q d := by
  unfold digits ok rule
  split
  · simp only [dv,mem_union,bmem 3 0 _ _ _ _ (by decide) (by decide), bmem 3 1 _ _ _ _ (by decide) (by decide), bmem 3 2 _ _ _ _ (by decide) (by decide),V]
    omega
  · simp only [du,mem_union,bmem 2 0 _ _ _ _ (by decide) (by decide), bmem 2 1 _ _ _ _ (by decide) (by decide), bmem 6 0 _ _ _ _ (by decide) (by decide), bmem 6 3 _ _ _ _ (by decide) (by decide),U]
    omega

def P (q D : ℤ) :=
  2053*q + 6*width (52*q) (440*q) D + 2*width (440*q) (468*q) D +
  6*width (65*q) (117*q) D + 2*width (309*q) (351*q) D +
  2*width (52*q) (468*q) D + 2*width (52*q) (234*q) D + 2*width (52*q) (117*q) D

theorem dcount (q D : ℤ) (_hp : 0 < q) :
    let n : ℤ := 2*(du q D).card + (dv q D).card
    P q D - 16000 ≤ 2053*q + 702*n ∧ 2053*q + 702*n ≤ P q D + 16000 := by
  have a := bcount 2 0 (52*q) (440*q) D 0 (by decide) (by decide)
  have b := bcount 6 0 (440*q) (468*q) D 0 (by decide) (by decide)
  have c := bcount 2 1 (65*q) (117*q) D 1 (by decide) (by decide)
  have d := bcount 6 3 (309*q) (351*q) D 1 (by decide) (by decide)
  have e := bcount 3 0 (52*q) (468*q) D 0 (by decide) (by decide)
  have f := bcount 3 1 (52*q) (234*q) D 0 (by decide) (by decide)
  have g := bcount 3 2 (52*q) (117*q) D 0 (by decide) (by decide)
  simp only [sub_zero] at a b e f g
  unfold du dv P
  dsimp only
  repeat' rw [card_union_of_disjoint]
  all_goals first | omega | (rw [Finset.disjoint_left]; intro x hx hy; simp only [mem_union,bmem 2 0 _ _ _ _ (by decide) (by decide), bmem 2 1 _ _ _ _ (by decide) (by decide), bmem 6 0 _ _ _ _ (by decide) (by decide), bmem 6 3 _ _ _ _ (by decide) (by decide), bmem 3 0 _ _ _ _ (by decide) (by decide), bmem 3 1 _ _ _ _ (by decide) (by decide), bmem 3 2 _ _ _ _ (by decide) (by decide)] at hx hy; omega)
end Squares
end

/- SquareComplements.Count -/
section
namespace Squares
open Finset
set_option maxHeartbeats 1800000
def row (k : ℕ) (i D : ℤ) := (digits i (Q k) D).image (fun d => i+Q k*d)
def layer (k : ℕ) (D : ℤ) := row k 0 D ∪ row k 1 D ∪ row k 2 D
def prior : ℕ → Finset ℤ
  | 0 => ∅
  | k+1 => prior k ∪ layer (k+1) (4*Q (k+1))

theorem rowmem (a i D : ℤ) (k : ℕ) :
    a ∈ row k i D ↔ ∃ d, d ≤ D ∧ ok i (Q k) d ∧ a=i+Q k*d := by
  simp only [row,mem_image,memd _ _ _ _ (qp k)]
  constructor
  · rintro ⟨d,⟨h,z⟩,e⟩; exact ⟨d,h,z,e.symm⟩
  · rintro ⟨d,h,z,e⟩; exact ⟨d,⟨h,z⟩,e.symm⟩

theorem laymem (a D : ℤ) (k : ℕ) :
    a ∈ layer k D ↔ ∃ i d, 0 ≤ i ∧ i ≤ 2 ∧ d ≤ D ∧ ok i (Q k) d ∧ a=i+Q k*d := by
  simp only [layer,mem_union,rowmem]
  constructor
  · rintro ((⟨d,h,z,e⟩|⟨d,h,z,e⟩)|⟨d,h,z,e⟩)
    · exact ⟨0,d,by decide,by decide,h,z,e⟩
    · exact ⟨1,d,by decide,by decide,h,z,e⟩
    · exact ⟨2,d,by decide,by decide,h,z,e⟩
  · rintro ⟨i,d,l,h,hd,z,e⟩
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact Or.inl (.inl ⟨_,hd,z,e⟩)
    · exact Or.inl (.inr ⟨_,hd,z,e⟩)
    · exact Or.inr ⟨_,hd,z,e⟩

theorem priormem (a : ℤ) (k : ℕ) :
    a ∈ prior k ↔ ∃ j, 1 ≤ j ∧ j ≤ k ∧ a ∈ layer j (4*Q j) := by
  induction k with
  | zero =>
    simp only [prior,notMem_empty,false_iff]
    rintro ⟨j,h,g,_⟩; omega
  | succ k ih =>
    rw [prior,mem_union,ih]
    constructor
    · rintro (⟨j,l,h,e⟩|e)
      · exact ⟨j,l,by omega,e⟩
      · exact ⟨k+1,by omega,le_rfl,e⟩
    · rintro ⟨j,l,h,e⟩
      by_cases t : j=k+1
      · exact .inr (t ▸ e)
      · exact .inl ⟨j,l,by omega,e⟩

theorem uniq {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) {i t d e : ℤ}
    (l : 0 ≤ i) (h : i ≤ 2) (l' : 0 ≤ t) (h' : t ≤ 2)
    (he : i+Q j*d = t+Q k*e) : i=t := by
  cases j with
  | zero => omega
  | succ j =>
    cases k with
    | zero => omega
    | succ k => rw [qs,qs,mul_assoc 3,mul_assoc 3] at he; omega

theorem monoQ {j k : ℕ} (h : j ≤ k) : Q j ≤ Q k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => have := qp k; rw [qs]; omega

theorem bandBound {j k : ℕ} (h : j < k) {i d : ℤ} (ho : ok i (Q k) d) :
    4*Q j*Q j < Q k*d := by
  have hl := monoQ (show j+1 ≤ k by omega)
  rw [qs] at hl
  have h1 := (bounds (qp k) ho).2.1
  nlinarith [mul_lt_mul_of_pos_left h1 (qp k), mul_nonneg
    (show 0 ≤ Q k - 3*Q j by omega) (show 0 ≤ Q k + 3*Q j by have := qp j; omega)]

theorem rowSep {k : ℕ} (hk : 1 ≤ k) {i j D : ℤ}
    (hi : 0 ≤ i ∧ i ≤ 2) (hj : 0 ≤ j ∧ j ≤ 2) (ne : i ≠ j) :
    Disjoint (row k i D) (row k j D) := by
  rw [disjoint_left]
  intro a h g
  obtain ⟨d,_,_,hd⟩ := (rowmem ..).mp h
  obtain ⟨e,_,_,he⟩ := (rowmem ..).mp g
  exact ne (uniq hk hk hi.1 hi.2 hj.1 hj.2 (hd.symm.trans he))

theorem priorSep (k : ℕ) (D : ℤ) : Disjoint (prior k) (layer (k+1) D) := by
  rw [disjoint_left]
  intro a h g
  obtain ⟨j,hj,hl,hm⟩ := (priormem ..).mp h
  obtain ⟨i,d,l,u,v,_,e⟩ := (laymem ..).mp hm
  obtain ⟨t,b,l',u',_,o',e'⟩ := (laymem ..).mp g
  have et := uniq hj (by omega) l u l' u' (e.symm.trans e')
  have := bandBound (show j < k+1 by omega) o'
  nlinarith [mul_le_mul_of_nonneg_left v (qp j).le]

theorem laycard (k : ℕ) (D : ℤ) (hk : 1 ≤ k) :
    ((layer k D).card:ℤ) = 2*(du (Q k) D).card + (dv (Q k) D).card := by
  have ri (i : ℤ) : (row k i D).card = (digits i (Q k) D).card := by
    apply card_image_of_injective
    intro x y e
    exact mul_left_cancel₀ (qp k).ne' (add_left_cancel e)
  have a : Disjoint (row k 0 D) (row k 1 D) := rowSep hk (by decide) (by decide) (by decide)
  have b : Disjoint (row k 0 D) (row k 2 D) := rowSep hk (by decide) (by decide) (by decide)
  have c : Disjoint (row k 1 D) (row k 2 D) := rowSep hk (by decide) (by decide) (by decide)
  unfold layer
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨b,c⟩),card_union_of_disjoint a,ri,ri,ri]
  simp [digits]; omega

theorem full (q : ℤ) (hp : 0 < q) : P q (4*q) = 6159*q := by unfold P width; omega
theorem peak (q : ℤ) (hp : 0 < q) : P q q = 3145*q := by unfold P width; omega

theorem cum (k : ℕ) :
    let n := ((prior k).card:ℤ)
    2053*Q (k+1) - 16000*(k+1:ℤ) ≤ 702*n ∧
    702*n ≤ 2053*Q (k+1) + 16000*(k+1:ℤ) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := dcount (Q (k+1)) (4*Q (k+1)) (qp _)
    rw [full _ (qp _)] at h
    dsimp only at ih h ⊢
    rw [prior,card_union_of_disjoint (priorSep ..), Nat.cast_add (prior k).card,laycard _ _ (by omega),qs (k+1)]
    omega
end Squares
end

/- SquareComplements.Peaks -/
section
namespace Squares
set_option maxHeartbeats 1800000
-- On each piece use the squares of the two endpoint distances and their product.
theorem shape (q D : ℤ) (hq : 0 < q) (hl : 4*q ≤ 9*D) (hu : D ≤ 4*q) :
    P q D ^ 2 ≤ 3145^2 * (q*D) := by
  by_cases h0 : 117*D ≤ 65*q
  · have he : P q D = 1429*q + 1404*D := by unfold P width; omega
    rw [he]
    have u : 0 ≤ 117*D-52*q := by omega
    have v : 0 ≤ 65*q-117*D := by omega
    linarith only [sq_nonneg (117*D-52*q),sq_nonneg (65*q-117*D),mul_nonneg u v]
  by_cases h1 : 117*D ≤ 117*q
  · have he : P q D = 1039*q + 2106*D := by unfold P width; omega
    rw [he]
    have u : 0 ≤ 117*D-65*q := by omega
    have v : 0 ≤ 117*q-117*D := by omega
    linarith only [sq_nonneg (117*D-65*q),sq_nonneg (117*q-117*D),mul_nonneg u v]
  by_cases h2 : 117*D ≤ 234*q
  · have he : P q D = 1975*q + 1170*D := by unfold P width; omega
    rw [he]
    have u : 0 ≤ 117*D-117*q := by omega
    have v : 0 ≤ 234*q-117*D := by omega
    linarith only [sq_nonneg (117*D-117*q),sq_nonneg (234*q-117*D),mul_nonneg u v]
  by_cases h3 : 117*D ≤ 309*q
  · have he : P q D = 2443*q + 936*D := by unfold P width; omega
    rw [he]
    have u : 0 ≤ 117*D-234*q := by omega
    have v : 0 ≤ 309*q-117*D := by omega
    linarith only [sq_nonneg (117*D-234*q),sq_nonneg (309*q-117*D),mul_nonneg u v]
  by_cases h4 : 117*D ≤ 351*q
  · have he : P q D = 1825*q + 1170*D := by unfold P width; omega
    rw [he]
    have u : 0 ≤ 117*D-309*q := by omega
    have v : 0 ≤ 351*q-117*D := by omega
    linarith only [sq_nonneg (117*D-309*q),sq_nonneg (351*q-117*D),mul_nonneg u v]
  by_cases h5 : 117*D ≤ 440*q
  · have he : P q D = 2527*q + 936*D := by unfold P width; omega
    rw [he]
    have u : 0 ≤ 117*D-351*q := by omega
    have v : 0 ≤ 440*q-117*D := by omega
    linarith only [sq_nonneg (117*D-351*q),sq_nonneg (440*q-117*D),mul_nonneg u v]
  by_cases h6 : 117*D ≤ 468*q
  · have he : P q D = 4287*q + 468*D := by unfold P width; omega
    rw [he]
    have u : 0 ≤ 117*D-440*q := by omega
    have v : 0 ≤ 468*q-117*D := by omega
    linarith only [sq_nonneg (117*D-440*q),sq_nonneg (468*q-117*D),mul_nonneg u v]
  omega
end Squares
end

/- SquareComplements.Prefix -/
section
open Finset
namespace Squares
open scoped Classical
set_option maxHeartbeats 1800000

noncomputable def initial (N : ℤ) := (Icc 1 N).filter (fun a => a ∈ A)
noncomputable def count (N : ℤ) : ℤ := (initial N).card
def partialSet (k : ℕ) (D : ℤ) := prior k ∪ layer (k+1) D

theorem pcount (k : ℕ) (D : ℤ) :
    let q := Q (k+1)
    let n : ℤ := (partialSet k D).card
    P q D - 16000*(k+2:ℤ) ≤ 702*n ∧
    702*n ≤ P q D + 16000*(k+2:ℤ) := by
  have h := dcount (Q (k+1)) D (qp _)
  have c := cum k
  dsimp only [partialSet] at *
  rw [card_union_of_disjoint (priorSep ..),Nat.cast_add (prior k).card,laycard _ _ (by omega)]
  omega

theorem upperInc (N D : ℤ) (k : ℕ) (hx : N ≤ 4*Q (k+1)*Q (k+1))
    (hd : N ≤ Q (k+1)*D) : initial N ⊆ Icc 1 6 ∪ partialSet k D := by
  intro a ha
  obtain ⟨h,hm⟩ := mem_filter.mp ha
  obtain ⟨lo,hi⟩ := mem_Icc.mp h
  obtain ⟨i,l,u,j,d,e,o⟩ := hm
  have eq : a=i+Q j*d := by omega
  have b := bounds (qp j) o
  rw [mem_union]
  by_cases h0 : j=0
  · subst j
    change a=i+1*d at eq
    change 0 < d ∧ 4*1 < 9*d ∧ d ≤ 4*1 at b
    exact Or.inl (mem_Icc.mpr ⟨lo,by omega⟩)
  right
  unfold partialSet
  rw [mem_union]
  rcases lt_trichotomy j (k+1) with hj|hj|hj
  · exact .inl ((priormem ..).mpr ⟨j,by omega,by omega,(laymem ..).mpr ⟨i,d,l,u,b.2.2,o,eq⟩⟩)
  · subst j
    have dle : d ≤ D := le_of_mul_le_mul_left (by omega : Q (k+1)*d ≤ Q (k+1)*D) (qp _)
    exact .inr ((laymem ..).mpr ⟨i,d,l,u,dle,o,eq⟩)
  · have := bandBound hj o
    omega

theorem layerInc (j : ℕ) (D N : ℤ) (hx : Q j*D+2 ≤ N) :
    layer j D ⊆ initial N := by
  intro a ha
  obtain ⟨i,d,l,u,hd,o,e⟩ := (laymem ..).mp ha
  have hx' := mul_le_mul_of_nonneg_left hd (qp j).le
  have h : a ∈ A := ⟨i,l,u,j,d,by omega,o⟩
  have := pos h
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h⟩

theorem lowerInc (k : ℕ) :
    partialSet k (Q (k+1)) ⊆ initial (Q (k+1)^2+2) := by
  intro a ha
  rcases mem_union.mp ha with h|h
  · obtain ⟨j,_,hj,b⟩ := (priormem ..).mp h
    have l := monoQ hj
    apply layerInc j _ _ _ b
    rw [qs]; nlinarith [qp j,qp k]
  · exact layerInc _ _ _ (by rw [sq]) h

theorem lowerCount (k : ℕ) :
    3145*Q (k+1)-16000*(k+2:ℤ) ≤ 702*count (Q (k+1)^2+2) := by
  have h := (pcount k (Q (k+1))).1
  rw [peak _ (qp _)] at h
  have h' := card_le_card (lowerInc k)
  unfold count
  omega

theorem upperCount (N : ℤ) (hN : 4 < N) :
    ∃ (k : ℕ) (S : ℤ), Q (k+1) ≤ N ∧ 4*Q (k+1)*Q (k+1) < 9*N ∧
      702*count N ≤ S + 20000*(k+2:ℤ) ∧ S^2 ≤ 3145^2*(N+Q (k+1)) := by
  obtain ⟨j,lo,hi⟩ := scale N (by omega)
  cases j with
  | zero => norm_num [Q] at hi; omega
  | succ k =>
    let q := Q (k+1)
    have hp : 0 < q := qp _
    have h3 : 3 ≤ q := by dsimp [q]; rw [qs]; have := qp k; omega
    change 4*q*q < 9*N at lo
    change N ≤ 4*q*q at hi
    let D := -((-N)/q)
    have ld : N ≤ q*D := by dsimp [D]; nlinarith [Int.ediv_mul_le (-N) hp.ne']
    have ud : q*D < N+q := by dsimp [D]; nlinarith [Int.lt_ediv_add_one_mul_self (-N) hp]
    have d1 : 4*q ≤ 9*D := by nlinarith
    have d2 : D ≤ 4*q := by by_contra! h; nlinarith [mul_le_mul_of_nonneg_left (show 4*q+1 ≤ D by omega) hp.le]
    refine ⟨k,P q D,?_,lo,?_,?_⟩
    · change q ≤ N; nlinarith
    · have h := (pcount k D).2
      change 702*((partialSet k D).card:ℤ) ≤ P q D + _ at h
      have h' := (card_le_card (upperInc N D k hi ld)).trans (card_union_le ..)
      rw [Int.card_Icc] at h'
      unfold count
      omega
    · exact (shape q D hp d1 d2).trans (mul_le_mul_of_nonneg_left ud.le (by decide))
end Squares
end

/- SquareComplements.RealBounds -/
section
namespace Squares
open scoped Classical
open Real Filter
set_option maxHeartbeats 2000000
noncomputable def B : ℝ := 3145/702
noncomputable def AX (X : ℝ) : ℝ := count ⌊X⌋
noncomputable def ratio (X : ℝ) : ℝ := AX X / √X

lemma logtwo : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

lemma logK (X : ℝ) (k : ℕ) (h : (Q (k+1):ℝ) ≤ X) :
    (k:ℝ)+1 ≤ 2*log X := by
  have h1 : (3:ℝ)^(k+1) ≤ X := by unfold Q at h; push_cast at h; exact h
  have h2 := log_le_log (by positivity) h1
  rw [log_pow] at h2
  push_cast at h2
  have h3 := logtwo.trans (log_le_log (by norm_num) (show (2:ℝ) ≤ 3 by norm_num))
  nlinarith [mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ k+1 by positivity)]

theorem uniform (X : ℝ) (hx : 1 ≤ X) :
    AX X ≤ B*√X + 300*log (2*X) := by
  have h0 : 0 < X := by linarith
  rw [log_mul (by norm_num) h0.ne']
  unfold AX B
  by_cases hn : 4 < ⌊X⌋
  · obtain ⟨k,S,hk,hj,he,hs⟩ := upperCount ⌊X⌋ hn
    have hn' := Int.floor_le X
    have hq : (Q (k+1):ℝ) ≤ X := (Int.cast_le.mpr hk).trans hn'
    have hsq : 4*(Q (k+1):ℝ)*Q (k+1) < 9*(⌊X⌋:ℝ) := by exact_mod_cast hj
    have hb : (S:ℝ)^2 ≤ 3145^2*((⌊X⌋:ℝ)+Q (k+1)) := by exact_mod_cast hs
    have hS : (S:ℝ) ≤ 3145*(√X+1) := by
      have h4 : (Q (k+1):ℝ) ≤ 2*√X := by
        nlinarith [sq_sqrt h0.le,sqrt_nonneg X]
      nlinarith [sq_sqrt h0.le,sqrt_nonneg X]
    have he' : 702*(count ⌊X⌋:ℝ) ≤ (S:ℝ)+20000*((k:ℝ)+2) := by exact_mod_cast he
    linarith [logK X k hq,logtwo,log_nonneg hx]
  · have hc : count ⌊X⌋ ≤ 4 := by
      have hh : (initial ⌊X⌋).card ≤ (Finset.Icc (1:ℤ) ⌊X⌋).card :=
        Finset.card_filter_le _ _
      rw [Int.card_Icc] at hh
      unfold count; omega
    have hc' : (count ⌊X⌋:ℝ) ≤ 4 := by exact_mod_cast hc
    linarith [logtwo,log_nonneg hx,sqrt_nonneg X]

theorem largePeaks (M : ℝ) : ∃ X : ℝ, M ≤ X ∧ 1 ≤ X ∧
    B*√X ≤ AX X + 300*log (2*X) := by
  obtain ⟨k,hk⟩ := exists_nat_gt M
  have grown : ∀ n : ℕ, (n:ℤ) < Q n := by
    intro n; induction n with
    | zero => decide
    | succ n ih => rw [qs]; omega
  let N := Q (k+1)^2+2
  have hn : Q (k+1) ≤ N := by dsimp [N]; nlinarith [qp (k+1)]
  have lg := grown (k+1)
  have hx : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ N by omega)
  have hm : (k:ℝ) ≤ (N:ℝ) := by exact_mod_cast (show (k:ℤ) ≤ N by omega)
  refine ⟨N,hk.le.trans hm,hx,?_⟩
  have hq : (Q (k+1):ℝ) ≤ (N:ℝ) := by exact_mod_cast hn
  have hs : √(N:ℝ) ≤ (Q (k+1):ℝ) + 1 := by
    have ht : (1:ℝ) ≤ (Q (k+1):ℝ) := by exact_mod_cast (show (1:ℤ) ≤ Q (k+1) by omega)
    rw [sqrt_le_iff]
    dsimp [N]; push_cast; constructor <;> nlinarith
  have he : 3145*(Q (k+1):ℝ)-16000*((k:ℝ)+2) ≤ 702*(count N:ℝ) := by
    exact_mod_cast lowerCount k
  unfold B AX
  rw [Int.floor_intCast,log_mul (by norm_num) (by linarith : (N:ℝ) ≠ 0)]
  linarith [logK N k hq,logtwo,log_nonneg hx]
end Squares
end

/- SquareComplements.Theorem1 -/
section
namespace Squares
open Real Filter
set_option maxHeartbeats 2000000

theorem errorSmall (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, 1 ≤ X ∧ 300*log (2*X) ≤ ε*√X := by
  apply eventually_atTop.mpr
  refine ⟨max 1 (((1200/ε)^2)^2), ?_⟩
  intro X h
  obtain ⟨h1,h2⟩ := max_le_iff.mp h
  have hx : 0 < X := by linarith
  have h4 := sqrt_pos_of_pos (sqrt_pos_of_pos hx)
  have z := le_sqrt_of_sq_le (le_sqrt_of_sq_le h2)
  have b := (div_le_iff₀ hε).mp z
  have h3 := mul_le_mul_of_nonneg_right b h4.le
  have he : √(√X) * ε * √(√X) = ε*√X := by
    rw [show √(√X) * ε * √(√X) = ε*(√(√X))^2 by ring,sq_sqrt (sqrt_nonneg _)]
  rw [he] at h3
  refine ⟨h1,?_⟩
  rw [log_mul (by norm_num) hx.ne']
  have hu := log_le_sub_one_of_pos h4
  rw [log_sqrt (sqrt_nonneg _),log_sqrt hx.le] at hu
  linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

theorem eventualUpper (ε : ℝ) (he : 0 < ε) : ∀ᶠ X in atTop, ratio X ≤ B + ε := by
  apply (errorSmall ε he).mono
  rintro X ⟨h,h'⟩
  apply (div_le_iff₀ (sqrt_pos_of_pos (by linarith : 0 < X))).mpr
  linarith [uniform X h]

theorem exactLimit : limsup ratio atTop = B := by
  apply le_antisymm
  · have h : ∀ᶠ X in atTop, 0 ≤ ratio X := by
      apply Eventually.of_forall
      intro X
      unfold ratio AX count
      positivity
    apply le_of_forall_pos_le_add
    intro ε he
    exact limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop h) (eventualUpper ε he)
  · apply le_limsup_of_le (isBoundedUnder_of_eventually_le (eventualUpper 1 (by norm_num)))
    intro b hb
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨M,hM⟩ := eventually_atTop.mp (hb.and (errorSmall ε he))
    obtain ⟨X,hx,hx',hpeak⟩ := largePeaks M
    obtain ⟨h₁,_,h₂⟩ := hM X hx
    have hp := sqrt_pos_of_pos (show 0 < X by linarith)
    have h₃ := (div_le_iff₀ hp).mp h₁
    apply le_of_mul_le_mul_right _ hp
    linarith

-- The explicit set A is defined in Defs. The count uses all integers
-- from 1 through floor X, and the limit runs over real cutoffs.
theorem theorem_one :
    (∀ a ∈ A, 0 < a) ∧
    (∀ t : ℤ, 2 ≤ t → ∃ a ∈ A, ∃ n : ℤ, 0 < n ∧ t = a + n^2) ∧
    (∀ X : ℝ, 1 ≤ X → AX X ≤ (3145/702)*√X + 300*log (2*X)) ∧
    limsup (fun X : ℝ => AX X / √X) atTop = (3145:ℝ)/702 :=
  ⟨fun _ h => pos h, coverage, uniform, exactLimit⟩
#print axioms theorem_one
end Squares
end

/- SquareComplements.DoubleCount -/
section
namespace Squares
open Finset Filter Real
open scoped Classical
set_option maxHeartbeats 2000000

def complement (S : Set ℤ) : Prop :=
  (∀ a ∈ S, 0 < a) ∧
  ∃ L : ℤ, 0 ≤ L ∧ ∀ t : ℤ, L < t → ∃ a ∈ S, ∃ n : ℤ, 0 ≤ n ∧ t = a + n^2
noncomputable def trunc (S : Set ℤ) (N : ℤ) :=
  (Icc 1 N).filter (fun a => a ∈ S)
noncomputable def R (S : Set ℤ) (X : ℝ) := ((trunc S ⌊X⌋).card:ℝ) / √X

theorem doubleCount (S : Set ℤ) (h : complement S) :
    ∃ L : ℤ, 0 ≤ L ∧ ∀ m : ℕ,
      (m:ℝ)^2 - L ≤ ∑ n ∈ range m, ((trunc S ((m:ℤ)^2-(n:ℤ)^2)).card:ℝ) := by
  obtain ⟨p,L,hl,h⟩ := h
  refine ⟨L,hl,?_⟩
  intro m
  let T (n : ℕ) := (trunc S ((m:ℤ)^2-(n:ℤ)^2)).image (fun a => a+(n:ℤ)^2)
  have inc : Ioc L ((m:ℤ)^2) ⊆ (range m).biUnion T := by
    intro t ht
    obtain ⟨l,u⟩ := mem_Ioc.mp ht
    obtain ⟨a,ha,n,hn,e⟩ := h t l
    have nm : n < (m:ℤ) := by nlinarith [p a ha]
    refine mem_biUnion.mpr ⟨n.toNat,mem_range.mpr (by omega),mem_image.mpr ⟨a,?_,?_⟩⟩
    · unfold trunc
      rw [Int.toNat_of_nonneg hn]
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨p a ha,by linarith⟩,ha⟩
    · rw [Int.toNat_of_nonneg hn,e]
  have hi := (card_le_card inc).trans (card_biUnion_le)
  have H : ((m:ℤ)^2-L).toNat ≤ ∑ n ∈ range m, (trunc S ((m:ℤ)^2-(n:ℤ)^2)).card := by
    rw [Int.card_Ioc] at hi
    exact hi.trans (sum_le_sum (fun n _ => card_image_le))
  have hZ : (m:ℤ)^2-L ≤ (↑(∑ n ∈ range m, (trunc S ((m:ℤ)^2-(n:ℤ)^2)).card) : ℤ) := by omega
  have hh := Int.cast_le (R:=ℝ) |>.mpr hZ
  push_cast at hh
  exact hh

theorem upperSum (S : Set ℤ) (c : ℝ) (h : ∀ᶠ x in atTop, R S x ≤ c) :
    ∃ M : ℝ, ∀ m : ℕ, M ≤ m →
      (∑ n ∈ range m, ((trunc S ((m:ℤ)^2-(n:ℤ)^2)).card:ℝ)) ≤
       c * ∑ n ∈ range m, √((m:ℝ)^2-(n:ℝ)^2) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  refine ⟨M,?_⟩
  intro m hm
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  have ha : (n:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast mem_range.mp hn
  have hh : (m:ℝ) ≤ (m:ℝ)^2 - (n:ℝ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)-n-1 by linarith) (show 0 ≤ (m:ℝ)+n by positivity)]
  have hx : 0 < (m:ℝ)^2 - (n:ℝ)^2 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have r := hM _ (hm.trans hh)
  unfold R at r
  have he : ⌊(m:ℝ)^2 - (n:ℝ)^2⌋ = (m:ℤ)^2 - (n:ℤ)^2 := by
    convert Int.floor_intCast (R:=ℝ) ((m:ℤ)^2 - (n:ℤ)^2) using 2
    push_cast; rfl
  rw [he] at r
  exact (div_le_iff₀ (sqrt_pos_of_pos hx)).mp r
end Squares
end

/- SquareComplements.Circle -/
section
open Real Finset intervalIntegral
namespace Squares
set_option maxHeartbeats 1600000
theorem quarter : (∫ x in (0:ℝ)..1, √(1-x^2)) = π/4 := by
  let f := fun x : ℝ => √(1-x^2)
  have hf : Continuous f := by unfold f; fun_prop
  have he : (∫ x in (0:ℝ)..1, f x) = ∫ x in (-1:ℝ)..0, f x := by
    simpa [f] using (intervalIntegral.integral_comp_neg (a:=0) (b:=1) f)
  have hs := integral_add_adjacent_intervals (μ:=MeasureTheory.volume) (hf.intervalIntegrable (-1) 0) (hf.intervalIntegrable 0 1)
  change (∫ x in (0:ℝ)..1, f x) = π/4
  have h : (∫ x in (-1:ℝ)..1, f x) = π/2 := integral_sqrt_one_sub_sq
  linarith

theorem area (m : ℝ) (hm : 0 < m) :
    (∫ x in (0:ℝ)..m, √(m^2-x^2)) = m^2*(π/4) := by
  have eq : (fun x : ℝ => √(m^2-x^2)) = fun x => m * √(1-(x/m)^2) := by
    funext x
    rw [show m^2-x^2 = m^2*(1-(x/m)^2) by field_simp,
      Real.sqrt_mul (sq_nonneg m),Real.sqrt_sq hm.le]
  rw [eq,integral_const_mul]
  have e := integral_comp_div (a:=0) (b:=m) (fun x : ℝ => √(1-x^2)) hm.ne'
  rw [zero_div, div_self hm.ne', smul_eq_mul,quarter] at e
  rw [e]; ring

theorem circleSum (m : ℕ) (hm : 0 < (m:ℝ)) :
    (∑ n ∈ range m, √((m:ℝ)^2-(n:ℝ)^2)) ≤ m + (m:ℝ)^2*(π/4) := by
  let f := fun x : ℝ => √((m:ℝ)^2-x^2)
  have h : AntitoneOn f (Set.Icc (0:ℝ) (0+m)) := by
    intro x hx y hy hxy
    apply sqrt_le_sqrt
    nlinarith [hx.1,hy.1]
  have ht := h.sum_le_integral
  simp only [zero_add] at ht
  have hs := sum_range_succ' (fun j : ℕ => f j) m
  rw [sum_range_succ] at hs
  have h0 : f 0 = m := by simp [f,Real.sqrt_sq hm.le]
  have he : f m = 0 := by simp [f]
  have ha : (∫ x in (0:ℝ)..m, f x) = (m:ℝ)^2*(π/4) := area m hm
  rw [ha] at ht
  change (∑ n ∈ range m, f n) ≤ _
  simp only [Nat.cast_zero,h0,he] at hs
  linarith
end Squares
end

/- SquareComplements.Sharp -/
section
open Real Filter
namespace Squares
set_option maxHeartbeats 2000000
theorem classicalLower (S : Set ℤ) (hs : complement S)
    (hb : IsBoundedUnder (· ≤ ·) atTop (R S)) : 4/π ≤ limsup (R S) atTop := by
  have hn : ∀ᶠ X in atTop, 0 ≤ R S X := by
    apply Eventually.of_forall
    intro X; unfold R; positivity
  have h0 : 0 ≤ limsup (R S) atTop := by
    apply le_limsup_of_le hb
    intro b h
    obtain ⟨_,l,u⟩ := (hn.and h).exists
    exact l.trans u
  apply le_of_forall_pos_le_add
  intro ε he
  let c := limsup (R S) atTop + ε
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have h : ∀ᶠ x in atTop, R S x ≤ c :=
    (eventually_lt_of_limsup_lt (show limsup (R S) atTop < c by dsimp [c]; linarith) hb).mono
      (fun _ h => h.le)
  obtain ⟨L,hl,hlow⟩ := doubleCount S hs
  obtain ⟨M,hup⟩ := upperSum S c h
  change 4/π ≤ c
  by_contra! ht
  have hgap : 0 < 1-c*(π/4) := by linarith [(lt_div_iff₀ pi_pos).mp ht]
  obtain ⟨m,hm⟩ := exists_nat_gt (max (max M 1) (((L:ℝ)+c)/(1-c*(π/4))))
  obtain ⟨hm',hm''⟩ := max_lt_iff.mp hm
  obtain ⟨hM,h1⟩ := max_lt_iff.mp hm'
  have h2 := (div_lt_iff₀ hgap).mp hm''
  have h3 := (hlow m).trans ((hup m hM.le).trans
    (mul_le_mul_of_nonneg_left (circleSum m (by linarith)) hc))
  have h4 := mul_lt_mul_of_pos_right h2 (show (0:ℝ) < m by linarith)
  have h5 := mul_le_mul_of_nonneg_left h1.le (show (0:ℝ) ≤ L by exact_mod_cast hl)
  linarith

-- Real upper limits. Complements unbounded above after normalization
-- have infinite upper limit and cannot lower this infimum.
def attainable : Set ℝ := {c | ∃ S : Set ℤ, complement S ∧
  IsBoundedUnder (· ≤ ·) atTop (R S) ∧ limsup (R S) atTop = c}
noncomputable def optimum := sInf attainable
theorem ourRatio : R A = ratio := by
  funext X
  unfold R ratio AX count initial trunc
  push_cast; rfl

theorem attains : B ∈ attainable := by
  have hc : complement A := by
    refine ⟨fun a h => pos h, 1,by decide,?_⟩
    intro t h
    obtain ⟨a,ha,n,hn,e⟩ := coverage t (by omega)
    exact ⟨a,ha,n,hn.le,e⟩
  refine ⟨A,hc,?_,?_⟩
  · rw [ourRatio]
    exact isBoundedUnder_of_eventually_le (eventualUpper 1 (by norm_num))
  · rw [ourRatio,exactLimit]

theorem interval : 4/π ≤ optimum ∧ optimum ≤ 3145/702 := by
  have h : ∀ c ∈ attainable, 4/π ≤ c := by
    rintro c ⟨S,hs,hb,rfl⟩
    exact classicalLower S hs hb
  exact ⟨le_csInf ⟨B,attains⟩ h,csInf_le ⟨_,h⟩ attains⟩
#print axioms interval
end Squares
end

/- SquareComplements.Powers -/
section
namespace Squares
set_option maxHeartbeats 4000000

theorem factorQ {j k : ℕ} (h : j ≤ k) : Q k = Q j * Q (k-j) := by
  unfold Q
  rw [← pow_add, Nat.add_sub_of_le h]

theorem dividesQ {j k : ℕ} (h : j ≤ k) : Q j ∣ Q k := ⟨_,factorQ h⟩

theorem nineQ {k : ℕ} (h : 2 ≤ k) : 9 ∣ Q k := dividesQ h

theorem bigQ (k : ℕ) : (k:ℤ) + 1 ≤ Q k := by
  induction k with
  | zero => decide
  | succ k ih => rw [qs]; omega

theorem divpow {x y : ℤ} (hy : y % 3 ≠ 0) (k : ℕ) (h : Q k ∣ x*y) : Q k ∣ x := by
  induction k generalizing x with
  | zero => exact one_dvd _
  | succ k ih =>
    rw [qs] at h ⊢
    have ht : 3 ∣ x*y := dvd_trans (dvd_mul_right _ _) h
    have hx : 3 ∣ x := by
      rw [Int.dvd_iff_emod_eq_zero,Int.mul_emod] at ht
      rw [Int.dvd_iff_emod_eq_zero]
      have ha : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
      have hb : y%3=1 ∨ y%3=2 := by omega
      rcases ha with a|a|a <;> rcases hb with b|b <;> rw [a,b] at ht <;> omega
    obtain ⟨v,rfl⟩ := hx
    rw [mul_assoc] at h
    exact mul_dvd_mul_left _ (ih ((mul_dvd_mul_iff_left (by decide : (3:ℤ)≠0)).mp h))

theorem twoRoots {n r : ℤ} (hr : r%3 ≠ 0) (k : ℕ) (h : Q k ∣ n^2-r^2) :
    Q k ∣ n-r ∨ Q k ∣ n+r := by
  rw [sq_sub_sq] at h
  by_cases hn : (n-r)%3=0
  · exact .inl (divpow (by omega : (n+r)%3 ≠ 0) k (by simpa [mul_comm] using h))
  exact .inr (divpow hn k (by simpa [mul_comm] using h))

theorem signedRoot {n r : ℤ} (hr : r%3 ≠ 0) (k : ℕ) (h : Q k ∣ n^2-r^2) :
    ∃ j : ℤ, n = r + Q k*j ∨ -n = r + Q k*j := by
  rcases twoRoots hr k h with ⟨z,hz⟩|⟨z,hz⟩
  · exact ⟨z,.inl (by omega)⟩
  · exact ⟨-z,.inr (by rw [mul_neg];omega)⟩

theorem cross9 {n i b t : ℤ} (hi : 0 ≤ i ∧ i ≤ 2) (hb : 0 ≤ b ∧ b ≤ 2)
    (hne : i ≠ b) (ht : t%9 = 4 ∨ (t%9=7 ∧ i≤1) ∨ (t%9=1 ∧ i=2)) :
    ¬ 9 ∣ i+t-b-n^2 := by
  intro h
  have hs : n^2%9=0 ∨ n^2%9=1 ∨ n^2%9=4 ∨ n^2%9=7 := by
    rw [sq,Int.mul_emod]
    have hl := Int.emod_nonneg n (by decide : (9:ℤ) ≠ 0)
    have hu := Int.emod_lt_of_pos n (by decide : (0:ℤ)<9)
    interval_cases (n%9) <;> decide
  omega
end Squares
end

/- SquareComplements.Gap -/
section
namespace Squares
set_option maxHeartbeats 3500000

theorem cyc (j : ℕ) :
    (174*Q j)%13 = 5 ∨ (174*Q j)%13 = 2 ∨ (174*Q j)%13 = 6 := by
  induction j with
  | zero => decide
  | succ j ih => rw [qs]; omega

theorem gapD {k j : ℕ} (h : j ≤ k) (hp : 10000 ≤ Q j)
    {H D : ℤ} (he : -234 ≤ 26*H-174*Q k ∧ 26*H-174*Q k ≤ 234)
    (hd : 0 < D) (hm : Q j ∣ D ∨ Q j ∣ 2*H-D) :
    (j = k ∧ 3*Q j ≤ 9*D) ∨ (j < k ∧ Q j ≤ 7*D) := by
  rcases hm with hm | ⟨z,hz⟩
  · have := Int.le_of_dvd hd hm; omega
  have h1 : 13*D = (26*H-174*Q k) + Q j*(174*Q (k-j)-13*z) := by
    have hu := factorQ h
    linear_combination -13*hz + 174*hu
  have hh := cyc (k-j)
  by_cases hs : j=k
  · have hq : Q (k-j) = 1 := by rw [hs,Nat.sub_self];rfl
    rw [hq] at h1
    by_cases ht : z ≤ 13
    · left; exact ⟨hs,by nlinarith [mul_nonneg (show 0 ≤ Q j by omega) (show 0 ≤ 13-z by omega)]⟩
    nlinarith [mul_nonneg (show 0 ≤ Q j by omega) (show 0 ≤ z-14 by omega)]
  by_cases ht : 174*Q (k-j)-13*z ≥ 2
  · right; exact ⟨by omega,by nlinarith [mul_nonneg (show 0 ≤ Q j by omega) (show 0 ≤ 174*Q (k-j)-13*z-2 by omega)]⟩
  have hz' : 174*Q (k-j)-13*z ≤ -1 := by omega
  nlinarith [mul_nonneg (show 0 ≤ Q j by omega) (show 0 ≤ -(174*Q (k-j)-13*z)-1 by omega)]

theorem smallGap {k j : ℕ} (h : j ≤ k) (hp : 10000 ≤ Q j)
    {H n C : ℤ} (he : -234 ≤ 26*H-174*Q k ∧ 26*H-174*Q k ≤ 234)
    (hc : C ≤ 15) (hn : 0 ≤ n) (hl : n < H) (hu : H%3 ≠ 0)
    (hm : Q j ∣ n^2-H^2) :
    4*Q j^2 < H^2-C*Q k-n^2 := by
  have hb := monoQ h
  have hh : 13*Q k ≤ 2*H := by omega
  have ht : C*Q k ≤ 15*Q k := mul_le_mul_of_nonneg_right hc (qp _).le
  have hy : Q j ∣ H-n ∨ Q j ∣ 2*H-(H-n) := by
    rcases twoRoots hu j hm with a|a
    · exact .inl (by rw [← neg_sub]; obtain ⟨z,hz⟩ := a; exact ⟨-z,by rw [mul_neg,hz]⟩)
    · exact .inr (by rwa [show 2*H-(H-n)=n+H by ring])
  rcases gapD h hp he (show 0 < H-n by omega) hy with ⟨rfl,hd⟩|⟨hj,hd⟩
  · linarith only [ht,qp j,hb,hp,mul_nonneg (show 0 ≤ 3*(H-n)-Q j by omega) (show 0 ≤ 3*(H+n)-Q j by omega),
      mul_nonneg (qp j).le (show 0 ≤ 2*H-13*Q j by omega),mul_nonneg (qp j).le (show 0 ≤ Q j-10000 by omega)]
  · have hb' := monoQ (show j+1 ≤ k by omega)
    rw [qs] at hb'
    linarith only [ht,qp j,hb,hp,mul_nonneg (show 0 ≤ 7*(H-n)-Q j by omega) (show 0 ≤ 7*(H+n)-Q j by omega),
      mul_nonneg (qp j).le (show 0 ≤ 2*H-13*Q k by omega),
      mul_nonneg (qp j).le (show 0 ≤ Q k-3*Q j by omega),
      mul_nonneg (qp k).le (show 0 ≤ Q j-10000 by omega)]

theorem fixedGap {b H n C : ℤ} (hb : 10000 ≤ b)
    (he : -234 ≤ 26*H-174*b ∧ 26*H-174*b ≤ 234)
    (hc : C=8 ∨ C=15 ∨ C=3) (hn : 0 ≤ n) (hl : -2 ≤ H^2-C*b-n^2) :
    b ≤ H^2-C*b-n^2 := by
  by_cases h : n ≥ H
  · nlinarith [show 3 ≤ C by omega]
  by_cases g : n = H-1
  · rw [g] at hl ⊢
    rcases hc with rfl|rfl|rfl <;> nlinarith
  have := show n ≤ H-2 by omega
  nlinarith [show C ≤ 15 by omega]
end Squares
end

/- SquareComplements.Rows -/
section
namespace Squares
set_option maxHeartbeats 6000000

-- Negative codes -1,-2 denote the two signs. Nonnegative codes give floor(q e).
def Vrow (x q d : ℤ) : Prop :=
  d%3=0 ∨ d ≤ q ∨ (d%3+x%3=3 ∧ d ≤ 2*q)

def outer (x q d : ℤ) : Prop :=
  4*q < 9*d ∧ d ≤ 4*q ∧
    ((x<0 ∧ Vrow x q d) ∨
     (0≤x ∧ ((d%2=0 ∧ (d%6=0 ∨ d+x ≤ 4*q)) ∨
        (d%2=1 ∧ 5*q ≤ 9*d ∧ d ≤ q) ∨ (d%6=3 ∧ 3*q ≤ 2*d ∧ d ≤ 3*q))))

def inner (x q d : ℤ) : Prop :=
  4*q < 9*d ∧ d ≤ 4*q ∧
    ((x<0 ∧ Vrow x q d) ∨
     (0≤x ∧ ((d%2=0 ∧ (d%6=0 ∨ d+x+1 ≤ 4*q)) ∨
        (d%2=1 ∧ 5*q ≤ 9*d ∧ d ≤ q) ∨ (d%6=3 ∧ 6*q ≤ 2*d+3*x ∧ d ≤ 3*q))))

def bad (b x : ℤ) := x = -1 ∨ x = -2 ∨ (0 ≤ x ∧ 117*x > 84*b + 100000)

def rowData (b x r H C d : ℤ) : Prop :=
  (0 ≤ x ∧ 117*x > 84*b+100000 ∧ 4*b ≤ 13*r ∧ 13*r < 4*b+117 ∧ r%9=2 ∧
    H=7*b-r ∧ C=8 ∧ 9*d=49*b-14*r-8) ∨
  (9*b ≤ 13*r ∧ 13*r < 9*b+117 ∧ H=6*b+r ∧ 9*d=36*b+12*r-C ∧
    ((x= -1 ∧ r%9=2 ∧ C=15) ∨ (x= -2 ∧ r%9=7 ∧ C=3)))

theorem chooseRow {b x : ℤ} (hb : b%9=0) (hx : bad b x) :
    ∃ r H C d, rowData b x r H C d ∧ H^2-C*b=r^2+9*b*d := by
  rcases hx with rfl|rfl|h
  · let r := 9*((9*b-26+116)/117)+2
    let d := (36*b+12*r-15)/9
    have e : 9*d = 36*b+12*r-15 := by dsimp [r,d];omega
    refine ⟨r,6*b+r,15,d,.inr ⟨?_,?_,rfl,e,.inl ⟨rfl,?_,rfl⟩⟩,?_⟩
    all_goals first | (dsimp [r]; omega) | linear_combination -b*e
  · let r := 9*((9*b-91+116)/117)+7
    let d := (36*b+12*r-3)/9
    have e : 9*d = 36*b+12*r-3 := by dsimp [r,d];omega
    refine ⟨r,6*b+r,3,d,.inr ⟨?_,?_,rfl,e,.inr ⟨rfl,?_,rfl⟩⟩,?_⟩
    all_goals first | (dsimp [r]; omega) | linear_combination -b*e
  · let r := 9*((4*b-26+116)/117)+2
    let d := (49*b-14*r-8)/9
    have e : 9*d = 49*b-14*r-8 := by dsimp [r,d];omega
    refine ⟨r,7*b-r,8,d,.inl ⟨h.1,h.2,?_,?_,?_,rfl,rfl,e⟩,?_⟩
    all_goals first | (dsimp [r]; omega) | linear_combination -b*e

theorem rowInfo {b x r H C d : ℤ} (hb : 100000 ≤ b) (hm : b%18=9)
    (a : rowData b x r H C d) :
    (-234 ≤ 26*H-174*b ∧ 26*H-174*b ≤ 234) ∧ (C=8 ∨ C=15 ∨ C=3) ∧
    r%3 ≠ 0 ∧ H%3 ≠ 0 ∧ (r%9=2 ∨ r%9=7) ∧ 0 < r ∧ H+r < 9*b ∧
    d%2=1 ∧ 9*d<45*b := by
  unfold rowData at a; omega

theorem rowBlock {b x r H C d j : ℤ} (hb : 100000 ≤ b) (hm : b%18=9)
    (a : rowData b x r H C d) (hj : -2 ≤ j ∧ j ≤ 2) :
    ¬outer x (3*b) (3*d-2*r*j-3*b*j^2) := by
  unfold outer Vrow
  unfold rowData at a
  obtain ⟨l,u⟩ := hj
  interval_cases j <;> norm_num <;> omega

theorem candidate {n r D p v H : ℤ} (hp : 0 < p) (h : r^2+p*D=n^2+p*v)
    (hn : 0 ≤ n) (hu : n < H) (hr : 0 < r)
    (hz : ∃ j, n = r+p*j ∨ -n = r+p*j) :
    ∃ j : ℤ, -(H+r) < p*j ∧ p*j < H+r ∧ v=D-2*r*j-p*j^2 := by
  obtain ⟨j,hj⟩ := hz
  refine ⟨j,by omega,by omega,?_⟩
  have hsq : n^2 = (r+p*j)^2 := by rcases hj with hj|hj <;> rw [← hj]; ring
  apply mul_left_cancel₀ hp.ne'
  linear_combination -h - hsq
end Squares
end

/- SquareComplements.Obstruct -/
section
namespace Squares
set_option maxHeartbeats 5000000
abbrev Codes := ℤ → ℕ → ℤ
def I3 (i : ℤ) := 0 ≤ i ∧ i ≤ 2
def assembled (F : Codes) (P : ℤ → ℤ → ℤ → Prop) (a : ℤ) :=
  ∃ i k d, I3 i ∧ a=i+Q k*d ∧ P (F i k) (Q k) d

theorem middleFail {k : ℕ} {x r H C d n v : ℤ}
    (hb : 100000 ≤ Q k) (hm : Q k%18=9)
    (a : rowData (Q k) x r H C d) (hn : 0 ≤ n) (hl : n < H)
    (e : r^2+9*Q k*d=n^2+3*Q k*v) :
    ¬outer x (3*Q k) v := by
  obtain ⟨_,_,hu,_,_,hr,hh,_⟩ := rowInfo hb hm a
  have hz := signedRoot (n:=n) hu (k+1) (by
    rw [qs]; exact ⟨3*d-v,by linear_combination -e⟩)
  rw [qs] at hz
  obtain ⟨j,l,u,rfl⟩ := candidate (by omega : 0<3*Q k)
    (show r^2+3*Q k*(3*d)=n^2+3*Q k*v by linear_combination e) hn hl hr hz
  apply rowBlock hb hm a
  constructor <;> nlinarith

theorem highFail {k : ℕ} {x y r H C d n v : ℤ}
    (hb : 100000 ≤ Q k) (hm : Q k%18=9) (hy : 0 ≤ y)
    (a : rowData (Q k) x r H C d) (hn : 0 ≤ n) (hl : n < H)
    (e : r^2+9*Q k*d=n^2+9*Q k*v) :
    ¬outer y (9*Q k) v := by
  obtain ⟨_,_,hu,_,_,hr,hh,hd,hf⟩ := rowInfo hb hm a
  have hq : Q (k+2) = 9*Q k := by rw [qs,qs]; ring
  have hz := signedRoot (n:=n) hu (k+2) (by
    rw [hq]; exact ⟨d-v,by linear_combination -e⟩)
  rw [hq] at hz
  obtain ⟨j,l,u,ev⟩ := candidate (by omega : 0<9*Q k) e hn hl hr hz
  have hh' : j=0 := by
    by_contra ht
    rcases (show j < 0 ∨ 0 < j by omega) with ht|ht <;> nlinarith
  rw [hh'] at ev
  unfold outer; omega

theorem forced {F : Codes} {S : Set ℤ} {N : ℤ}
    (posS : ∀ a ∈ S, 0 < a)
    (up : ∀ a > N, a ∈ S → assembled F outer a)
    (cov : ∀ t > N, ∃ a ∈ S, ∃ n : ℤ, 0 ≤ n ∧ t=a+n^2)
    {i : ℤ} (hi : I3 i) {k : ℕ} (hb : 1000000000+max N 0 ≤ Q k)
    (hy : 0 ≤ F i (k+2)) : ¬bad (Q k) (F i (k+1)) := by
  have h9 := nineQ (k:=k) (by
    by_contra h
    have h1 := monoQ (show k≤1 by omega)
    change Q k ≤ 3 at h1; omega)
  have hm : Q k%18=9 := by
    cases k with
    | zero => change 1000000000+max N 0 ≤ 1 at hb; omega
    | succ k => have := qm k;omega
  have hb' : 100000 ≤ Q k := by omega
  intro badx
  obtain ⟨r,H,C,d,hd,he⟩ := chooseRow (Int.dvd_iff_emod_eq_zero.mp h9) badx
  obtain ⟨er,hc,_,hu,hr,_,_,_⟩ := rowInfo hb' hm hd
  unfold I3 at hi
  have ht : N < i+(H^2-C*Q k) := by
    have hh : Q k ≤ H := by omega
    nlinarith [show C≤15 by omega,show N ≤ Q k by omega]
  obtain ⟨a,ha,n,hn,eq⟩ := cov _ ht
  have ha0 := posS a ha
  have hg := fixedGap (n:=n) (C:=C) (by omega) er hc hn (by omega)
  obtain ⟨b,j,v,hI,ea,ov⟩ := up a (by omega) ha
  have hp : 10000 ≤ Q j := by
    by_contra h
    have := ov.2.1
    unfold I3 at hI
    nlinarith [qp j,show Q j ≤ 9999 by omega,show 1000000000 ≤ Q k by omega]
  have hj : 2 ≤ j := by
    by_contra h
    have h1 := monoQ (show j≤1 by omega)
    change Q j ≤ 3 at h1;omega
  have eb : i=b := by
    by_contra h
    have ht9 : (H^2-C*Q k)%9=4 := by
      rw [he,show r^2+9*Q k*d=r^2+9*(Q k*d) by ring,Int.add_mul_emod_self_left,sq,Int.mul_emod]
      rcases hr with hr|hr <;> rw [hr] <;> decide
    exact cross9 (n:=n) hi hI h (.inl ht9)
      (by rw [show i+(H^2-C*Q k)-b-n^2=Q j*v by omega]; exact dvd_mul_of_dvd_left (nineQ hj) v)
  subst b
  have ev : H^2-C*Q k=n^2+Q j*v := by omega
  have hl : n < H := by
    by_contra h
    nlinarith [show C≥3 by omega,show 0<H by omega]
  rcases (show j ≤ k ∨ j=k+1 ∨ j=k+2 ∨ k+3 ≤ j by omega) with h|rfl|rfl|h
  · have hz : Q j ∣ n^2-H^2 := by
      obtain ⟨a,ha⟩ := dividesQ h
      exact ⟨-C*a-v,by linear_combination -ev - C*ha⟩
    have hgg := smallGap h hp er (show C ≤ 15 by omega) hn hl hu hz
    nlinarith [ov.2.1]
  · rw [he,qs] at ev
    rw [qs] at ov
    exact middleFail hb' hm hd hn hl ev ov
  · have hq : Q (k+2)=9*Q k := by rw [qs,qs];ring
    rw [he,hq] at ev
    rw [hq] at ov
    exact highFail hb' hm hy hd hn hl ev ov
  · have hj' := monoQ h
    rw [qs,qs,qs] at hj'
    have ho := ov.1
    nlinarith [show H ≤ 7*Q k by omega,show 0 ≤ H by omega,show 12*Q k < v by omega,
      show C≥3 by omega, sq_nonneg n]
end Squares
end

/- SquareComplements.Blocks -/
section
namespace Squares
open Finset
set_option maxHeartbeats 4000000

def Ublocks (x q D : ℤ) :=
  block 2 0 (52*q) (117*(4*q-x-1)) D ∪ block 6 0 (117*(4*q-x-1)) (468*q) D ∪
  block 2 1 (65*q-1) (117*q) D ∪ block 6 3 (117*(3*q-(3*x)/2)-1) (351*q) D
def Vblocks (q D a b : ℤ) :=
  block 3 0 (52*q) (468*q) D ∪ block 3 a (52*q) (234*q) D ∪ block 3 b (52*q) (117*q) D
def pieces (x q D : ℤ) := if x < 0 then
  if x = -1 then Vblocks q D 1 2 else Vblocks q D 2 1
  else Ublocks x q D
def fee (x q : ℤ) := if x < 0 then 2*q else 0
def saving (x : ℤ) := max 0 x
def total (F : Codes) (k : ℕ) :=
  saving (F 0 k) + saving (F 1 k) + saving (F 2 k)
def fees (F : Codes) (k : ℕ) :=
  fee (F 0 k) (Q k) + fee (F 1 k) (Q k) + fee (F 2 k) (Q k)

theorem pieceIn {q x D d : ℤ} (hq : 10000 ≤ q) (hx : -2 ≤ x ∧ x ≤ q)
    (hd : d ∈ pieces x q D) : d ≤ D ∧ inner x q d := by
  unfold pieces at hd
  unfold inner Vrow
  split at hd
  · split at hd <;> simp only [Vblocks,mem_union,bmem 3 0 _ _ _ _ (by decide) (by decide),
      bmem 3 1 _ _ _ _ (by decide) (by decide),bmem 3 2 _ _ _ _ (by decide) (by decide)] at hd <;> omega
  · simp only [Ublocks,mem_union,bmem 2 0 _ _ _ _ (by decide) (by decide),bmem 2 1 _ _ _ _ (by decide) (by decide),
      bmem 6 0 _ _ _ _ (by decide) (by decide),bmem 6 3 _ _ _ _ (by decide) (by decide)] at hd
    omega

theorem uCard (x q D : ℤ) (hq : 10000 ≤ q) (hx : 0 ≤ x ∧ x ≤ q) :
    (D=q → 18*q ≤ 36*((Ublocks x q D).card:ℤ)+1000) ∧
    (D=4*q → 72*q-3*x ≤ 36*((Ublocks x q D).card:ℤ)+1000) ∧
    (D=440*q/117 → 117*x ≤ 28*q+100000 →
       18*D+9*x ≤ 36*((Ublocks x q D).card:ℤ)+20000) := by
  have a := (bcount 2 0 (52*q) (117*(4*q-x-1)) D 0 (by decide) (by decide)).1
  have b := (bcount 6 0 (117*(4*q-x-1)) (468*q) D 0 (by decide) (by decide)).1
  have c := (bcount 2 1 (65*q) (117*q) D 1 (by decide) (by decide)).1
  have e := (bcount 6 3 (117*(3*q-3*x/2)) (351*q) D 1 (by decide) (by decide)).1
  simp only [sub_zero] at a b
  unfold Ublocks
  repeat' rw [card_union_of_disjoint]
  · unfold width at *
    refine ⟨?_,?_,?_⟩
    · intro he;omega
    · intro he;omega
    · intro he he';omega
  all_goals rw [disjoint_left]; intro d h g
  all_goals simp only [mem_union,bmem 2 0 _ _ _ _ (by decide) (by decide),bmem 2 1 _ _ _ _ (by decide) (by decide),
    bmem 6 0 _ _ _ _ (by decide) (by decide),bmem 6 3 _ _ _ _ (by decide) (by decide)] at h g
  all_goals omega

theorem vCard (q D a b : ℤ) (hq : 10000 ≤ q) (hx : a=1 ∧ b=2 ∨ a=2 ∧ b=1) :
    (D=q → 20*q ≤ 36*((Vblocks q D a b).card:ℤ)+1000) ∧
    (D=4*q → 68*q ≤ 36*((Vblocks q D a b).card:ℤ)+1000) := by
  have l := (bcount 3 0 (52*q) (468*q) D 0 (by decide) (by decide)).1
  have m := (bcount 3 a (52*q) (234*q) D 0 (by decide) (by decide)).1
  have u := (bcount 3 b (52*q) (117*q) D 0 (by decide) (by decide)).1
  simp only [sub_zero] at l m u
  unfold Vblocks
  repeat' rw [card_union_of_disjoint]
  · unfold width at *; omega
  all_goals rw [disjoint_left]; intro d h g
  all_goals simp only [mem_union,bmem 3 0 _ _ _ _ (by decide) (by decide),bmem 3 a _ _ _ _ (by decide) (by omega),
    bmem 3 b _ _ _ _ (by decide) (by omega)] at h g
  all_goals omega

theorem pCard (x q D : ℤ) (hq : 10000 ≤ q) (hx : -2 ≤ x ∧ x ≤ q) :
    (D=q → 18*q+fee x q ≤ 36*((pieces x q D).card:ℤ)+1000) ∧
    (D=4*q → 72*q-2*fee x q-3*saving x ≤ 36*((pieces x q D).card:ℤ)+1000) ∧
    (D=440*q/117 → 0 ≤ x → 117*x ≤ 28*q+100000 →
       18*D+9*saving x ≤ 36*((pieces x q D).card:ℤ)+20000) := by
  unfold pieces fee saving
  by_cases h : x<0
  · simp only [if_pos h]
    split
    · have := vCard q D 1 2 hq (by decide);omega
    · have := vCard q D 2 1 hq (by decide);omega
  · simp only [if_neg h]
    have := uCard x q D hq (by omega);omega
end Squares
end

/- SquareComplements.Layers -/
section
namespace Squares
open Finset Filter Real
open scoped Classical
set_option maxHeartbeats 4000000

def codeOK (F : Codes) := ∀ i k, -2 ≤ F i k ∧ F i k ≤ Q k
def upperF (F : Codes) (S : Set ℤ) (N : ℤ) := ∀ a > N, a ∈ S → assembled F outer a
def lowerF (F : Codes) (S : Set ℤ) (N : ℤ) := ∀ a > N, assembled F inner a → a ∈ S

noncomputable def pool (k : ℕ) :=
  ((Icc (0:ℤ) 2) ×ˢ (Icc (1:ℤ) (4*Q k))).image (fun z => z.1+Q k*z.2)
theorem pools (k : ℕ) : (((range (k+1)).biUnion pool).card:ℤ) ≤ 18*Q k := by
  have h (j : ℕ) : ((pool j).card:ℤ) ≤ 12*Q j := by
    unfold pool
    refine le_trans (Int.ofNat_le.mpr card_image_le) ?_
    rw [card_product, Int.card_Icc, Int.card_Icc]
    norm_num
    have := qp j;omega
  induction k with
  | zero =>
    rw [range_one, singleton_biUnion]; have := qp 0; linarith [h 0]
  | succ k ih =>
    rw [range_add_one, biUnion_insert,qs]
    have hg := Int.ofNat_le.mpr (card_union_le (pool (k+1)) ((range (k+1)).biUnion pool))
    rw [Int.natCast_add] at hg
    have hh := h (k+1)
    rw [qs] at hh;omega

theorem boundedF {S : Set ℤ} {F : Codes} {N : ℤ} (h : upperF F S N) :
    IsBoundedUnder (· ≤ ·) atTop (R S) := by
  apply isBoundedUnder_of_eventually_le (a:=((N.toNat:ℝ)+36))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hx
  have hn := Int.le_floor.mpr (show ((1:ℤ):ℝ) ≤ X by simpa using hx)
  obtain ⟨k,l,u⟩ := scale ⌊X⌋ (by omega)
  have hi : trunc S ⌊X⌋ ⊆ (Icc 1 N ∪ (range (k+1)).biUnion pool) := by
    intro a ha
    obtain ⟨hh,hs⟩ := mem_filter.mp ha
    obtain ⟨hl,hu⟩ := mem_Icc.mp hh
    by_cases hn' : a≤N
    · exact mem_union_left _ (mem_Icc.mpr ⟨hl,hn'⟩)
    obtain ⟨i,j,d,hi,he,ho⟩ := h a (by omega) hs
    unfold I3 at hi
    have hj : j≤k := by
      by_contra hj
      have hg := monoQ (show k+1 ≤ j by omega)
      rw [qs] at hg
      have hg' := mul_lt_mul_of_pos_left ho.1 (qp j)
      nlinarith [qp k,qp j]
    have hp := qp j
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),
      mem_image.mpr ⟨(i,d),mem_product.mpr ⟨mem_Icc.mpr hi,mem_Icc.mpr ⟨by have := ho.1;dsimp;omega,ho.2.1⟩⟩,he.symm⟩⟩)
  have ht := Int.ofNat_le.mpr ((card_le_card hi).trans (card_union_le _ _))
  rw [Int.natCast_add,Int.card_Icc] at ht
  have ht' : ((trunc S ⌊X⌋).card:ℝ) ≤ (N.toNat:ℝ)+18*(Q k:ℝ) := by
    exact_mod_cast (show ((trunc S ⌊X⌋).card:ℤ) ≤ (N.toNat:ℤ)+18*Q k by have := pools k;omega)
  have hl : 4*(Q k:ℝ)*Q k < 9*(⌊X⌋:ℝ) := by exact_mod_cast l
  have hh : (Q k:ℝ) ≤ 2*√X := by nlinarith [Int.floor_le X,sq_sqrt (show 0≤X by linarith),sqrt_nonneg X]
  apply (div_le_iff₀ (sqrt_pos_of_pos (show 0<X by linarith))).mpr
  have hs : 1 ≤ √X := by simpa using sqrt_le_sqrt hx
  nlinarith [show 0 ≤ (N.toNat:ℝ) by positivity]

noncomputable def mass (S : Set ℤ) (k : ℕ) (D : ℤ) : ℤ :=
  36*((trunc S (Q k*D+2)).card:ℤ)
noncomputable def old (S : Set ℤ) (k : ℕ) : ℤ :=
  36*((trunc S (4*(Q k/3)^2+2)).card:ℤ)
theorem nextOld (S : Set ℤ) (k : ℕ) : old S (k+1) = mass S k (4*Q k) := by
  unfold old mass; rw [qs,show 3*Q k/3=Q k by omega,show 4*Q k^2=Q k*(4*Q k) by ring]

theorem increase {F : Codes} {S : Set ℤ} {N : ℤ} (hf : codeOK F) (h : lowerF F S N)
    (k : ℕ) (hk : 10000+max N 0 ≤ Q k) (D : ℤ) (hd : Q k ≤ D) :
    old S k + 36*(((pieces (F 0 k) (Q k) D).card:ℤ)+(pieces (F 1 k) (Q k) D).card+
    (pieces (F 2 k) (Q k) D).card) ≤ mass S k D := by
  have hj : 1 ≤ k := by cases k with
                         | zero => change 10000+max N 0 ≤ 1 at hk;omega
                         | succ => omega
  let U := trunc S (4*(Q k/3)^2+2)
  let T (i : ℤ) := (pieces (F i k) (Q k) D).image (fun d => i+Q k*d)
  have boundsT (i : ℤ) (g : I3 i) (a : ℤ) (ha : a ∈ T i) :
      4*(Q k/3)^2+2 < a ∧ a ∈ trunc S (Q k*D+2) := by
    obtain ⟨d,hm,e⟩ := mem_image.mp ha
    obtain ⟨hl,ho⟩ := pieceIn (by omega) (hf i k) hm
    have gi := g.1; have gu := g.2
    have hb := mul_le_mul_of_nonneg_left hl (qp k).le
    have lo : 4*(Q k/3)^2+2 < a := by
      nlinarith [show 0≤Q k/3 by omega, show 3*(Q k/3) ≤ Q k by omega,
        mul_le_mul_of_nonneg_left (show 4*Q k+1 ≤ 9*d by have := ho.1;omega) (qp k).le,
        show 10000 ≤ Q k by omega]
    have hn : N < a := by nlinarith [show N < Q k by omega,show 1 ≤ d by have := ho.1;omega,qp k]
    exact ⟨lo,mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith [sq_nonneg (Q k/3)],by omega⟩,h a hn ⟨i,k,d,g,e.symm,ho⟩⟩⟩
  have dj (i j : ℤ) (g : I3 i) (f : I3 j) (ne : i≠j) : Disjoint (T i) (T j) := by
    rw [disjoint_left]; intro a ha hb
    obtain ⟨d,_,hd⟩ := mem_image.mp ha
    obtain ⟨v,_,hv⟩ := mem_image.mp hb
    exact ne (uniq hj hj g.1 g.2 f.1 f.2 (hd.trans hv.symm))
  have sep (i : ℤ) (g : I3 i) : Disjoint U (T i) := by
    rw [disjoint_left]; intro a ha hb
    exact (not_lt.mpr (mem_Icc.mp (mem_filter.mp ha).1).2) (boundsT i g a hb).1
  have b0 : I3 0 := by unfold I3; decide
  have b1 : I3 1 := by unfold I3; decide
  have b2 : I3 2 := by unfold I3; decide
  have sub : U ∪ T 0 ∪ T 1 ∪ T 2 ⊆ trunc S (Q k*D+2) := by
    intro a ha
    simp only [mem_union] at ha
    rcases ha with ((ha|ha)|ha)|ha
    · obtain ⟨hh,hs⟩ := mem_filter.mp ha
      obtain ⟨l,u⟩ := mem_Icc.mp hh
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨l,by nlinarith [show 0 ≤ Q k/3 by omega, show 3*(Q k/3) ≤ Q k by omega,qp k]⟩,hs⟩
    · exact (boundsT 0 b0 a ha).2
    · exact (boundsT 1 b1 a ha).2
    · exact (boundsT 2 b2 a ha).2
  have hc := card_le_card sub
  have ti (i : ℤ) : (T i).card=(pieces (F i k) (Q k) D).card := by
    apply card_image_of_injective; intro d v e
    exact mul_left_cancel₀ (qp k).ne' (add_left_cancel e)
  rw [card_union_of_disjoint (by simp only [disjoint_union_left];exact ⟨⟨sep 2 b2,dj 0 2 b0 b2 (by decide)⟩,dj 1 2 b1 b2 (by decide)⟩),
    card_union_of_disjoint (by rw [disjoint_union_left];exact ⟨sep 1 b1,dj 0 1 b0 b1 (by decide)⟩),
    card_union_of_disjoint (sep 0 b0),ti,ti,ti] at hc
  unfold mass old; unfold U at hc; omega
end Squares
end

/- SquareComplements.Profiles -/
section
namespace Squares
open Real
set_option maxHeartbeats 2000000
inductive Profile where
  | parity (e : ℝ) (valid : 0 ≤ e ∧ e ≤ 1)
  | plus
  | minus

-- The inequalities in the table of Section 2, after multiplying by q.
def allows (p : Profile) (q d : ℤ) : Prop :=
  4*q < 9*d ∧ d ≤ 4*q ∧ match p with
  | .parity e _ =>
    (d%2=0 ∧ (d%6=0 ∨ (d:ℝ) ≤ (4-e)*q)) ∨
    (d%2=1 ∧ 5*q ≤ 9*d ∧ d ≤ q) ∨
    (d%6=3 ∧ (3-3*e/2)*q ≤ (d:ℝ) ∧ d ≤ 3*q)
  | .plus => d%3=0 ∨ d ≤ q ∨ (d%3=1 ∧ d ≤ 2*q)
  | .minus => d%3=0 ∨ d ≤ q ∨ (d%3=2 ∧ d ≤ 2*q)

abbrev Rules := ℤ → ℕ → Profile
def family (f : Rules) : Set ℤ := {a | ∃ i k d, I3 i ∧ a=i+Q k*d ∧ allows (f i k) (Q k) d}

noncomputable def code (p : Profile) (q : ℤ) : ℤ := match p with
  | .parity e _ => ⌊e*q⌋
  | .plus => -1
  | .minus => -2
noncomputable def codes (f : Rules) : Codes := fun i k => code (f i k) (Q k)

theorem codesOK (f : Rules) : codeOK (codes f) := by
  intro i k
  unfold codes
  cases f i k with
  | plus => have := qp k; simp only [code];omega
  | minus => have := qp k; simp only [code];omega
  | parity e h =>
    simp only [code]
    have hq : 0 < (Q k:ℝ) := by exact_mod_cast qp k
    have hl := Int.floor_nonneg.mpr (mul_nonneg h.1 hq.le)
    have hu : ⌊e*Q k⌋ ≤ Q k := by
      have u := Int.floor_mono (show e*Q k ≤ (Q k:ℝ) by nlinarith [h.2])
      rwa [Int.floor_intCast] at u
    omega

theorem sandwich (p : Profile) (q d : ℤ) (hq : 0 < q) :
    (inner (code p q) q d → allows p q d) ∧ (allows p q d → outer (code p q) q d) := by
  cases p with
  | plus => simp only [inner,code,allows,outer,Vrow];omega
  | minus => simp only [inner,code,allows,outer,Vrow];omega
  | parity e h =>
    have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
    let x := ⌊e*q⌋
    have hl : 0 ≤ x := Int.floor_nonneg.mpr (mul_nonneg h.1 hq'.le)
    have lo : (x:ℝ) ≤ e*q := Int.floor_le _
    have hi : e*q < (x:ℝ)+1 := Int.lt_floor_add_one _
    have u : d+x+1 ≤ 4*q → (d:ℝ) ≤ (4-e)*q := by
      intro a;have g : (d:ℝ)+x+1 ≤ 4*q := by exact_mod_cast a
      linarith
    have v : (d:ℝ) ≤ (4-e)*q → d+x ≤ 4*q := by
      intro a;exact_mod_cast (show (d:ℝ)+x ≤ 4*q by linarith)
    have w : 6*q ≤ 2*d+3*x → (3-3*e/2)*q ≤ (d:ℝ) := by
      intro a;have g : 6*(q:ℝ) ≤ 2*d+3*x := by exact_mod_cast a
      linarith
    have y : (3-3*e/2)*q ≤ (d:ℝ) → 3*q ≤ 2*d := by
      intro a;exact_mod_cast (show 3*(q:ℝ) ≤ 2*d by nlinarith [h.2])
    simp only [inner,code,allows,outer]
    change (inner x q d → allows (.parity e h) q d) ∧ (allows (.parity e h) q d → outer x q d)
    simp only [inner,allows,outer,hl,not_lt.mpr hl,false_and,false_or,true_and]
    grind
end Squares
end

/- SquareComplements.History -/
section
namespace Squares
open Filter
set_option maxHeartbeats 4000000

theorem grow (N : ℤ) : ∀ᶠ k in atTop, N ≤ Q k := by
  filter_upwards [eventually_ge_atTop N.toNat] with k hk
  have := bigQ k; omega

theorem stable {F : Codes} {S : Set ℤ} {N : ℤ} (hf : codeOK F) (h : upperF F S N)
    (hp : ∀ a ∈ S, 0 < a) (cov : ∀ t > N, ∃ a ∈ S, ∃ n : ℤ, 0 ≤ n ∧ t=a+n^2)
    (i : ℤ) (hi : I3 i) :
    ∀ᶠ k in atTop, 117*saving (F i k) ≤ 28*Q k+100000 ∧
        fee (F i (k+1)) (Q (k+1)) = 3*fee (F i k) (Q k) := by
  have ev : ∀ᶠ k in atTop, 0 ≤ F i (k+1) → 0 ≤ F i k ∧ 117*F i k ≤ 28*Q k + 100000 := by
    obtain ⟨K,hK⟩ := eventually_atTop.mp (grow (1000000000+max N 0))
    apply eventually_atTop.mpr
    refine ⟨K+1,?_⟩
    rintro (_|k) hk hy
    · omega
    have hh := forced hp h cov hi (hK k (by omega)) hy
    unfold bad at hh
    have := hf i (k+1)
    rw [qs];omega
  obtain ⟨K,hK⟩ := eventually_atTop.mp ev
  by_cases hit : ∃ k ≥ K, F i k < 0
  · obtain ⟨j,hj,hx⟩ := hit
    have allneg (k : ℕ) (hk : j ≤ k) : F i k < 0 := by
      induction k,hk using Nat.le_induction with
      | base => exact hx
      | succ k hk ih => have := hK k (by omega);omega
    filter_upwards [eventually_ge_atTop j] with k hk
    have := qp k
    have hneg := allneg k hk
    simp only [saving,fee,if_pos (allneg k hk),if_pos (allneg (k+1) (by omega)),qs];omega
  filter_upwards [eventually_ge_atTop K] with k hk
  have hx : 0 ≤ F i (k+1) := by by_contra! hz;exact hit ⟨_,by exact hk.trans (Nat.le_succ k),hz⟩
  have hy := hK k hk hx
  simp only [saving,fee,if_neg (not_lt.mpr hx),if_neg (not_lt.mpr hy.1)];omega

def tight (F : Codes) (k : ℕ) :=
  (117*saving (F 0 k) ≤ 28*Q k+100000) ∧ (117*saving (F 1 k) ≤ 28*Q k+100000) ∧
  (117*saving (F 2 k) ≤ 28*Q k+100000) ∧ fees F (k+1)=3*fees F k

theorem history {F : Codes} {S : Set ℤ} {N : ℤ} (hf : codeOK F) (low : lowerF F S N)
    (hs : ∀ᶠ k in atTop, tight F k) (t : ℤ)
    (ht : ∀ᶠ k in atTop, 117*total F k ≤ t*Q k+300000) :
    ∀ᶠ k in atTop, (25272-3*t)*Q k ≤ 234*(old S k + fees F k) + 3000001*(k:ℤ) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((hs.and ht).and (grow (10000+max N 0)))
  let W (k : ℕ) := (25272-3*t)*Q k-234*(old S k+fees F k)
  have hw (k : ℕ) (hk : K ≤ k) : W k ≤ W K+3000000*(k:ℤ) := by
    induction k,hk using Nat.le_induction with
    | base => omega
    | succ k hk ih =>
      obtain ⟨⟨⟨_,_,_,he⟩,hh⟩,hg⟩ := hK k hk
      have hi := increase hf low k hg (4*Q k) (by omega)
      have card (i : ℤ) := (pCard _ _ (4*Q k) (by omega : 10000 ≤ Q k) (hf i k)).2.1 rfl
      have h0 := card 0;have h1 := card 1;have h2 := card 2
      have st : W (k+1) ≤ W k+3000000 := by
        unfold W
        rw [nextOld,he,qs]
        unfold total at hh
        unfold fees
        linarith only [hh,h0,h1,h2,hi]
      omega
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop (W K).toNat] with k hk he
  have h1 := hw k hk
  change W k ≤ _ at h1
  have h2 : W k ≤ 3000001*(k:ℤ) := by omega
  unfold W at h2;omega

theorem earlyPeak {F : Codes} {S : Set ℤ} {N : ℤ} (hf : codeOK F) (low : lowerF F S N)
    (hs : ∀ᶠ k in atTop, tight F k)
    (ht : ∀ᶠ k in atTop, 117*total F k ≤ 56*Q k+300000) :
    ∀ᶠ k in atTop, 37740*Q k ≤ 234*mass S k (Q k)+3000001*(k:ℤ)+1000000 := by
  filter_upwards [history hf low hs 56 ht,grow (10000+max N 0)] with k hh hg
  have hi := increase hf low k hg (Q k) le_rfl
  have card (i : ℤ) := (pCard _ _ (Q k) (by omega : 10000 ≤ Q k) (hf i k)).1 rfl
  unfold fees at hh
  linarith only [card 0,card 1,card 2,hh,hi]

theorem latePeak {F : Codes} {S : Set ℤ} {N : ℤ} (hf : codeOK F) (low : lowerF F S N)
    (hs : ∀ᶠ k in atTop, tight F k) :
    ∀ᶠ k in atTop, 56*Q k+300000 < 117*total F k →
       73548*Q k ≤ 234*mass S k (440*Q k/117)+3000001*(k:ℤ)+20000000 := by
  have ht : ∀ᶠ k in atTop, 117*total F k ≤ 84*Q k+300000 := by
    filter_upwards [hs] with k h;unfold tight at h;unfold total;omega
  filter_upwards [hs,history hf low hs 84 ht,grow (10000+max N 0)] with k h hh hg hbig
  unfold tight at h
  have hb := hbig
  unfold total saving at hb
  unfold saving at h
  have h0 : 0 ≤ F 0 k := by omega
  have h1 : 0 ≤ F 1 k := by omega
  have h2 : 0 ≤ F 2 k := by omega
  have hi := increase hf low k hg (440*Q k/117) (by omega)
  have card (i : ℤ) := (pCard _ _ (440*Q k/117) (by omega : 10000 ≤ Q k) (hf i k)).2.2 rfl
  have c0 := card 0 h0 (by omega)
  have c1 := card 1 h1 (by omega)
  have c2 := card 2 h2 (by omega)
  simp only [fees,fee,if_neg (not_lt.mpr h0),if_neg (not_lt.mpr h1),if_neg (not_lt.mpr h2)] at hh
  unfold total at hbig
  linarith only [c0,c1,c2,hbig,hi,hh,show 440*Q k ≤ 117*(440*Q k/117)+116 by omega]
end Squares
end

/- SquareComplements.Theorem2 -/
section
namespace Squares
open Filter Real
set_option maxHeartbeats 4000000

theorem noPeaks {S : Set ℤ} {c : ℝ} (hc : c < B) (h : ∀ᶠ X in atTop, R S X ≤ c) :
    ∀ᶠ k in atTop, ∀ D : ℤ, Q k ≤ D →
      ¬ ((D=Q k ∧ 37740*Q k ≤ 234*mass S k D+3000001*(k:ℤ)+1000000) ∨
          (D=440*Q k/117 ∧ 73548*Q k ≤ 234*mass S k D+3000001*(k:ℤ)+20000000)) := by
  obtain ⟨M,hm⟩ := eventually_atTop.mp (h.and (errorSmall ((B-c)/100) (by linarith)))
  filter_upwards [grow (max ⌈M⌉ 10),eventually_ge_atTop (1:ℕ)] with k hk hj
  intro D hd hp
  let N := Q k*D+2
  have hn : Q k ≤ N := by dsimp [N]; nlinarith [show 10≤Q k by omega]
  have hq : (Q k:ℝ) ≤ N := by exact_mod_cast hn
  have h1 : (10:ℝ) ≤ Q k := by exact_mod_cast (show 10 ≤ Q k by omega)
  have hq' : (⌈M⌉:ℝ) ≤ N := by exact_mod_cast (show ⌈M⌉ ≤ N by omega)
  obtain ⟨hr,hx,he⟩ := hm N ((Int.le_ceil M).trans hq')
  have hh : (k:ℝ) ≤ 2*log (N:ℝ) := by
    cases k with
    | zero => omega
    | succ k => simpa using logK N k hq
  have hz := sqrt_pos_of_pos (show (0:ℝ)<N by linarith)
  unfold R at hr
  rw [Int.floor_intCast] at hr
  have hu := (div_le_iff₀ hz).mp hr
  have hl := log_nonneg hx
  rw [log_mul (by norm_num) (by linarith : (N:ℝ)≠0)] at he
  unfold B at he
  rcases hp with ⟨ed,hmass⟩|⟨ed,hmass⟩
  · have hsq : √(N:ℝ) ≤ (Q k:ℝ)+1 := by
      rw [sqrt_le_iff];dsimp [N];rw [ed];push_cast;constructor <;> nlinarith
    have hm' : 37740*(Q k:ℝ) ≤ 234*(36*((trunc S N).card:ℝ))+3000001*(k:ℝ)+1000000 := by
      unfold mass at hmass; exact_mod_cast hmass
    linarith only [hu,he,hh,hsq,hm',hl,logtwo]
  · have hd' : 117*(D:ℝ) ≤ 440*Q k := by exact_mod_cast (show 117*D ≤ 440*Q k by omega)
    have hsq : √(N:ℝ) ≤ (97/50)*(Q k:ℝ)+1 := by
      rw [sqrt_le_iff];dsimp [N];push_cast;constructor <;> nlinarith [mul_le_mul_of_nonneg_right hd' (show (0:ℝ) ≤ Q k by linarith)]
    have hm' : 73548*(Q k:ℝ) ≤ 234*(36*((trunc S N).card:ℝ))+3000001*(k:ℝ)+20000000 := by
      unfold mass at hmass;exact_mod_cast hmass
    linarith only [hu,he,hh,hsq,hm',hl,logtwo,h1]

theorem optimalCodes {F : Codes} {S : Set ℤ} {N : ℤ} (hf : codeOK F)
    (up : upperF F S N) (low : lowerF F S N) (hp : ∀ a ∈ S, 0 < a)
    (cov : ∀ t > N, ∃ a ∈ S, ∃ n : ℤ, 0 ≤ n ∧ t=a+n^2) :
    B ≤ limsup (R S) atTop := by
  apply le_limsup_of_le (boundedF up)
  intro c hc
  by_contra! h
  have hn := noPeaks h hc
  have st := stable hf up hp cov
  have hs : ∀ᶠ k in atTop, tight F k := by
    filter_upwards [st 0 (by unfold I3; decide),st 1 (by unfold I3; decide),st 2 (by unfold I3; decide)] with k h0 h1 h2
    refine ⟨h0.1,h1.1,h2.1,?_⟩
    unfold fees;omega
  have ht : ∀ᶠ k in atTop, 117*total F k ≤ 56*Q k+300000 := by
    filter_upwards [hn,latePeak hf low hs] with k g hg
    by_contra! he
    exact g _ (by have := qp k;omega : Q k ≤ 440*Q k/117) (.inr ⟨rfl,hg he⟩)
  obtain ⟨k,g,hg⟩ := (hn.and (earlyPeak hf low hs ht)).exists
  exact g _ le_rfl (.inl ⟨rfl,hg⟩)

-- Equality off an initial segment is precisely equality up to finite changes
-- for sets of positive integers.
theorem theorem_two (f : Rules) (S : Set ℤ) (hS : complement S)
    (changes : ∃ L : ℤ, ∀ a > L, a ∈ S ↔ a ∈ family f) :
    (3145:ℝ)/702 ≤ limsup (R S) atTop := by
  obtain ⟨L,hL⟩ := changes
  obtain ⟨hp,N,_,cov⟩ := hS
  refine optimalCodes (N:=max L N) (codesOK f) ?_ ?_ hp (fun t ht => cov t (by omega))
  · intro a ha hs
    obtain ⟨i,k,d,g,e,h⟩ := (hL a (by omega)).mp hs
    exact ⟨i,k,d,g,e,(sandwich _ _ _ (qp k)).2 h⟩
  · rintro a ha ⟨i,k,d,g,e,h⟩
    exact (hL a (by omega)).mpr ⟨i,k,d,g,e,(sandwich _ _ _ (qp k)).1 h⟩
#print axioms theorem_two
end Squares
end

/- SquareComplements.Offsets -/
section
namespace Squares
open Finset
set_option maxHeartbeats 4500000

def window (q T : ℤ) := 16*q^2 ≤ 4096*(16*q^2-T) ∧ 4096*(16*q^2-T) ≤ 24*q^2
def permitted (p d : ℤ) :=
  4*p < 9*d ∧ d ≤ 4*p ∧
    (d%2=0 ∨ (5*p ≤ 9*d ∧ d ≤ p) ∨ (9*p ≤ 4*d ∧ d ≤ 3*p))
def light (p m : ℤ) := -p ≤ 4096*m ∧ 4096*m ≤ p
def tags (q m : ℤ) : Finset ℤ := {m%8,(m+4)%8,(m+q)%8}
def free (M : Finset ℤ) (q D : ℤ) := D%8 ∉ M.biUnion (tags q)
theorem freeChoice (q : ℤ) (M : Finset ℤ) (h : M.card ≤ 2) :
    ∃ a : ℤ, 0 ≤ a ∧ a < 8 ∧ free M q (16*q-24*q/4096+a) := by
  have htag (m : ℤ) : (tags q m).card ≤ 3 := by
    unfold tags
    exact (card_insert_le ..).trans (Nat.add_le_add_right (card_le_two) 1)
  have ht := card_biUnion_le (s:=M) (t:=tags q)
  have hc : (M.biUnion (tags q)).card ≤ 6 := by
    refine ht.trans ((sum_le_sum (fun m _ => htag m)).trans ?_)
    rw [sum_const,smul_eq_mul];omega
  have hh : ¬ Ico (0:ℤ) 8 ⊆ M.biUnion (tags q) := by
    intro sub
    have := card_le_card sub
    rw [Int.card_Ico] at this;omega
  obtain ⟨b,hb,hn⟩ := not_subset.mp hh
  rw [mem_Ico] at hb
  refine ⟨(b-(16*q-24*q/4096))%8,by omega,by omega,?_⟩
  unfold free
  rwa [show (16*q-24*q/4096+(b-(16*q-24*q/4096))%8)%8=b by omega]

theorem nearTop {q T n : ℤ} (hq : 0 < q) (ht : window q T)
    (_hn : 0 ≤ n) (hl : n^2 ≤ T) : 2*q < 4096*(4*q-n) := by
  by_contra! h
  nlinarith [ht.1,mul_self_le_mul_self (show 0 ≤ 16382*q by omega) (show 16382*q ≤ 4096*n by omega)]

theorem span {q T n p : ℤ} (_hq : 0 < q) (hp : 0 < p) (hs : 729*p ≤ q)
    (ht : window q T) (hn : 0 ≤ n) (hl : T-n^2 ≤ 17*p^2) :
    4096*(4*q-n) ≤ 4*q := by
  by_contra! h
  nlinarith [ht.2,mul_self_le_mul_self (show 0 ≤ 729*p by omega) hs,
    mul_self_lt_mul_self (show 0 ≤ 4096*n by omega) (show 4096*n < 16380*q by omega)]

theorem higherOff {q T p m d : ℤ} (hq : 0 < q) (hp : 3*q ≤ p)
    (ht : window q T) (hm : light p m) (hd : permitted p d) :
    T < p*(m+4*d) := by
  linarith only [ht.1, mul_lt_mul_of_pos_left hd.1 (show 0<p by omega),
    mul_le_mul_of_nonneg_left hm.1 (show 0≤p by omega),mul_self_le_mul_self (show 0 ≤ 3*q by omega) hp, sq_nonneg q]

theorem offBounds {p m d : ℤ} (hp : 0 < p) (hm : light p m) (hd : permitted p d) :
    0 < p*(m+4*d) ∧ p*(m+4*d) ≤ 17*p^2 := by
  unfold light at hm
  have := hd.1; have := hd.2.1
  exact ⟨mul_pos hp (by omega),by nlinarith [show m+4*d ≤ 17*p by omega]⟩

theorem midOff {q T p n r : ℤ} (hq : 0 < q) (hp : 0 < p) (hu : 3*p ≤ q) (hd : q ≤ 256*p)
    (ht : window q T) (hn : 0 ≤ n) (hl : n^2 ≤ T) (hr : 0 < r) (hs : 4096*r < q)
    (h : p ∣ 4*q) (hm : p ∣ n-r ∨ p ∣ n+r) : 17*p^2 < T-n^2 := by
  have ha := nearTop hq ht hn hl
  have hx : p ≤ 4*q-n+r := by
    rcases hm with hm|hm
    · apply Int.le_of_dvd (by omega)
      rw [show 4*q-n+r=4*q-(n-r) by ring];exact dvd_sub h hm
    have hh := Int.le_of_dvd (show 0 < 4*q-(n+r) by omega) (dvd_sub h hm)
    omega
  have h1 := mul_self_le_mul_self hn (show n ≤ 4*q-p+r by omega)
  have h2 := mul_le_mul_of_nonneg_left (show 15*p ≤ 16*(p-r) by omega) (show 0 ≤ 8*q-p by omega)
  have h3 := mul_le_mul_of_nonneg_left (show 23*q ≤ 3*(8*q-p) by omega) hp.le
  linarith only [h1,h2,h3,ht.2,mul_le_mul_of_nonneg_left hd hq.le,mul_le_mul_of_nonneg_left hu hp.le,
    mul_nonneg hr.le (show 0 ≤ p-r by omega),mul_pos hp hp]

theorem parityOff {q r j m d T : ℤ} (hq : 0 < q) (hr : 0 < r) (hs : 4096*r < q)
    (ht : window q T) (hm : light q m) (hd : permitted q d)
    (e : T=(r+q*j)^2+q*(m+4*d)) (hj : -3 ≤ j ∧ j ≤ 3) :
    j%2=0 ∨ d%2=0 := by
  by_contra! hh
  have od := hd.2.2.resolve_left hh.2
  have hj' : j= -3 ∨ j= -1 ∨ j=1 ∨ j=3 := by omega
  have a := mul_le_mul_of_nonneg_left hm.1 hq.le
  have b := mul_le_mul_of_nonneg_left hm.2 hq.le
  have c := mul_lt_mul_of_pos_left hs hq
  have f := mul_lt_mul_of_pos_left hs hr
  have g := mul_pos hr hq
  have i := sq_nonneg r
  have h := mul_pos hq hq
  obtain ⟨l,u⟩ := ht
  rcases od with z|z
  · have w := mul_le_mul_of_nonneg_left z.2 hq.le
    rcases hj' with rfl|rfl|rfl|rfl <;> linarith only [a,b,c,f,g,i,h,l,u,w,e]
  · have w := mul_le_mul_of_nonneg_left z.1 hq.le
    have v := mul_le_mul_of_nonneg_left z.2 hq.le
    rcases hj' with rfl|rfl|rfl|rfl <;> linarith only [a,b,c,f,g,i,h,l,u,w,v,e]

theorem currentOff {k : ℕ} {r D n m d : ℤ} (hr : 0 < r) (hs : 4096*r < Q k)
    (hu : r%3 ≠ 0) (he : r%8=0) (ht : window (Q k) (r^2+Q k*D))
    (hn : 0 ≤ n) (hm : light (Q k) m) (hd : permitted (Q k) d)
    (e : r^2+Q k*D=n^2+Q k*(m+4*d)) : D%8 ∈ tags (Q k) m := by
  have hq := qp k
  have ht' := nearTop hq ht hn (by linarith [(offBounds hq hm hd).1])
  obtain ⟨j,hj⟩ := signedRoot (n:=n) hu k ⟨D-(m+4*d),by linear_combination -e⟩
  have hj' : -3 ≤ j ∧ j ≤ 3 := by
    have h1 : -(4*Q k) < Q k*j ∧ Q k*j < 4*Q k := by omega
    constructor <;> nlinarith [h1.1,h1.2]
  have hsq : n^2=(r+Q k*j)^2 := by rcases hj with hj|hj <;> rw [←hj];ring
  rw [hsq] at e
  have hp := parityOff hq hr hs ht hm hd e hj'
  have hD : D=m+4*d+2*r*j+Q k*j^2 := by
    apply mul_left_cancel₀ hq.ne'; linear_combination e
  have ho : Q k%2=1 := by
    cases k with
    | zero => decide
    | succ k => have := qm k;omega
  simp only [tags,mem_insert,mem_singleton]
  obtain ⟨l,u⟩ := hj'
  interval_cases j <;> norm_num at hp hD <;> omega
end Squares
end

/- SquareComplements.Thin -/
section
namespace Squares
open Finset
open scoped Classical
set_option maxHeartbeats 5000000
theorem diameter (s : Finset ℤ) {a b : ℤ} (ha : 0<a) (hb : 0≤b)
    (h : ∀ x ∈ s, ∀ y ∈ s, a*(x-y) ≤ b) : a*(s.card:ℤ) ≤ a+b := by
  by_cases hs : s.Nonempty
  · have sub : s ⊆ Icc (s.min' hs) (s.max' hs) :=
      fun _ hx => mem_Icc.mpr ⟨min'_le s _ hx,le_max' s _ hx⟩
    have hh := card_le_card sub
    rw [Int.card_Icc] at hh
    have he := h _ (max'_mem s hs) _ (min'_mem s hs)
    have : s.min' hs ≤ s.max' hs := min'_le s _ (max'_mem s hs)
    linarith [mul_le_mul_of_nonneg_left (show (s.card:ℤ) ≤ s.max' hs+1-s.min' hs by omega) ha.le]
  rw [not_nonempty_iff_eq_empty.mp hs,card_empty];simp;omega

noncomputable def rootSet (q p r : ℤ) :=
  (Icc 0 (4*q)).filter (fun n => 4096*(4*q-n) ≤ 4*q ∧ p ∣ n-r)

theorem rootCard (q p r : ℤ) (hq : 0 < q) (hp : 0 < p) :
    1024*p*((rootSet q p r).card:ℤ) ≤ 1024*p+q := by
  let s := rootSet q p r
  let f (n : ℤ) := (n-r)/p
  have eq (n : ℤ) (hn : n∈s) : p*f n = n-r := Int.mul_ediv_cancel' (mem_filter.mp hn).2.2
  have inj : Set.InjOn f s := by
    intro x hx y hy h
    have h1 := eq x hx; rw [h] at h1;have := eq y hy;omega
  change 1024*p*(s.card:ℤ) ≤ _
  rw [← card_image_of_injOn inj]
  apply diameter _ (by omega) hq.le
  intro u hu v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  have l := (mem_Icc.mp (mem_filter.mp hx).1).2
  have h := (mem_filter.mp hy).2.1
  linarith [eq x hx,eq y hy]

noncomputable def optionsZ (q : ℤ) := Icc (0:ℤ) (q/4200)
def target (q a r z : ℤ) := r^2+q*(16*q-24*q/4096+a+8*z)
noncomputable def zset (q a r p n : ℤ) :=
  (optionsZ q).filter (fun z => 0 ≤ target q a r z-n^2 ∧ target q a r z-n^2 ≤ 17*p^2)
noncomputable def thin (q a r p : ℤ) :=
  (rootSet q p r ∪ rootSet q p (-r)).biUnion (zset q a r p)

theorem thinCard {q p : ℤ} (a r : ℤ) (hp : 10000 ≤ p) (hs : 729*p ≤ q) :
    512*p*((thin q a r p).card:ℤ) ≤ q+7*p^2 := by
  have hq : 0 < q := by omega
  let roots := rootSet q p r ∪ rootSet q p (-r)
  have hc : 1024*p*(roots.card:ℤ) ≤ 2048*p+2*q := by
    have hh : (roots.card:ℤ) ≤ ((rootSet q p r).card:ℤ)+(rootSet q p (-r)).card := by
      exact_mod_cast (card_union_le (rootSet q p r) (rootSet q p (-r)))
    linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 1024*p by omega),
      rootCard q p r hq (by omega),rootCard q p (-r) hq (by omega)]
  have hZ (n : ℤ) : 8*q*((zset q a r p n).card:ℤ) ≤ 8*q+17*p^2 := by
    apply diameter _ (by omega) (by positivity)
    intro x hx y hy
    have u := (mem_filter.mp hx).2.2
    have l := (mem_filter.mp hy).2.1
    unfold target at u l
    linarith
  have ht : 8*q*((thin q a r p).card:ℤ) ≤ (roots.card:ℤ)*(8*q+17*p^2) := by
    have hs' : ((thin q a r p).card:ℤ) ≤ ∑ n ∈ roots, ((zset q a r p n).card:ℤ) := by
      exact_mod_cast (card_biUnion_le (s:=roots) (t:=zset q a r p))
    refine (mul_le_mul_of_nonneg_left hs' (by omega : 0 ≤ 8*q)).trans ?_
    rw [mul_sum]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (fun n (_ : n∈roots) => hZ n)
  apply le_of_mul_le_mul_left _ (show 0 < 16*q by omega)
  linarith only [mul_le_mul_of_nonneg_left ht (show 0≤1024*p by omega),
    mul_le_mul_of_nonneg_right hc (show 0≤8*q+17*p^2 by positivity),
    mul_le_mul_of_nonneg_right hs (show 0 ≤ p^2 by positivity),
    mul_le_mul_of_nonneg_right hp (show 0 ≤ p*q by positivity),mul_pos (show 0<p by omega) hq]

noncomputable def smallBad (q a r : ℤ) : ℕ → Finset ℤ
  | 0 => ∅
  | j+1 => smallBad q a r j ∪ if 10000 ≤ Q (j+1) then thin q a r (Q (j+1)) else ∅

theorem telescope {q : ℤ} (a r : ℤ) (j : ℕ) (hs : 729*Q j ≤ q) :
    ((Q j < 10000 ∧ smallBad q a r j = ∅) ∨
     (10000 ≤ Q j ∧ 1000*Q j*(512*((smallBad q a r j).card:ℤ)-11*Q j) ≤ q*Q j-500*q)) := by
  induction j with
  | zero => exact .inl ⟨by decide,rfl⟩
  | succ j ih =>
    have hp := qp j
    rw [qs] at hs
    specialize ih (by omega)
    rw [smallBad,qs]
    by_cases h : 10000 ≤ 3*Q j
    · rw [if_pos h]
      right;refine ⟨h,?_⟩
      have hc := thinCard a r h hs
      have hu := Int.ofNat_le.mpr (card_union_le (smallBad q a r j) (thin q a r (3*Q j)))
      rw [Int.natCast_add] at hu
      have he := mul_le_mul_of_nonneg_left hu hp.le
      rcases ih with ⟨_,ih⟩|⟨_,ih⟩
      · rw [ih,card_empty,Int.natCast_zero] at he
        rw [ih]
        linarith only [hc,he,mul_le_mul_of_nonneg_right h (show 0≤q by omega),show 0≤q by omega,sq_nonneg (Q j)]
      · linarith only [hc,he,ih,sq_nonneg (Q j)]
    · rw [if_neg h,union_empty]
      left;exact ⟨by omega,(ih.resolve_right (by rintro ⟨hh,_⟩;omega)).2⟩

theorem smallCard {q : ℤ} (a r : ℤ) (j : ℕ) (hs : 729*Q j ≤ q) :
    30000*((smallBad q a r j).card:ℤ) ≤ q := by
  have hp := qp j
  rcases telescope a r j hs with ⟨_,he⟩|⟨_,he⟩
  · rw [he,card_empty];omega
  apply le_of_mul_le_mul_left _ hp
  linarith only [he,mul_le_mul_of_nonneg_right hs hp.le,sq_nonneg (Q j),show 0≤q by omega]

theorem smallIncl (q a r : ℤ) {l j : ℕ} (h : l ≤ j) (hp : 10000 ≤ Q l) :
    thin q a r (Q l) ⊆ smallBad q a r j := by
  induction j,h using Nat.le_induction with
  | base =>
    cases l with
    | zero => change 10000 ≤ 1 at hp;omega
    | succ l => rw [smallBad,if_pos hp];exact subset_union_right
  | succ j _ ih => rw [smallBad];exact ih.trans subset_union_left
end Squares
end

/- SquareComplements.Grid -/
section
namespace Squares
open Finset
open scoped Classical
set_option maxHeartbeats 5000000
def bases (i : ℤ) : Finset ℤ := if i=2 then {8,16,56,64} else {16,32,40,56}
noncomputable def grid (q i : ℤ) :=
  (Ico 0 (q/294912) ×ˢ bases i).image (fun z => 72*z.1+z.2)

theorem baseInfo {b i : ℤ} (hb : b ∈ bases i) :
    0 < b ∧ b < 72 ∧ b%8=0 ∧
    (b=16 ∨ b=56 ∨ ((b=8 ∨ b=64) ∧ i=2) ∨ ((b=32 ∨ b=40) ∧ i≠2)) := by
  unfold bases at hb
  split at hb <;> simp only [mem_insert,mem_singleton] at hb <;> omega

theorem gridCard {q : ℤ} (i : ℤ) (hq : 10000000 ≤ q) :
    q ≤ 80000*((grid q i).card:ℤ) := by
  have h : (bases i).card=4 := by unfold bases;split <;> decide
  unfold grid
  rw [card_image_of_injOn,card_product,h,Int.card_Ico];push_cast;omega
  rintro ⟨x,b⟩ hx ⟨y,c⟩ hy e
  have hb := baseInfo (mem_product.mp hx).2
  have hc := baseInfo (mem_product.mp hy).2
  dsimp at e hb hc
  exact Prod.ext (by dsimp;omega) (by dsimp;omega)

theorem gridInfo {r i q : ℤ} (hi : I3 i) (hr : r ∈ grid q i) :
    0 < r ∧ 4096*r < q ∧ r%8=0 ∧ r%3≠0 ∧
    (r^2%9=4 ∨ (r^2%9=7 ∧ i≤1) ∨ (r^2%9=1 ∧ i=2)) := by
  obtain ⟨⟨x,b⟩,hm,e⟩ := mem_image.mp hr
  obtain ⟨hx,hb⟩ := mem_product.mp hm
  rw [mem_Ico] at hx
  obtain ⟨l,u,g,h⟩ := baseInfo hb
  dsimp at *
  unfold I3 at hi
  have h9 : (r%9=2 ∨ r%9=7) ∨ ((r%9=4 ∨ r%9=5) ∧ i≤1) ∨ ((r%9=1 ∨ r%9=8) ∧ i=2) := by omega
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  rw [sq,Int.mul_emod]
  rcases h9 with (a|a)|⟨a|a,t⟩|⟨a|a,t⟩ <;> rw [a] <;> omega

theorem winGrid {q a r z : ℤ} (hq : 10000000 ≤ q) (ha : 0 ≤ a ∧ a < 8)
    (hr : 0 < r) (hs : 4096*r < q) (hz : z ∈ optionsZ q) :
    window q (target q a r z) := by
  obtain ⟨l,u⟩ := mem_Icc.mp hz
  have hd : 32768*(24*q/4096-a-8*z) ≥ 129*q := by omega
  have hl : 4096*(24*q/4096-a-8*z) ≤ 24*q := by omega
  have hp : 0 < q := by omega
  unfold window target
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hd hp.le,mul_self_lt_mul_self (by omega : 0≤4096*r) hs,sq_nonneg q]
  · linarith only [mul_le_mul_of_nonneg_left hl hp.le,sq_nonneg r]

noncomputable def clean (j : ℕ) (q a r : ℤ) := optionsZ q \ smallBad q a r j
noncomputable def strip (j : ℕ) (q a i r : ℤ) :=
  (clean j q a r).image (fun z => i+target q a r z)
noncomputable def field (j : ℕ) (q a i : ℤ) := (grid q i).biUnion (strip j q a i)

theorem stripCard {q : ℤ} {j : ℕ} (h : 729*Q j ≤ q) (a i r : ℤ) :
    q ≤ 5000*((strip j q a i r).card:ℤ) := by
  have hp := qp j
  have hq : 0 < q := by omega
  have hc := smallCard a r j h
  have hg := le_card_sdiff (t:=optionsZ q) (s:=smallBad q a r j)
  unfold strip clean
  rw [card_image_of_injective]
  · unfold optionsZ at *
    rw [Int.card_Icc] at hg
    omega
  intro x y e
  dsimp [target] at e
  have hx := mul_left_cancel₀ hq.ne' (add_left_cancel (add_left_cancel e))
  omega

theorem fieldCard {k j : ℕ} (i a : ℤ) (hi : I3 i) (hq : 10000000 ≤ Q k)
    (h : 729*Q j ≤ Q k) :
    Q k^2 ≤ 400000000*((field j (Q k) a i).card:ℤ) := by
  have dis : (grid (Q k) i : Set ℤ).PairwiseDisjoint (strip j (Q k) a i) := by
    intro r hr s hs ne
    apply disjoint_left.mpr
    intro t ht ht'
    obtain ⟨z,_,e⟩ := mem_image.mp ht
    obtain ⟨w,_,g⟩ := mem_image.mp ht'
    obtain ⟨r1,r2,_,ru,_⟩ := gridInfo hi hr
    obtain ⟨s1,s2,_⟩ := gridInfo hi hs
    have hdiv : Q k ∣ s^2-r^2 := by
      unfold target at e g
      exact ⟨8*(z-w),by linear_combination g-e⟩
    have small (x : ℤ) (d : Q k ∣ x) (l : -(Q k)<x) (u : x<Q k) : x=0 := by
      obtain ⟨v,e⟩ := d
      rcases lt_trichotomy v 0 with v'|v'|v'
      · nlinarith
      · rw [e,v',mul_zero]
      · nlinarith
    rcases twoRoots ru k hdiv with d|d
    · have := small _ d (by omega) (by omega);omega
    · have := small _ d (by omega) (by omega);omega
  unfold field
  rw [card_biUnion dis,Nat.cast_sum]
  have hsum := sum_le_sum (s:=grid (Q k) i) (fun r _ => stripCard h a i r)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hsum
  linarith only [hsum,mul_le_mul_of_nonneg_right (gridCard i hq) (qp k).le]
end Squares
end

/- SquareComplements.Exclusion -/
section
namespace Squares
open Finset Filter
open scoped Classical
set_option maxHeartbeats 5000000

abbrev Offsets := ℕ → Finset ℤ
def sublinear (M : Offsets) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ m ∈ M k, |(m:ℝ)| ≤ ε*Q k
def moves (i : ℤ) (f : Rules) (M : Offsets) : Set ℤ := {b | 0 < b ∧
  ((∃ c l d, I3 c ∧ i≠c ∧ b=c+Q l*d ∧ allows (f c l) (Q l) d) ∨
   (∃ l, ∃ m ∈ M l, ∃ d, permitted (Q l) d ∧ b=i+Q l*(m+4*d)))}
def hasSquare (S : Set ℤ) (t : ℤ) := ∃ b ∈ S, ∃ n : ℤ, 0≤n ∧ t=b+n^2
noncomputable def fixedTerms (i : ℤ) (M : Offsets) (L : ℕ) :=
  Icc 1 38 ∪ (range L).biUnion (fun l =>
    (M l ×ˢ Icc (1:ℤ) (4*Q l)).image (fun y => i+Q l*(y.1+4*y.2)))

theorem sixSteps (j : ℕ) : Q (j+6) = 729*Q j := by
  unfold Q;rw [pow_add];ring

theorem excludeMoving {j l : ℕ} {r a z m d n : ℤ} (hp : 10000 ≤ Q l)
    (hr : 0 < r) (hs : 4096*r < Q (j+6)) (hu : r%3≠0) (he : r%8=0)
    (hz : z ∈ clean j (Q (j+6)) a r)
    (ht : window (Q (j+6)) (target (Q (j+6)) a r z))
    (hn : 0≤n) (hm : light (Q l) m) (hd : permitted (Q l) d)
    (h : target (Q (j+6)) a r z=n^2+Q l*(m+4*d)) :
    l = j+6 ∧ (16*Q (j+6)-24*Q (j+6)/4096+a+8*z)%8 ∈ tags (Q (j+6)) m := by
  have hq := qp (j+6)
  have b := offBounds (qp l) hm hd
  rcases lt_trichotomy l (j+6) with hl|hl|hl
  · exfalso
    have hle : n^2 ≤ target (Q (j+6)) a r z := by linarith [b.1]
    have ht' : target (Q (j+6)) a r z-n^2 ≤ 17*Q l^2 := by linarith [b.2]
    have hx := monoQ (show l+1 ≤ j+6 by omega)
    rw [qs] at hx
    obtain ⟨u,eu⟩ := dividesQ hl.le
    have hy : Q l ∣ n^2-r^2 := by
      unfold target at h
      refine ⟨u*(16*Q (j+6)-24*Q (j+6)/4096+a+8*z)-(m+4*d),?_⟩
      linear_combination -h+(16*Q (j+6)-24*Q (j+6)/4096+a+8*z)*eu
    have roots := twoRoots hu l hy
    by_cases hj : l≤j
    · have hsmall : 729*Q l ≤ Q (j+6) := by rw [sixSteps]; have := monoQ hj;omega
      have hs' := span hq (qp l) hsmall ht hn ht'
      have hnear := nearTop hq ht hn hle
      have hz' := Finset.mem_sdiff.mp hz
      apply hz'.2
      apply smallIncl _ _ _ hj hp
      refine mem_biUnion.mpr ⟨n,?_,mem_filter.mpr ⟨hz'.1,by omega,ht'⟩⟩
      rcases roots with g|g
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,by omega⟩,hs',g⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,by omega⟩,hs',by rwa [sub_neg_eq_add]⟩)
    have hbig : Q (j+6) ≤ 256*Q l := by
      have hm' := monoQ (show j+1 ≤ l by omega)
      rw [qs] at hm'
      rw [sixSteps];omega
    have hx' := midOff hq (qp l) hx hbig ht hn hle hr hs (dvd_mul_of_dvd_right (dividesQ hl.le) 4) roots
    exact (not_lt.mpr ht') hx'
  · subst l
    exact ⟨rfl,currentOff hr hs hu he ht hn hm hd h⟩
  · have hx := monoQ (show (j+6)+1 ≤ l by omega)
    rw [qs] at hx
    have hh := higherOff hq hx ht hm hd
    nlinarith [sq_nonneg n]

theorem gridWindow {j : ℕ} {i a t : ℤ} (hi : I3 i) (ha : 0 ≤ a ∧ a < 8)
    (hq : 10000000 ≤ Q (j+6)) (h : t ∈ field j (Q (j+6)) a i) :
    window (Q (j+6)) (t-i) := by
  obtain ⟨r,hr,hslice⟩ := mem_biUnion.mp h
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hslice
  obtain ⟨hl,hs,_⟩ := gridInfo hi hr
  rw [add_sub_cancel_left]
  exact winGrid hq ha hl hs (Finset.mem_sdiff.mp hz).1

theorem escape {j L : ℕ} {i a t : ℤ} (hi : I3 i) (ha : 0 ≤ a ∧ a < 8)
    (hq : 10000000 ≤ Q (j+6)) (h : t ∈ field j (Q (j+6)) a i)
    {M : Offsets} (hf : free (M (j+6)) (Q (j+6)) (16*Q (j+6)-24*Q (j+6)/4096+a))
    (hl : ∀ l ≥ L, 10000 ≤ Q l ∧ ∀ m ∈ M l, light (Q l) m)
    {f : Rules} {b n : ℤ} (hb : b ∈ moves i f M) (hn : 0≤n) (e : t=b+n^2) :
    b ∈ fixedTerms i M L := by
  have ht := gridWindow hi ha hq h
  obtain ⟨r,hr,hslice⟩ := mem_biUnion.mp h
  obtain ⟨z,hz,et⟩ := mem_image.mp hslice
  obtain ⟨h1,h2,h3,h4,h5⟩ := gridInfo hi hr
  have hT : t-i=target (Q (j+6)) a r z := by omega
  rw [hT] at ht
  obtain ⟨bp,ho|ho⟩ := hb
  · obtain ⟨c,l,d,hc,ne,eb,hdo⟩ := ho
    by_cases g : 2 ≤ l
    · have hr9 : (t-i)%9=r^2%9 := by
        rw [hT];unfold target
        obtain ⟨u,eu⟩ := nineQ (k:=j+6) (by omega)
        rw [eu,mul_assoc 9,Int.add_mul_emod_self_left]
      exfalso
      apply cross9 (n:=n) (t:=t-i) hi hc ne (by rw [hr9];exact h5)
      rw [show i+(t-i)-c-n^2=Q l*d by omega]
      exact dvd_mul_of_dvd_left (nineQ g) _
    · have hu := monoQ (show l≤1 by omega)
      change Q l ≤ 3 at hu
      have hi' := hc.2
      have hh := hdo.2.1
      exact mem_union_left _ (mem_Icc.mpr ⟨bp,by nlinarith [qp l]⟩)
  · obtain ⟨l,m,hm,d,hd,eb⟩ := ho
    by_cases g : L≤l
    · obtain ⟨hp,hm'⟩ := hl l g
      obtain ⟨rfl,hbad⟩ := excludeMoving hp h1 h2 h4 h3 hz ht hn (hm' m hm) hd
        (by rw [←hT,e,eb];ring)
      rw [Int.add_mul_emod_self_left] at hbad
      exact (hf (mem_biUnion.mpr ⟨m,hm,hbad⟩)).elim
    · have := hd.1
      have := qp l
      exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_range.mpr (by omega),
        mem_image.mpr ⟨(m,d),mem_product.mpr ⟨hm,mem_Icc.mpr ⟨by dsimp;omega,hd.2.1⟩⟩,eb.symm⟩⟩)
end Squares
end

/- SquareComplements.Misses -/
section
namespace Squares
open Filter Finset Real
open scoped Classical
set_option maxHeartbeats 5000000

noncomputable def missing (S : Set ℤ) (i q : ℤ) :=
  (Icc i (i+16*q^2)).filter (fun t => window q (t-i) ∧ ¬hasSquare S t)
noncomputable def nuisance (W : Finset ℤ) (q : ℤ) :=
  (W ×ˢ Icc (0:ℤ) (4*q)).image (fun y => y.1+y.2^2)

theorem nuisanceCard {W : Finset ℤ} {q : ℤ} (hq : 0<q)
    (hw : 100000000000*(W.card:ℤ) ≤ q) :
    20000000000*((nuisance W q).card:ℤ) ≤ q^2 := by
  have h : ((nuisance W q).card:ℤ) ≤ (W.card:ℤ)*(4*q+1) := by
    unfold nuisance
    refine (Int.ofNat_le.mpr card_image_le).trans ?_
    rw [card_product,Int.card_Icc,Int.natCast_mul,Int.toNat_of_nonneg (by omega : 0 ≤ 4*q+1-0)]
    simp
  nlinarith [mul_le_mul_of_nonneg_left hw hq.le,show 0≤(W.card:ℤ) by omega]

theorem missCount {i : ℤ} (hi : I3 i) (f : Rules) (M : Offsets) (S : Set ℤ)
    (hS : ∀ b ∈ S, 0<b) {j L : ℕ} (hq : 10000000 ≤ Q (j+6))
    (hM : (M (j+6)).card ≤ 2)
    (hl : ∀ l ≥ L, 10000 ≤ Q l ∧ ∀ m ∈ M l, light (Q l) m)
    (hw : 100000000000*((fixedTerms i M L ∪ trunc S (17*Q (j+6)^2)).card:ℤ) ≤ Q (j+6)) :
    Q (j+6)^2 ≤ 4096^2*25*((missing (moves i f M ∪ S) i (Q (j+6))).card:ℤ) := by
  let q := Q (j+6)
  let W := fixedTerms i M L ∪ trunc S (17*q^2)
  obtain ⟨a,l,u,hf⟩ := freeChoice q _ hM
  have inc : field j q a i \ nuisance W q ⊆ missing (moves i f M ∪ S) i q := by
    intro t ht
    obtain ⟨ht,hnot⟩ := Finset.mem_sdiff.mp ht
    have ht' := gridWindow hi ⟨l,u⟩ hq ht
    change window q (t-i) at ht'
    have hb : i ≤ t ∧ t ≤ i+16*q^2 := by
      unfold window at ht'
      constructor <;> linarith [sq_nonneg q,ht'.1,ht'.2]
    refine mem_filter.mpr ⟨mem_Icc.mpr hb,ht',?_⟩
    rintro ⟨b,hb',n,hn,e⟩
    have bp : 0 < b := hb'.elim (fun g => g.1) (hS b)
    have hq' : 10000000 ≤ q := hq
    have hi' := hi.2
    have hn' : n ≤ 4*q := by
      by_contra! g
      nlinarith [hb.2,show 4*q+1 ≤ n by omega]
    apply hnot
    have hm : b∈W := by
      rcases hb' with g|g
      · exact mem_union_left _ (escape hi ⟨l,u⟩ hq ht hf hl g hn e)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨bp,by nlinarith [hb.2,sq_nonneg n]⟩,g⟩)
    exact mem_image.mpr ⟨(b,n),mem_product.mpr ⟨hm,mem_Icc.mpr ⟨hn,hn'⟩⟩,e.symm⟩
  have c := card_le_card inc
  have d := le_card_sdiff (nuisance W q) (field j q a i)
  have hb := nuisanceCard (qp (j+6)) hw
  have hg := fieldCard i a hi hq (sixSteps j).symm.le
  dsimp [q,W] at c d
  omega

theorem smallOffsets (M : Offsets) (h : sublinear M) :
    ∀ᶠ k in atTop, 10000 ≤ Q k ∧ ∀ m ∈ M k, light (Q k) m := by
  filter_upwards [grow 10000,h (1/4096) (by norm_num)] with k hk hm
  refine ⟨hk,?_⟩
  intro m hmem
  obtain ⟨l,u⟩ := abs_le.mp (hm m hmem)
  exact ⟨by exact_mod_cast (show -(Q k:ℝ) ≤ 4096*(m:ℝ) by linarith),
         by exact_mod_cast (show 4096*(m:ℝ) ≤ (Q k:ℝ) by linarith)⟩

theorem sparseTerms (W : Finset ℤ) (S : Set ℤ) (h : Tendsto (R S) atTop (nhds 0)) :
    ∀ᶠ k in atTop, 100000000000*((W ∪ trunc S (17*Q k^2)).card:ℤ) ≤ Q k := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/1000000000000)))
  filter_upwards [grow ⌈A⌉,grow (200000000000*(W.card:ℤ))] with k ha hw
  have hp := qp k
  have hq : 0 < (Q k:ℝ) := by exact_mod_cast hp
  let N := 17*Q k^2
  have hh : ⌈A⌉ ≤ N := by dsimp [N]; nlinarith
  have hN : 0 < (N:ℝ) := by dsimp [N];push_cast;positivity
  have hr := hA N ((Int.le_ceil A).trans (by exact_mod_cast hh))
  unfold R at hr;rw [Int.floor_intCast] at hr
  have hs : √(N:ℝ) ≤ 5*(Q k:ℝ) := by
    rw [sqrt_le_iff];dsimp [N];push_cast;constructor <;> nlinarith
  have hu := (div_lt_iff₀ (sqrt_pos_of_pos hN)).mp hr
  have hb : 200000000000*((trunc S N).card:ℤ) ≤ Q k := by
    exact_mod_cast (show 200000000000*((trunc S N).card:ℝ) ≤ (Q k:ℝ) by linarith)
  have hc := card_union_le W (trunc S N)
  change 100000000000*((W ∪ trunc S N).card:ℤ) ≤ Q k
  omega
end Squares
end

/- SquareComplements.Proposition3 -/
section
namespace Squares
open Filter Finset Real
set_option maxHeartbeats 4000000

-- A quantitative strengthening. Only the eventually stated linear bound on
-- offsets is needed. All earlier scales go into the fixed finite set.
theorem stronger_obstruction (i : ℤ) (hi : I3 i) (f : Rules) (M : Offsets)
    (size : ∀ k, (M k).card ≤ 2)
    (lightly : ∀ᶠ k in atTop, ∀ m ∈ M k, light (Q k) m)
    (S : Set ℤ) (hS : ∀ b ∈ S, 0<b) (sparse : Tendsto (R S) atTop (nhds 0)) :
    ∀ᶠ k in atTop, Q k^2 ≤ 4096^2*25*((missing (moves i f M ∪ S) i (Q k)).card:ℤ) := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp ((grow 10000).and lightly)
  filter_upwards [eventually_ge_atTop (6:ℕ),grow 10000000,
    sparseTerms (fixedTerms i M L) S sparse] with k hk hq hw
  obtain ⟨j,hj⟩ : ∃ j : ℕ, k=j+6 := ⟨k-6,by omega⟩
  subst k
  exact missCount hi f M S hS hq (size _) hL hw

theorem proposition_three (i : ℤ) (hi : I3 i) (f : Rules) (M : Offsets)
    (size : ∀ k, (M k).card ≤ 2) (small : sublinear M)
    (S : Set ℤ) (hS : ∀ b ∈ S, 0<b) (sparse : Tendsto (R S) atTop (nhds 0)) :
    ∀ᶠ k in atTop, ((1:ℝ)/4096)^2 * (Q k:ℝ)^2/40 ≤
      ((missing (moves i f M ∪ S) i (Q k)).card:ℝ) := by
  have hl := (smallOffsets M small).mono (fun _ h => h.2)
  filter_upwards [stronger_obstruction i hi f M size hl S hS sparse] with k h
  have h' : (Q k:ℝ)^2 ≤ 4096^2*25*((missing (moves i f M ∪ S) i (Q k)).card:ℝ) := by
    exact_mod_cast h
  linarith only [h',sq_nonneg (Q k:ℝ)]

theorem proposition_three_base (i : ℤ) (hi : I3 i) (f : Rules) (M : Offsets)
    (size : ∀ k, (M k).card ≤ 2) (small : sublinear M) :
    ∀ᶠ k in atTop, ((1:ℝ)/4096)^2 * (Q k:ℝ)^2/40 ≤
      ((missing (moves i f M) i (Q k)).card:ℝ) := by
  have h : Tendsto (R ∅) atTop (nhds 0) := by
    have he : R ∅ = fun _ => 0 := by funext x;simp [R,trunc]
    rw [he];exact tendsto_const_nhds
  simpa only [Set.union_empty] using proposition_three i hi f M size small ∅ (by simp) h
#print axioms stronger_obstruction
#print axioms proposition_three
#print axioms proposition_three_base
end Squares
end

/- SquareComplements -/
section
/-!
Erdős Problem 33: An Improved Upper Bound for Additive Complements of the Squares
C. M. Hong, Theorems 1 and 2 and Proposition 3. See README.md for the correspondence and reproducibility.
-/
open Real Filter
namespace Squares
open scoped Classical

-- A statement with no abbreviation for either the counting function or its normalization.
theorem full_theorem_one :
    (∀ a ∈ A, 0 < a) ∧
    (∀ t : ℤ, 2 ≤ t → ∃ a ∈ A, ∃ n : ℤ, 0 < n ∧ t = a+n^2) ∧
    (∀ X : ℝ, 1 ≤ X →
      (((Finset.Icc (1:ℤ) ⌊X⌋).filter (fun a => a ∈ A)).card : ℝ)
       ≤ (3145/702)*√X + 300*log (2*X)) ∧
    (limsup (fun X : ℝ =>
       (((Finset.Icc (1:ℤ) ⌊X⌋).filter (fun a => a ∈ A)).card : ℝ) / √X)
       atTop = (3145:ℝ)/702) ∧
    4/π ≤ optimum ∧ optimum ≤ 3145/702 := by
  refine ⟨theorem_one.1, theorem_one.2.1, ?_, ?_, interval⟩
  · intro X h
    have e := uniform X h
    unfold AX count initial B at e
    push_cast at e
    exact e
  · change limsup (R A) atTop = B
    rw [ourRatio,exactLimit]
#print axioms full_theorem_one
end Squares
end

