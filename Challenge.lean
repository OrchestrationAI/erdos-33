module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.Real.Sqrt

public section

/- An improved upper bound for additive complements of the squares. C. M. Hong, doi:10.5281/zenodo.25636949. -/
open Real Filter
open scoped Classical
namespace Hong33

theorem upper_bound : ∃ A : Set ℤ, (∀ a ∈ A, 0 < a) ∧
    (∀ t : ℤ, 2 ≤ t → ∃ a ∈ A, ∃ n : ℤ, 0 < n ∧ t = a+n^2) ∧
    (∀ X : ℝ, 1 ≤ X →
      (((Finset.Icc (1:ℤ) ⌊X⌋).filter (fun a => a ∈ A)).card : ℝ)
       ≤ (3145/702)*√X + 300*log (2*X)) ∧
    (limsup (fun X : ℝ =>
       (((Finset.Icc (1:ℤ) ⌊X⌋).filter (fun a => a ∈ A)).card : ℝ) / √X)
       atTop = (3145:ℝ)/702) :=
  by sorry

end Hong33
