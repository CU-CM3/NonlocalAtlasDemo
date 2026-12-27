module

public import NonLocalLib.Application.I3MomentRecurrence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sum the second directional derivatives to increase the radial power by two
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I3.Moment
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace FourierTransform
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t : ℝ} {k : ℕ}
local notation "X" => Space n

variable {u g : Space n → ℝ} {w f : Space n → ℂ}
variable {x y v c : Space n} {Ω : Set (Space n)}

theorem moment_zero_dir (d : ℝ) (v x : X) :
    moment u d 0 v x = moment u d 0 0 x := by simp [moment,term]

theorem sum_term (b : OrthonormalBasis (Fin n) ℝ X) (d : ℝ) (x y : X) (hx : u x = 0) :
    ∑ i : Fin n, term u (d+4) 2 (b i) x y = term u (d+2) 0 0 x y := by
  by_cases h : y = x
  · subst y
    simp [term,hx]
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  unfold term
  rw [← Finset.sum_mul,← Finset.mul_sum,b.sum_sq_inner_left,pow_zero,mul_one,
    mul_assoc,← rpow_natCast,← rpow_add hp]
  simp only [Nat.cast_ofNat,show (2:ℝ)+-(d+4) = -(d+2) by ring]

theorem sum_moment (hu : Gap u Ω) (hd : (n:ℝ) < d) (hx : x ∈ Ω)
    (b : OrthonormalBasis (Fin n) ℝ X) :
    ∑ i : Fin n, moment u (d+4) 2 (b i) x = moment u (d+2) 0 0 x := by
  have h (i : Fin n) (_ : i ∈ Finset.univ) := term_int hu hx (b i)
    (by simp;linarith : (n:ℝ) < d+4-((2:ℕ):ℝ))
  unfold moment
  rw [← integral_finsetSum _ h]
  simp_rw [fun y => sum_term b d x y (hu.zero x hx)]

theorem raise (hu : Gap u Ω) (hd : (n:ℝ) < d) (h : Vanish u Ω d 0 0) :
    Vanish u Ω (d+2) 0 0 := by
  intro x hx
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have he (i : Fin n) : (d+2) * moment u (d+4) 2 (b i) x = moment u (d+2) 0 0 x := by
    have hz : Vanish u Ω d 0 (b i) := fun z hz => (moment_zero_dir _ _ _).trans (h z hz)
    rw [second hu hd hz hx,b.orthonormal.1 i,one_pow,one_mul,moment_zero_dir _ (b i)]
  have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => he i)
  rw [← Finset.mul_sum,sum_moment hu hd hx b,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hh
  exact (mul_eq_zero.mp (show (d+2-n)*moment u (d+2) 0 0 x = 0 by
    rw [sub_mul,sub_eq_zero];exact hh)).resolve_left (by linarith)

end NonLocalLib.Application.I3.Moment
