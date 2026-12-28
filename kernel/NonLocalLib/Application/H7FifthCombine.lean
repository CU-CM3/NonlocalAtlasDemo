module

public import NonLocalLib.Application.H7FifthFull
public import NonLocalLib.Application.H7FifthContour
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Cancellation of the orthogonal complement and the shifted initial value
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open Real Filter Topology Set MeasureTheory
open scoped NNReal ENNReal
variable {α τ t s r p : ℝ} {x y z : ℂ} {μ : Measure ℝ}
open NonLocalLib.Application.H7Continue (b)
variable {j k m n : ℕ}
open NonLocalLib.Application.H7.OneSided
open NonLocalLib.Application
open NonLocalLib.Application.H9Continue
variable {K d θ δ R : ℝ} {q : ℂ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : E →ₗ[ℂ] E} {g x₀ : E} {Y : ℕ → E} {smooth : Bool}
variable {T : E →ₗ[ℂ] E} {f : E}
  {F G P Q : ℂ → E} {C D M : ℝ}

variable [CompleteSpace E]

theorem load_projection (S : Sectorial U K) (hK : 0 < K)
    (hz : Wedge K z) (hg : U f = U g) :
    resolve U f z = (f-g) + resolve U g z ∧ U (resolve U f z) = U (resolve U g z) := by
  have hh : U ((f-g)+resolve U g z) = U (resolve U g z) := by
    rw [map_add,map_sub,hg,sub_self,zero_add]
  have he : resolve U f z = (f-g)+resolve U g z := by
    apply same_load S hK hz
    unfold Load
    rw [hh,add_assoc,resolves S hK g z hz,sub_add_cancel]
  exact ⟨he,by rw [he,hh]⟩

theorem space_identity (S : Sectorial T K) (hK : 0 < K) (hz : Wedge K z)
    (smooth : Bool) (v : E) :
    spaceTerm smooth T z v (resolve T v z) =
      timeTerm smooth T v - timeTerm smooth T (resolve T v z) := by
  cases smooth
  · change z • T (resolve T v z) = v - resolve T v z
    exact eq_sub_of_add_eq' (resolves S hK v z hz)
  · rfl

theorem combined_symbol (A : Narrow K d θ) (ha : 0 < α) (ha' : α < 1)
    (S : Sectorial T K) (Q : Sectorial U K) (hg : U f = U g)
    (smooth : Bool) (hz : z ∈ fullRegion θ) :
    spatial smooth α T U f (resolve T f) (resolve U f) z +
      exactTime smooth α U (resolve U g) z =
        exactTime smooth α T (resolve T f) z +
          constantSymbol (timeTerm smooth U g - timeTerm smooth T f) z := by
  have hw := shift_range A ha.le ha'.le hz
  have hK := zero_lt_one.trans_le A.size
  have h := load_projection Q hK hw hg
  rw [spatial,exactTime,exactTime,constantSymbol,← smul_add,← smul_add,
    space_identity Q hK hw,space_identity S hK hw]
  congr 1
  cases smooth
  · simp only [timeTerm,Bool.false_eq_true,↓reduceIte,h.1]
    abel
  · simp only [timeTerm,↓reduceIte,h.2,hg]
    abel

theorem time_integrable (A : Narrow K d θ) (a : Sector τ t⁻¹ R θ)
    (ha : 0 < α) (ha' : α < 1) (S : Sectorial T K) (f : E) (smooth : Bool) :
    contourIntegrable (exactTime smooth α T (resolve T f)) t θ := by
  obtain ⟨D,hD,clk⟩ := clock_bound
  have l := resolves S (zero_lt_one.trans_le A.size) f
  have p := canonical_spectral A a ha ha'
  exact full_integrability (time_comparison A a ha.le ha'.le hD clk p S l
    (finite_time A a p S l smooth)
    (whole_time A (inv_pos.mp a.radius) ha.le ha'.le S l smooth)) a

theorem constant_integrable (A : Narrow K d θ) (ht : 0 < t) (v : E) :
    contourIntegrable (constantSymbol v) t θ := by
  rw [← zero_exact v (1/2)]
  exact time_integrable A (refining_sector A ht 0) (by norm_num) (by norm_num)
    (zero_sectorial _) v false

#print axioms combined_symbol
#print axioms constant_integrable

end NonLocalLib.Application.H7.Fifth
