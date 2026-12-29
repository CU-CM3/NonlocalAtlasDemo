module
public import NonLocalLib.Kernel.DirectionTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorbing the orientation sign into the jump density
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}
open NonLocalLib.Kernel.SliceLimit (Test jumps)
open scoped ContDiff
variable {a b : ℝ} {D : Set E} {w f g : E → ℝ}

def orientedValue (N : E → E) (e : E) (f : E → ℝ) (x : E) :=
  if ⟪N x,e⟫ < 0 then -f x else f x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sign_nonzero (N : E → E) (e : E) (f : E → ℝ) (x : E) :
    orientedValue N e f x ≠ 0 ↔ f x ≠ 0 := by
  unfold orientedValue
  split <;> simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sign_factor (N : E → E) (e : E) (f : E → ℝ) (x : E) :
    |⟪N x,e⟫| * orientedValue N e f x = f x * ⟪N x,e⟫ := by
  by_cases h : ⟪N x,e⟫ < 0
  · rw [orientedValue,ite_eq_left h,abs_of_neg h]; ring
  rw [orientedValue,ite_eq_right h,abs_of_nonneg (le_of_not_gt h),mul_comm]

omit [FiniteDimensional ℝ E] in
theorem dot_measurable (hn : Measurable N) (e : E) :
    Measurable (fun x => ⟪N x,e⟫) :=
  (show Continuous (fun v : E => ⟪v,e⟫) by fun_prop).measurable.comp hn

omit [FiniteDimensional ℝ E] in
theorem sign_measurable (hn : Measurable N) (e : E) (hf : Measurable f) :
    Measurable (orientedValue N e f) :=
  Measurable.ite (measurableSet_lt (dot_measurable hn e) measurable_const) hf.neg hf

omit [FiniteDimensional ℝ E] in
theorem sign_integrable (hn : Measurable N)
    (hi : IntegrableOn (fun x => f x * ⟪N x,e⟫) J (surface k E)) :
    Integrable (orientedValue N e f) (projected k J N e) := by
  have hm : Measurable (fun x => ENNReal.ofReal |⟪N x,e⟫|) := ((continuous_abs (G:=ℝ)).measurable.comp (dot_measurable hn e)).ennreal_ofReal
  rw [projected,integrable_withDensity_iff hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  unfold IntegrableOn at hi
  apply hi.congr
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (abs_nonneg _),mul_comm (orientedValue N e f x),sign_factor]

omit [FiniteDimensional ℝ E] in
theorem sign_test (hn : Measurable N) (φ : E → ℝ) (J : Set E) (k : ℕ) (e : E) (g : E → ℝ) :
    (∫ x, orientedValue N e g x * φ x ∂projected k J N e) =
      ∫ x in J, g x * ⟪N x,e⟫ * φ x ∂surface k E := by
  have hm : Measurable (fun x => ENNReal.ofReal |⟪N x,e⟫|) :=
    ((continuous_abs (G:=ℝ)).measurable.comp (dot_measurable hn e)).ennreal_ofReal
  rw [projected,integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul,← mul_assoc,sign_factor]

#print axioms sign_nonzero
#print axioms sign_factor
#print axioms dot_measurable
#print axioms sign_measurable
#print axioms sign_integrable
#print axioms sign_test

end NonLocalLib.Kernel.Slicing
