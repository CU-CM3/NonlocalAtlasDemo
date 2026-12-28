module

public import NonLocalLib.Application.H7FifthImpulse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Uniqueness for the integrated equation without injectivity
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
open NonLocalLib.Application.H9Continue
variable [CompleteSpace E] {p q a : ℝ} {x y : ℝ → E} {smooth : Bool}
variable (A : Narrow K d θ) (ha : 0 < α) (ha' : α < 1) (S : Sectorial T K)
include A ha ha' S


theorem zero_convolution (ht : 0 < t) (hu : ContinuousOn x (Icc 0 t))
    (he : ∀ r ∈ Ioc 0 t, T (x r) + fracI α x r = 0) :
    duhamel (gammaKernel E (1+α+α)) x t = 0 := by
  obtain ⟨_,h⟩ := (stable_sub (k := 1) le_rfl (by norm_num) ha ha').exists
  have hi : IntegrableOn x (Ioo 0 t) := hu.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hK := zero_lt_one.trans_le A.size
  have hc := slab_cont A ha ha' S hK
  have hh := duhamel_frac hc hu ha ht
  have hp := lt_add_of_pos_right (1:ℝ) ha
  rw [← frac_gammaKernel h hp ha,← duhamel_frac (gammaKernel_cont h hp) hu ha ht]
  rw [duhamel,duhamel] at hh
  rw [← sub_eq_zero,← integral_sub (duhamel_frac_int hc hu ha ht)
    (duhamel_inner_int hc hi ha ht)] at hh
  refine Eq.trans ?_ hh
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have hx := slab_left A ha ha' S hK (t-r) (x r)
  have hw := eq_neg_of_add_eq_zero_left (he r ⟨hr.1,hr.2.le⟩)
  rw [hw,map_neg,smul_neg] at hx
  change gammaWeight (1+α) (t-r) • fracI α x r = _
  apply neg_inj.mp
  rw [← hx,neg_sub,add_comm,← sub_eq_add_neg]

theorem zero_primitive (ht : 0 < t) (hu : ContinuousOn x (Icc 0 t))
    (he : ∀ r ∈ Ioc 0 t, T (x r) + fracI α x r = 0) :
    taylorTail x 3 t = 0 := by
  obtain ⟨_,h⟩ := (stable_sub (k := 1) le_rfl (by norm_num) ha ha').exists
  have hi : IntegrableOn x (Ioo 0 t) := hu.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hp : 1 < 1+α+α := by linarith
  have hq : 0 < 2-α-α := by linarith
  have hx := gamma_duhamel h hp hq hi ht
  have hz : fracI (2-α-α) (duhamel (gammaKernel E (1+α+α)) x) t = 0 := by
    rw [fracI]
    refine setIntegral_eq_zero_of_forall_eq_zero (fun s hs => ?_)
    have hr := zero_convolution A ha ha' S (sub_pos.mpr hs.2)
      (hu.mono (Icc_subset_Icc le_rfl (sub_le_self t hs.1.le)))
      (fun _ h' => he _ (Ioc_subset_Ioc le_rfl (sub_le_self t hs.1.le) h'))
    rw [hr,smul_zero]
  rw [hx,show 1+α+α+(2-α-α) = ((2:ℕ):ℝ)+1 by norm_num] at hz
  refine Eq.trans ?_ hz
  rw [taylor_integral x 2]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only [gammaKernel]
  rw [divided_gamma 2 (sub_pos.mpr hs.2)]
  rfl

-- claim: H7-t4-1@1
/-- Uniqueness of the homogeneous integrated equation. The elliptic
inverse may have a kernel. Only its numerical range is used. -/
theorem integrated_zero (ht : 0 < t) (hu : ContinuousOn x (Icc 0 t))
    (he : ∀ r ∈ Ioc 0 t, T (x r) + fracI α x r = 0) :
    EqOn x (fun _ => 0) (Icc 0 t) := by
  refine vanishing_tail ht hu 2 ?_
  intro s hs
  exact zero_primitive A ha ha' S hs.1 (hu.mono (Icc_subset_Icc le_rfl hs.2))
    (fun _ hr => he _ (Ioc_subset_Ioc le_rfl hs.2 hr))

#print axioms integrated_zero

end NonLocalLib.Application.H7.Fifth
