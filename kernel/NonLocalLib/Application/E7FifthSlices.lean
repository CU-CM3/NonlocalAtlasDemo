module

public import NonLocalLib.Application.E7FifthWeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# E7 · Recovering every positive time from spacetime tests

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–20.
Continuity of bounded spatial averages upgrades the rectangle result
to each time, followed by localization on a countable family of balls.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {R l : ℝ} {S : Set E} {W : ℝ → E → ℝ}

theorem left_average {f : ℝ → ℝ} (ht : 0 < t) (hf : ContinuousOn f (Ioi 0))
    (hb : ∀ l, 0 < l → l < t → (∫ τ in Icc l t, f τ) ≤ (t-l)*B) :
    f t ≤ B := by
  by_contra! h
  obtain ⟨b,hb₀,hb'⟩ := exists_between h
  have he : {x : ℝ | 0 < x ∧ b < f x} ∈ 𝓝 t :=
    inter_mem (Ioi_mem_nhds ht) ((hf.continuousAt (Ioi_mem_nhds ht)).eventually
      (lt_mem_nhds hb'))
  obtain ⟨a,ha,hs⟩ := exists_Ioc_subset_of_mem_nhds he ⟨0,ht⟩
  obtain ⟨l,hl,hl'⟩ := exists_between ha
  have hl₀ := (hs (show l ∈ Ioc a t from ⟨hl,hl'.le⟩)).1
  have hi : IntegrableOn f (Icc l t) :=
    (hf.mono (show Icc l t ⊆ Ioi 0 from fun _ hx => hl₀.trans_le hx.1)).integrableOn_Icc
  have hm := setIntegral_mono_on (integrableOn_const (C:=b)
    (measure_Icc_lt_top (μ:=volume)).ne) hi measurableSet_Icc
    (fun _ hx => (hs (Icc_subset_Ioc_left hl hx)).2.le)
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hl'.le),
    smul_eq_mul] at hm
  exact (not_le_of_gt (mul_lt_mul_of_pos_left hb₀ (sub_pos.mpr hl'))) (hm.trans (hb _ hl₀ hl'))

omit [Nontrivial E] in
theorem slice {f : E → ℝ} (ht : 0 < t) (hf : Integrable f)
    (hU : FromRegularized s c k L U)
    (hb : ∀ S : Set E, MeasurableSet S → ∀ R, S ⊆ closedBall (0:E) R →
      ∀ l, 0 < l → l < t → box U l t S ≤ (t-l)*(∫ x in S, f x)) :
    U t ≤ᵐ[volume] f := by
  have hn : ∀ᵐ x : E, ∀ n : ℕ, x ∈ closedBall (0:E) n → U t x ≤ f x := by
    apply ae_all_iff.mpr
    intro n
    apply (ae_restrict_iff' measurableSet_closedBall).mp
    refine ae_le_of_forall_setIntegral_le (hU.space _ ht).integrableOn hf.integrableOn ?_
    intro S hm _
    rw [Measure.restrict_restrict hm]
    let D := S ∩ closedBall (0:E) n
    have hD : MeasurableSet D := hm.inter measurableSet_closedBall
    have hd : D ⊆ closedBall (0:E) n := inter_subset_right
    exact left_average ht (hU.time _ hD _ hd) (hb _ hD _ hd)
  filter_upwards [hn] with x hx
  obtain ⟨n,h⟩ := exists_nat_gt ‖x‖
  exact hx n (by rw [mem_closedBall,dist_zero_right]; exact h.le)

theorem exponential_ae (hs : s ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hk : 0 < k) (ha : 0 < a)
    (hA : 0 < A) (hC : Speed E s c k a A L C) (hU : FromRegularized s c k L U)
    (h₀ : ∀ z, U 0 z ≤ A * exp (-a*‖z‖)) (ht : 0 < t) :
    ∀ᵐ x : E, U t x ≤ A * exp (C*t - a*‖x‖) := by
  have hf : Integrable (fun x : E => exp (C*t)*(A * exp (-a*‖x‖))) :=
    ((exponential_int E ha).const_mul A).const_mul _
  have hb : U t ≤ᵐ[volume] (fun x => exp (C*t)*(A * exp (-a*‖x‖))) := by
    apply slice ht hf hU
    intro S hm R hS l hl hl'
    rw [integral_const_mul,integral_const_mul]
    exact weak_box hs hc hk ha hA hC hU h₀ hl hl' hm hS
  filter_upwards [hb] with x hx
  apply hx.trans_eq
  rw [sub_eq_add_neg,exp_add,neg_mul]
  ring

#print axioms exponential_ae

end NonLocalLib.Application.E7Fifth
