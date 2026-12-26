module

public import NonLocalLib.Application.E6ContinueEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Weak convergence of the pressure gradients

Under a uniform energy bound, L¹ convergence of states implies
convergence of every scalar observation of their pressure gradients.
The proof applies Fatou to squares translated by a large multiple of
the observation vector. No finiteness assumption on the jump measure
or strong convergence of the gradients is needed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m D ε : ℝ} {v : Lp ℝ 1 μ} {G : Energy κ}

open E6Dissipation

theorem translated {u : ℕ → Lp ℝ 1 μ} {P : ℕ → Energy κ}
    (hκ : κ ≪ μ.prod μ) (hm : 0 < m) (hv : Power κ m v G)
    (hu : Tendsto u atTop (𝓝 v)) (hp : ∀ n, Power κ m (u n) (P n))
    (W : Energy κ) (hk : ∀ n, ‖P n - W‖^2 ≤ D) : ‖G - W‖^2 ≤ D := by
  obtain ⟨s,_,hs⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  let A := fun n => P (s n) - W
  have ha : ∀ᵐ z ∂κ, Tendsto (fun n => (A n z)^2) atTop (𝓝 (((G - W) z)^2)) := by
    filter_upwards [E6TraceGraph.pairwise hκ hs,ae_all_iff.mpr fun n => (hp n).rep,
      hv.rep,ae_all_iff.mpr fun n => Lp.coeFn_sub (P n) W,Lp.coeFn_sub G W] with z h he hg hd hd'
    rw [hd',Pi.sub_apply,hg]
    apply Filter.Tendsto.pow
    apply Filter.Tendsto.congr' _ ((((pcontinuous hm).tendsto _).comp h.1).sub
      (((pcontinuous hm).tendsto _).comp h.2) |>.sub_const (W z))
    exact Eventually.of_forall fun n => by
      simp only [A]
      rw [hd,Pi.sub_apply,he]
      rfl
  have hf (n : ℕ) : Integrable (fun z => (A n z)^2) κ :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  rw [← l2_sq]
  exact (bounded_ae hf (fun _ _ => sq_nonneg _)
    (fun n => (l2_sq _).trans_le (hk (s n))) tendsto_const_nhds
    ((Lp.stronglyMeasurable _).measurable.pow_const _) ha).2

theorem upper_close (hκ : κ ≪ μ.prod μ) (hm : 0 < m) (hv : Power κ m v G)
    (W : Energy κ) (D : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ (u : Lp ℝ 1 μ) (P : Energy κ), Power κ m u P → ‖P‖^2 ≤ D →
      dist u v < δ → ⟪P,W⟫ < ⟪G,W⟫ + ε := by
  by_contra! h
  choose u P hp hd hc hb using fun n => h _ (ε_pos n)
  have hu : Tendsto u atTop (𝓝 v) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hc n).le) ε_lim)
  let r := (|D|+1)/ε
  have hr : 0 < r := by unfold r; positivity
  have H : ‖G - r • W‖^2 ≤ D - 2*r*(⟪G,W⟫+ε) + ‖r • W‖^2 := by
    apply translated hκ hm hv hu hp
    intro n
    rw [norm_sub_sq_real,real_inner_smul_right]
    linarith only [hd n,mul_le_mul_of_nonneg_left (hb n) hr.le]
  rw [norm_sub_sq_real,real_inner_smul_right] at H
  have heq : r * ε = |D|+1 := div_mul_cancel₀ _ he.ne'
  linarith only [H,heq,le_abs_self D,abs_nonneg D,sq_nonneg ‖G‖]

theorem weak_close (hκ : κ ≪ μ.prod μ) (hm : 0 < m) (hv : Power κ m v G)
    (W : Energy κ) (D : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ (u : Lp ℝ 1 μ) (P : Energy κ), Power κ m u P → ‖P‖^2 ≤ D →
      dist u v < δ → |⟪P,W⟫ - ⟪G,W⟫| < ε := by
  obtain ⟨δ,hδ,h⟩ := upper_close hκ hm hv W D he
  obtain ⟨η,hη,h'⟩ := upper_close hκ hm hv (-W) D he
  refine ⟨min δ η,lt_min hδ hη,?_⟩
  intro u P hp hd hc
  have h₁ := h u P hp hd (lt_min_iff.mp hc).1
  have h₂ := h' u P hp hd (lt_min_iff.mp hc).2
  rw [inner_neg_right,inner_neg_right] at h₂
  rw [abs_lt]
  constructor <;> linarith only [h₁,h₂]

#print axioms weak_close

end NonLocalLib.Application.E6Continue
