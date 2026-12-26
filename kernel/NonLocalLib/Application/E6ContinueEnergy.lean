module

public import NonLocalLib.Application.E6ContinueWork
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Finite jump energy at every positive time

The last Euler state carries the smallest jump norm on its grid.
This gives a bound independent of the number of time steps. A
subsequence in L¹ converges pointwise almost everywhere, including
at both ends of almost every bond. Fatou transfers the bound.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m a h k t : ℝ} {J : Resolver μ} {T : Flow (bounded μ)}

variable {B : ℝ} {u : ℕ → Lp ℝ 1 μ} {v : Lp ℝ 1 μ}

/-- A changing real upper bound survives almost-everywhere passage to the limit. -/
theorem bounded_ae {f : ℕ → X → ℝ} {g : X → ℝ} {K : ℕ → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hn : ∀ n x, 0 ≤ f n x)
    (hk : ∀ n, (∫ x, f n x ∂μ) ≤ K n) (ht : Tendsto K atTop (𝓝 B))
    (hg : Measurable g) (hc : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Integrable g μ ∧ (∫ x, g x ∂μ) ≤ B := by
  have h₀ : ∀ᵐ x ∂μ, 0 ≤ g x :=
    hc.mono fun x hx => ge_of_tendsto hx (Eventually.of_forall fun n => hn n x)
  have hB : 0 ≤ B := ge_of_tendsto ht (Eventually.of_forall fun n =>
    (integral_nonneg (hn n)).trans (hk n))
  have he : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ENNReal.ofReal B := by
    calc
      _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (f n x)) atTop ∂μ :=
        lintegral_congr_ae (hc.mono fun _ hx => (ENNReal.tendsto_ofReal hx).liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) atTop :=
        lintegral_liminf_le' (fun n => (hf n).aemeasurable.ennreal_ofReal)
      _ ≤ liminf (fun n => ENNReal.ofReal (K n)) atTop := by
        refine liminf_le_liminf ?_
        refine Eventually.of_forall fun n => ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (Eventually.of_forall (hn n))]
        exact ENNReal.ofReal_le_ofReal (hk n)
      _ = ENNReal.ofReal B := (ENNReal.tendsto_ofReal ht).liminf_eq
  have hi : Integrable g μ := ⟨hg.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal h₀).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi h₀] at he
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hB).mp he⟩

theorem l2_sq (G : Energy κ) :
    (∫ z, (G z)^2 ∂κ) = ‖G‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply,sq]

theorem pcontinuous (hm : 0 < m) : Continuous (pressure m) :=
  ((continuous_rpow_const hm.le).comp (continuous_id.max continuous_const)).sub
    ((continuous_rpow_const hm.le).comp (continuous_id.neg.max continuous_const))

theorem power_limit (hκ : κ ≪ μ.prod μ) (hm : 0 < m)
    (hu : Tendsto u atTop (𝓝 v)) {P : ℕ → Energy κ} {K : ℕ → ℝ}
    (hp : ∀ n, Power κ m (u n) (P n))
    (hk : ∀ n, ‖P n‖^2 ≤ K n) (ht : Tendsto K atTop (𝓝 B)) :
    ∃ G, Power κ m v G ∧ ‖G‖^2 ≤ B := by
  obtain ⟨s,hs,hv⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  let w := pressure m ∘ (v : X → ℝ)
  have hw : Measurable w := (pcontinuous hm).measurable.comp (Lp.stronglyMeasurable v).measurable
  have hz : Measurable (inc w) := (hw.comp measurable_fst).sub (hw.comp measurable_snd)
  have ha : ∀ᵐ z ∂κ, Tendsto (fun n => (P (s n) z)^2) atTop (𝓝 ((inc w z)^2)) := by
    filter_upwards [E6TraceGraph.pairwise hκ hv,ae_all_iff.mpr fun n => (hp n).rep] with z h he
    apply Filter.Tendsto.pow
    apply Filter.Tendsto.congr' _ ((((pcontinuous hm).tendsto _).comp h.1).sub
      (((pcontinuous hm).tendsto _).comp h.2))
    exact Eventually.of_forall fun n => (he (s n)).symm
  have hf (n : ℕ) : Integrable (fun z => (P (s n) z)^2) κ :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  obtain ⟨hi,hle⟩ := bounded_ae hf (fun _ _ => sq_nonneg _)
    (K := K ∘ s) (fun n => (l2_sq _).trans_le (hk (s n)))
    (ht.comp hs.tendsto_atTop) (hz.pow_const 2) ha
  have hl := (memLp_two_iff_integrable_sq hz.aestronglyMeasurable).mpr hi
  refine ⟨hl.toLp _,⟨hw,hl.coeFn_toLp⟩,?_⟩
  rw [← l2_sq]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hle
  filter_upwards [hl.coeFn_toLp] with z he
  rw [he]

theorem unique_jump {u : X → ℝ} {G P : Energy κ} (hg : Lift κ u G) (hp : Lift κ u P) :
    G = P := Lp.ext (hg.rep.trans hp.rep.symm)

theorem instant_energy (hκ : κ ≪ μ.prod μ) (hm : 0 < m) (hT : BoundedFlow κ m J T)
    (f : bounded μ) {s : ℝ≥0} (hs : 0 < s) :
    ∃ G, Power κ m (T.run s f).val G ∧ ‖G‖^2 ≤ storage μ m f.val / (s:ℝ) := by
  choose P hp hk using fun n => grid_discharge hκ hm hT.equation (E6EulerGrid.width_pos hs n) f n
  apply power_limit hκ hm (hT.limit f s hs) hp _ tendsto_const_nhds
  intro n
  have h := hk n
  rw [E6EulerGrid.exact_time] at h
  rw [le_div_iff₀ (NNReal.coe_pos.mpr hs),mul_comm]
  exact (le_add_of_nonneg_right (storage_nn hm _)).trans h

#print axioms instant_energy

end NonLocalLib.Application.E6Continue
