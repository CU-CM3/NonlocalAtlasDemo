module

public import NonLocalLib.Application.P5SmallRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# P5 · Compactness at vanishing second-moment ratio

Mengesha and Du, author manuscript (CiteSeerX edce2c174a15d778f81e675248b3a87d5987726d).
Lemma 2.8, pp. 9–10, equation (2.5). A bounded energy sequence has a
weakly convergent L² subsequence. Apply the minorant estimate to differences
of two tails. This argument does not require monotonicity of the weight.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Kernel.JumpSpace NonLocalLib.Kernel.BondHistory

variable {d : ℕ} {ρ : ℝ → ℝ} {Ω : Set (V d)}

open RadialMoment Metric
variable {U : Set (V d)} {R D : ℝ}

open BoundedAverage

theorem Confined.sub {u v : Lp (V d) 2 (fieldMeasure Ω)}
    (hu : Confined U u) (hv : Confined U v) : Confined U (u - v) := by
  filter_upwards [hu,hv,Lp.coeFn_sub u v] with x hx hy he ho
  rw [he,Pi.sub_apply,hx ho,hy ho,sub_self]

theorem graph_bounds (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r) {z : EnergySpace Ω ρ}
    {M : ℝ} (hz : ‖z‖ ≤ M) : ‖z.val.fst‖ ≤ M ∧ energy ρ z.val.fst ≤ M ^ 2 := by
  have h : ‖z‖ ^ 2 = ‖z.val.fst‖ ^ 2 + energy ρ z.val.fst :=
    (hilbertGraph Ω ρ hp).2.2.2 z
  have hh := pow_le_pow_left₀ (norm_nonneg _) hz 2
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hz)).mp
    linarith only [h,hh,energy_nonneg hp z.val.fst]
  linarith only [h,hh,sq_nonneg ‖z.val.fst‖]

-- claim: P5-result-5@1
/-- Lemma 2.8 on the fixed interior. The mass condition uses the integral
over a ball of radius ε, not the value of the profile at ε. The conclusion
is strong subsequential convergence on Ω for every bounded confined sequence
in the actual weighted jump graph. -/
theorem compact_embedding (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsCompact (closure U)) (hi : closure U ⊆ Ω)
    (hme : Measurable ρ) (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hm : LocallyIntegrable (fun z : V d => ‖z‖ ^ 2 * ρ ‖z‖) volume)
    (hs : PositiveMass d ρ)
    (hr : Tendsto (fun ε : ℝ => ε ^ 2 /
      (∫ z in ball (0:V d) ε, ‖z‖ ^ 2 * ρ ‖z‖)) (𝓝[>] 0) (𝓝 0))
    (v : ℕ → EnergySpace Ω ρ) (hv : ∀ n, constrained U (v n))
    {M : ℝ} (hM : ∀ n, ‖v n‖ ≤ M) :
    ∃ f : Lp (V d) 2 (fieldMeasure Ω), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => (v (φ n)).val.fst) atTop (𝓝 f) := by
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : IsFiniteMeasure (fieldMeasure Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hr' : smallRatio d ρ := by
    unfold smallRatio
    simp_rw [innerMoment_eq]
    exact hr
  let u := fun n => (v n).val.fst
  have hu (n : ℕ) : ‖u n‖ ≤ M := (graph_bounds hp (hM n)).1
  obtain ⟨w,φ,hφ,_,hw⟩ := Trajectory.weak_subsequence u hu
  suffices h : CauchySeq (u ∘ φ) by
    obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete h
    exact ⟨f,φ,hφ,hf⟩
  rw [Metric.cauchySeq_iff']
  by_contra! hcau
  obtain ⟨ε,hε,hbad⟩ := hcau
  choose a ha hdist using hbad
  have ht : Tendsto a atTop atTop := tendsto_atTop_mono ha tendsto_id
  let z (n : ℕ) : EnergySpace Ω ρ := v (φ (a n)) - v (φ n)
  let g (n : ℕ) := (z n).val.fst
  have hdiff (n : ℕ) : g n = u (φ (a n)) - u (φ n) := rfl
  have hz (n : ℕ) : ‖z n‖ ≤ M+M :=
    (norm_sub_le _ _).trans (add_le_add (hM _) (hM _))
  have hg (n : ℕ) : Confined U (g n) :=
    (hv _).confined.sub (hv _).confined
  have hweak : WeakZero g := by
    intro y
    simp_rw [hdiff,inner_sub_left]
    simpa only [Function.comp_apply,sub_self] using ((hw y).comp ht).sub (hw y)
  have hh := projected_vanish hΩ hc hi hme hp hm hs hr' hg (fun n => energy_finite hme hp (z n))
    (fun n => (graph_bounds hp (hz n)).2) (fun n => (graph_bounds hp (hz n)).1) hweak
  obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds hε)).exists
  rw [hdiff] at hn
  exact (hdist n).not_gt (by rwa [dist_eq_norm])

#print axioms compact_embedding

end NonLocalLib.Application.P5
