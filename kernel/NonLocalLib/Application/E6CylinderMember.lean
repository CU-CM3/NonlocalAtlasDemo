module

public import NonLocalLib.Application.E6CylinderUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-order tests in the energy completion
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Gradient

open E5Harmonic E6Continue.Column

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E} {σ : ℝ}

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {u v : Space E → ℝ}
local notation "ν₀" => μ.restrict Ω

variable {hσ : σ ∈ Ioo (0:ℝ) 2} {K : Set (Space E)}

variable [Nontrivial E]

theorem Regular.member (μ : Measure E) [μ.IsAddHaarMeasure] (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hσ : σ ∈ Ioo (0:ℝ) 2) (hu : Regular Ω u) :
    ∃ P : chamber μ Ω hσ, ⇑P.val =ᵐ[μ.prod vertical] field σ u ∧
      ⇑(tr μ hb hσ P) =ᵐ[μ.restrict Ω] foot u := by
  obtain ⟨L,hL,hsub,hA⟩ := hu.approx ho
  obtain ⟨D,hD⟩ := envelope μ hσ hL
  choose a ha he using fun n => hA _ (E6Dissipation.ε_pos n)
  have hi := hu.energy (μ := μ) hσ
  let F := hi.toLp _
  let A := fun n => embed μ Ω hσ (a n)
  have h₁ : Tendsto (fun n => (A n).val) atTop (𝓝 F) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h₀ := E6Dissipation.ε_lim.mul_const ‖D‖
    rw [zero_mul] at h₀
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ h₀
    intro n
    have h : Core Ω (a n).val := (a n).property
    exact local_bound hD (ha n) hsub (lift_ae hσ h) hi.coeFn_toLp
      (E6Dissipation.ε_pos n) (fun x => (he n x).2)
  have hf : F ∈ chamber μ Ω hσ :=
    (LinearMap.range (interior μ Ω hσ)).isClosed_topologicalClosure.mem_of_tendsto h₁
      (Eventually.of_forall fun n => (A n).property)
  let P : chamber μ Ω hσ := ⟨F,hf⟩
  have h₂ : Tendsto A atTop (𝓝 P) := tendsto_subtype_rng.mpr h₁
  obtain ⟨s,hs,h₃⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((tr μ hb hσ).continuous.tendsto _).comp h₂)).exists_seq_tendsto_ae
  refine ⟨P,hi.coeFn_toLp,?_⟩
  have h₄ : ∀ᵐ x ∂μ.restrict Ω, ∀ n, tr μ hb hσ (A n) x = foot (a n).val x :=
    ae_all_iff.mpr fun n => tr_test_ae ho hb hσ (a n)
  filter_upwards [h₃,h₄] with x hx hy
  have ht : Tendsto (fun n => tr μ hb hσ (A n) x) atTop (𝓝 (foot u x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) E6Dissipation.ε_lim
    rw [hy,Real.norm_eq_abs]
    exact (he n (base x)).1
  exact tendsto_nhds_unique hx (ht.comp hs.tendsto_atTop)

def slice (Φ : ℝ × Space E → ℝ) (t : ℝ) (z : Space E) := Φ (t,z)

structure Test (Ω : Set E) (Φ : ℝ × Space E → ℝ) : Prop where
  smooth : ContDiff ℝ 1 Φ
  compact : HasCompactSupport Φ
  lateral : ∀ z ∈ tsupport Φ, z.2.ofLp.1 ∈ Ω
  positive : ∀ z ∈ tsupport Φ, 0 < z.1

variable {Φ : ℝ × Space E → ℝ}

omit [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Test.slice_support (h : Test Ω Φ) (t : ℝ) :
    tsupport (slice Φ t) ⊆ Prod.snd '' tsupport Φ := by
  apply closure_minimal _ (h.compact.isCompact.image continuous_snd).isClosed
  exact fun z hz => ⟨(t,z),subset_tsupport Φ hz,rfl⟩

omit [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Test.regular (h : Test Ω Φ) (t : ℝ) : Regular Ω (slice Φ t) := by
  refine ⟨h.smooth.comp (contDiff_const.prodMk contDiff_id),
    (h.compact.isCompact.image continuous_snd).of_isClosed_subset
      (isClosed_tsupport _) (h.slice_support t),?_⟩
  intro z hz
  obtain ⟨w,hw,rfl⟩ := h.slice_support t hz
  exact h.lateral w hw

end NonLocalLib.Application.E6Cylinder
