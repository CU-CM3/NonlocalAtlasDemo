module

public import NonLocalLib.Application.E6CylinderMember
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space slices as a continuous compactly supported test in energy space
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

variable {Φ : ℝ × Space E → ℝ}

theorem differential_uniform {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → ℝ} (h : ContDiff ℝ 1 F) (hk : HasCompactSupport F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ ⦃x y : X⦄, dist x y < δ →
      dist (fderiv ℝ F x) (fderiv ℝ F y) < ε :=
  Metric.uniformContinuous_iff.mp
    ((hk.fderiv ℝ).uniformContinuous_of_continuous (h.continuous_fderiv one_ne_zero)) ε hε

omit [MeasurableSpace E] [BorelSpace E] in
theorem Test.grad_uniform (h : Test Ω Φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ s t : ℝ, dist s t < δ →
      ∀ x, ‖∇ (slice Φ s) x-∇ (slice Φ t) x‖ ≤ ε := by
  obtain ⟨δ,hδ,hd⟩ := differential_uniform h.smooth h.compact hε
  let L := ContinuousLinearMap.inr ℝ ℝ (Space E)
  have he (t : ℝ) (x : Space E) : fderiv ℝ (slice Φ t) x = (fderiv ℝ Φ (t,x)).comp L :=
    ((h.smooth.differentiable one_ne_zero (t,x)).hasFDerivAt.comp x
      ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id _))).fderiv
  have hl : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one ?_
    intro x
    change ‖((0:ℝ),x)‖ ≤ _
    simp [Prod.norm_def]
  refine ⟨δ,hδ,fun s t ht x => ?_⟩
  have hst : dist (s,x) (t,x) < δ := by simpa [Prod.dist_eq] using ht
  have h₁ := (hd hst).le
  rw [dist_eq_norm] at h₁
  unfold _root_.gradient
  rw [← map_sub,LinearIsometryEquiv.norm_map,he,he,← ContinuousLinearMap.sub_comp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hl).trans h₁)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem slice_zero {t : ℝ}
    (ht : t ∉ Prod.fst '' tsupport Φ) : slice Φ t = 0 := by
  funext z
  exact image_eq_zero_of_notMem_tsupport (f := Φ) (x := (t,z))
    (fun hz => ht ⟨(t,z),hz,rfl⟩)

theorem Test.path (h : Test Ω Φ) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] (hσ : σ ∈ Ioo (0:ℝ) 2) :
    ∃ P : ℝ → chamber μ Ω hσ, Continuous P ∧ HasCompactSupport P ∧
      (∀ t, ⇑(P t).val =ᵐ[μ.prod vertical] field σ (slice Φ t)) ∧
      (∀ t, ⇑(tr μ hb hσ (P t)) =ᵐ[μ.restrict Ω] foot (slice Φ t)) ∧
      (∀ t, t ∉ Prod.fst '' tsupport Φ → P t = 0) := by
  choose P hP hT using fun t => (h.regular t).member μ ho hb hσ
  obtain ⟨D,hD⟩ := envelope μ hσ (h.compact.isCompact.image continuous_snd)
  have hz (t : ℝ) (ht : t ∉ Prod.fst '' tsupport Φ) : P t = 0 := by
    apply Subtype.ext
    change (P t).val = (0 : Bulk μ)
    apply Lp.ext
    filter_upwards [hP t,Lp.coeFn_zero (Space E) 2 (μ.prod vertical)] with z he hz
    rw [he,hz,slice_zero ht]
    simp [field,_root_.gradient]
  refine ⟨P,?_,?_,hP,hT,hz⟩
  · rw [Metric.continuous_iff]
    intro t ε hε
    have hδ : 0 < ε/(‖D‖+1) := by positivity
    obtain ⟨r,hr,hd⟩ := h.grad_uniform hδ
    refine ⟨r,hr,fun s hs => ?_⟩
    rw [dist_eq_norm]
    have he := local_bound hD (h.slice_support s) (h.slice_support t) (hP s) (hP t) hδ (hd s t hs)
    refine lt_of_le_of_lt he ?_
    have hh := mul_lt_mul_of_pos_left (lt_add_one ‖D‖) hδ
    rwa [div_mul_cancel₀ _ (by positivity)] at hh
  have hk := h.compact.isCompact.image continuous_fst
  exact hk.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun t ht => not_not.mp fun h' => ht (hz t h')) hk.isClosed)

end NonLocalLib.Application.E6Cylinder
