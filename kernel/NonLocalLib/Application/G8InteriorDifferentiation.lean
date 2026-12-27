module

public import NonLocalLib.Application.G8InteriorOscillation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering Hölder fields and differentiating their limits
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Interior
open MeasureTheory Filter Topology Set Metric
open Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] {f : ℕ → E → Y} {u : E → Y} {Ω : Set E}
    {x y z : E} {R C σ t a b M L : ℝ} {i j : ℕ}
variable [NormedSpace ℝ Y]

def SmoothBound (u : E → Y) (Ω : Set E) (C : ℝ) :=
  ∀ x ∈ Ω, ∃ D : E →L[ℝ] Y, HasFDerivAt u D x ∧ ‖D‖ ≤ C

theorem SmoothBound.linear (h : SmoothBound u Ω C) (hc : Convex ℝ Ω) :
    LinearBound u Ω C := by
  have h₁ (x) (hx : x ∈ Ω) : DifferentiableAt ℝ u x := by
    obtain ⟨_,hd,_⟩ := h x hx
    exact hd.differentiableAt
  have h₂ (x) (hx : x ∈ Ω) : ‖fderiv ℝ u x‖ ≤ C := by
    obtain ⟨_,hd,he⟩ := h x hx
    rwa [hd.fderiv]
  exact fun _ hx _ hy => hc.norm_image_sub_le_of_norm_fderiv_le h₁ h₂ hx hy

variable [CompleteSpace Y]

theorem decay_limit (hr : 0 < R) (ha : 0 < σ) (ha' : σ < 1)
    (hc : 0 < C) (hm : 0 < M) (h₀ : SmoothBound (f 0) (ball z (R/2)) L)
    (h : Decay f (ball z (R/2)) R C σ)
    (hd : ∀ i, SmoothBound (fun y => f (i+1) y - f i y) (ball z (R/2))
      (M * (rad R i^σ / rad R i))) :
    TendstoUniformlyOn f (limit f) atTop (ball z (R/2)) ∧
    Regular (limit f) (ball z (R/2)) σ := by
  have hb := convex_ball z (R/2)
  obtain ⟨D,hD,hh⟩ := growing hr ha' hm (h₀.linear hb) (fun i => (hd i).linear hb)
  exact ⟨h.uniform hr ha,oscillation hr ha hc h hD hh⟩

theorem recover_derivative {D : ℕ → E → E →L[ℝ] Y} {d : E → E →L[ℝ] Y}
    (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (h₁ : ∀ i, ∀ x ∈ Ω, HasFDerivAt (f i) (D i x) x)
    (h₂ : TendstoUniformlyOn D d atTop Ω)
    (h₃ : ∃ x ∈ Ω, ∃ a, Tendsto (fun i => f i x) atTop (𝓝 a)) :
    (∀ x ∈ Ω, Tendsto (fun i => f i x) atTop (𝓝 (limit f x))) ∧
    (∀ x ∈ Ω, HasFDerivAt (limit f) (d x) x) := by
  obtain ⟨x,hx,a,ha⟩ := h₃
  have ht (y) (hy : y ∈ Ω) : Tendsto (fun i => f i y) atTop (𝓝 (limit f y)) := by
    have hcy := cauchy_map_of_uniformCauchySeqOn_fderiv ho hc h₂.uniformCauchySeqOn h₁ hx hy
      ha.cauchy_map
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcy)
  exact ⟨ht,fun y hy => hasFDerivAt_of_tendstoUniformlyOn ho h₂ h₁ ht hy⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ Y] [CompleteSpace Y] in
theorem Regular.congr {v : E → Y} (h : Regular u Ω σ) (he : EqOn u v Ω) :
    Regular v Ω σ := by
  obtain ⟨M,hM,hh⟩ := h
  exact ⟨M,hM,fun x hx y hy => by rw [← he hx,← he hy]; exact hh x hx y hy⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ Y] [CompleteSpace Y] in
theorem Regular.mono {U : Set E} (h : Regular u Ω σ) (hi : U ⊆ Ω) : Regular u U σ := by
  obtain ⟨M,hM,hh⟩ := h
  exact ⟨M,hM,fun x hx y hy => hh x (hi hx) y (hi hy)⟩

end NonLocalLib.Application.G8.Interior
