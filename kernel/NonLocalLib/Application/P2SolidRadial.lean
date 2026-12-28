module

public import NonLocalLib.Application.P2Isotropy
import Mathlib.Tactic.Positivity

/-!
# P2 · Admissibility of spherical reference bonds

Silling et al., J. Elasticity 88 (2007), Definitions 3.2, 9.1 and
13.1–13.4. We use the domain of the real-valued integrals (82), (83)
and (104). Neither boundedness of the radial influence nor a lower
bound on the deformed bond length is required.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Solid
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.EdgeKernel
open NonLocalLib.Application.P2Isotropy
open scoped RealInnerProductSpace

variable {δ k α μ : ℝ} {w : ℝ → ℝ} {Y : Vec3 → Vec3}

/-- A spherical influence as in Definition 3.2 with finite weighted
volume. The radial profile off the horizon has no role. -/
structure Influence (δ : ℝ) (w : ℝ → ℝ) : Prop where
  nonneg : ∀ᵐ x ∂bonds δ, 0 ≤ w ‖x‖
  active : 0 < bonds δ {x | 0 < w ‖x‖}
  finite : Integrable (fun x : Vec3 => w ‖x‖ * ‖x‖^2) (bonds δ)

theorem Influence.pos (h : Influence δ w) : 0 < mass δ w := by
  have hn : 0 ≤ᵐ[bonds δ] fun z : Vec3 => w ‖z‖ * ‖z‖^2 := by
    filter_upwards [h.nonneg] with x hx
    exact mul_nonneg hx (sq_nonneg _)
  rw [mass, integral_pos_iff_support_of_nonneg_ae hn h.finite]
  refine lt_of_lt_of_le h.active (measure_mono_ae ?_)
  have hnz : ∀ᵐ z ∂bonds δ, z ≠ (0 : Vec3) := by
    exact ae_restrict_of_ae (by rw [ae_iff]; simp)
  filter_upwards [hnz] with z hz
  intro hp
  change 0 < w ‖z‖ at hp
  exact (mul_pos hp (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))).ne'

theorem Influence.radius (h : Influence δ w) : 0 < δ := by
  by_contra! hn
  have := h.active
  simp [bonds,Metric.ball_eq_empty.mpr hn] at this

/-- Exactly the two state-dependent integrability requirements in the
constitutive formula. -/
def Admissible (δ : ℝ) (w : ℝ → ℝ) (Y : Vec3 → Vec3) :=
  Integrable (contribution w Y) (bonds δ) ∧
  Integrable (fun x => w ‖x‖ * deviation δ w Y x ^ 2) (bonds δ)

theorem rotate_measure (δ : ℝ) (Q : Vec3 ≃ₗᵢ[ℝ] Vec3) :
    MeasurePreserving Q (bonds δ) (bonds δ) := by
  have h : Q ⁻¹' Metric.ball 0 δ = Metric.ball 0 δ := by ext; simp [Metric.mem_ball]
  have hm := Q.measurePreserving.restrict_preimage
    (show MeasurableSet (Metric.ball (0 : Vec3) δ) from measurableSet_ball)
  rwa [h] at hm

theorem composition (δ : ℝ) (w : ℝ → ℝ) (Y : Vec3 → Vec3)
    (Q : Vec3 ≃ₗᵢ[ℝ] Vec3) :
    Admissible δ w (Y ∘ Q) ↔ Admissible δ w Y := by
  have hd := (isotropy δ 0 0 w Y Q).1
  have ei (g : Vec3 → ℝ) : Integrable (g ∘ Q) (bonds δ) ↔ Integrable g (bonds δ) :=
    (rotate_measure δ Q).integrable_comp_emb Q.toHomeomorph.measurableEmbedding
  unfold Admissible
  rw [← ei (contribution w Y), ← ei (fun x => w ‖x‖ * deviation δ w Y x ^ 2)]
  simp only [Function.comp_def,contribution,deviation,Q.norm_map] at hd ⊢
  rw [hd]
  rfl

#print axioms Influence.pos
#print axioms composition

end NonLocalLib.Application.P2.Solid
