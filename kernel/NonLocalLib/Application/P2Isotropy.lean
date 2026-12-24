module

public import NonLocalLib.Application.P2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# P2 · Radial influence and state-based response (2007)

Work in the reference ball of radius δ in Euclidean three-space.
The radial function w gives the influence ω(ξ) = w(‖ξ‖).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P2Isotropy

open MeasureTheory NonLocalLib.Kernel.EdgeKernel

def bonds (δ : ℝ) := (volume : Measure Vec3).restrict (Metric.ball 0 δ)

def mass (δ : ℝ) (w : ℝ → ℝ) := ∫ x, w ‖x‖ * ‖x‖^2 ∂bonds δ

def contribution (w : ℝ → ℝ) (Y : Vec3 → Vec3) (x : Vec3) :=
  w ‖x‖ * ‖x‖ * (‖Y x‖ - ‖x‖)

def dilation (δ : ℝ) (w : ℝ → ℝ) (Y : Vec3 → Vec3) :=
  3 / mass δ w * ∫ x, contribution w Y x ∂bonds δ

def deviation (δ : ℝ) (w : ℝ → ℝ) (Y : Vec3 → Vec3) (x : Vec3) :=
  ‖Y x‖ - ‖x‖ - dilation δ w Y * ‖x‖ / 3

def energy (δ k α : ℝ) (w : ℝ → ℝ) (Y : Vec3 → Vec3) :=
  k * dilation δ w Y ^ 2 / 2 +
  α / 2 * ∫ x, w ‖x‖ * deviation δ w Y x ^ 2 ∂bonds δ

def intensity (δ k α : ℝ) (w : ℝ → ℝ) (Y : Vec3 → Vec3) (x : Vec3) :=
  3 * k / mass δ w * dilation δ w Y * (w ‖x‖ * ‖x‖) +
  α * w ‖x‖ * deviation δ w Y x

def force (δ k α : ℝ) (w : ℝ → ℝ) (Y : Vec3 → Vec3) (x : Vec3) :=
  intensity δ k α w Y x • (‖Y x‖⁻¹ • Y x)

theorem changeVariables (δ : ℝ) (Q : Vec3 ≃ₗᵢ[ℝ] Vec3) (g : Vec3 → ℝ) :
    (∫ x, g (Q x) ∂bonds δ) = ∫ x, g x ∂bonds δ := by
  have h : Q ⁻¹' Metric.ball 0 δ = Metric.ball 0 δ := by
    ext x
    simp [Metric.mem_ball]
  have hm := Q.measurePreserving.restrict_preimage
    (show MeasurableSet (Metric.ball (0 : Vec3) δ) from measurableSet_ball)
  rw [h] at hm
  exact hm.integral_comp (Q.toHomeomorph.measurableEmbedding) g

-- claim: P2-result-6@1
/-- Proposition 15.1, equations (104)–(105). Under every linear isometry
of the reference ball, prove invariance of the dilation and energy
and equivariance of the ordinary force state. The force formula is
taken as given. The physical interpretation requires finite integrals,
positive weighted volume and noncollapsed bonds. -/
theorem isotropy (δ k α : ℝ) (w : ℝ → ℝ) (Y : Vec3 → Vec3) (Q : Vec3 ≃ₗᵢ[ℝ] Vec3) :
    dilation δ w (Y ∘ Q) = dilation δ w Y ∧
    energy δ k α w (Y ∘ Q) = energy δ k α w Y ∧
    force δ k α w (Y ∘ Q) = force δ k α w Y ∘ Q := by
  have hd : dilation δ w (Y ∘ Q) = dilation δ w Y := by
    unfold dilation
    rw [← changeVariables δ Q (contribution w Y)]
    simp only [contribution, Q.norm_map, Function.comp_apply]
  refine ⟨hd, ?_, ?_⟩
  · unfold energy
    rw [hd, ← changeVariables δ Q (fun x => w ‖x‖ * deviation δ w Y x ^ 2)]
    simp only [deviation, Q.norm_map, Function.comp_apply, hd]
  · funext x
    simp only [Function.comp_apply, force, intensity, deviation, Q.norm_map, hd]
#print axioms isotropy

-- claim: P2-result-1@1
/-- Collective response in the linear fluid (α=0), illustrating the
abstract using (83) and (103). Increasing the dilation integrand on a
set of positive volume without decreasing it elsewhere changes the
force intensity even at a bond whose deformation is unchanged.
This is one material example and does not treat shear-angle effects. -/
theorem collective {δ k : ℝ} {w : ℝ → ℝ} {Y Z : Vec3 → Vec3} {x : Vec3}
    (hk : 0 < k) (hm : 0 < mass δ w) (hx : 0 < w ‖x‖ * ‖x‖)
    (hx' : Y x = Z x)
    (hY : Integrable (contribution w Y) (bonds δ))
    (hZ : Integrable (contribution w Z) (bonds δ))
    (h : ∀ᵐ z ∂bonds δ, contribution w Y z ≤ contribution w Z z)
    (hpos : 0 < bonds δ (Function.support (contribution w Z - contribution w Y))) :
    Y x = Z x ∧ intensity δ k 0 w Y x < intensity δ k 0 w Z x := by
  have h₀ : 0 ≤ᵐ[bonds δ] contribution w Z - contribution w Y := by
    filter_upwards [h] with z hz
    exact sub_nonneg.mpr hz
  have hi := (integral_pos_iff_support_of_nonneg_ae h₀ (hZ.sub hY)).mpr hpos
  simp only [Pi.sub_apply, integral_sub hZ hY] at hi
  refine ⟨hx', ?_⟩
  simp only [intensity, zero_mul, add_zero, dilation]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left (sub_pos.mp hi) (by positivity)) (by positivity)) hx
#print axioms collective

end NonLocalLib.Application.P2Isotropy
