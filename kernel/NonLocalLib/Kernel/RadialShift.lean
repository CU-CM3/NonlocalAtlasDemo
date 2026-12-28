module

public import NonLocalLib.Kernel.RadialMoment
public import NonLocalLib.Kernel.SupportedShift
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# Integrating scalar projections against a radial moment

The displacement may depend on space. Tonelli domination needs only the
second moment of the profile, even if the unweighted profile has infinite mass.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RadialMoment

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel.BondHistory
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {w : E → ℝ} {v u : E} {d : ℕ}

open SupportedShift

variable {k : E → ℝ} {f : E → E} {R D : ℝ}

def moment (k : E → ℝ) (z : E) := ‖z‖ ^ 2 * k z

def endpoint (w : E → ℝ) (f : E → E) (p : E × E) : ℝ :=
  w p.1 * ⟪f p.2,axis p.1⟫ ^ 2

def shifted (k : E → ℝ) (f : E → E) (p : E × E) : ℝ :=
  k p.1 * ⟪f (p.2+p.1) - f p.2,axis p.1⟫ ^ 2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Radial.moment_radial (hk : Radial k) : Radial (moment k) := by
  intro x y he
  rw [moment,moment,he,hk x y he]

theorem end_integrable (hi : Integrable w volume) (hf : MemLp f 2 volume) :
    Integrable (endpoint w f) (volume.prod volume) := by
  have hf' : Integrable (fun x => ‖f x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  apply (hi.norm.mul_prod hf').mono'
  · exact hi.1.comp_fst.mul
      ((hf.aestronglyMeasurable.comp_snd.inner (axis_meas.comp measurable_fst).aestronglyMeasurable).pow 2)
  filter_upwards with p
  rw [endpoint,norm_mul,Real.norm_eq_abs (⟪f p.2,axis p.1⟫ ^ 2),abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (axis_bound (f p.2) p.1) 2

theorem end_mass (b : OrthonormalBasis (Fin d) ℝ E)
    (hw : Radial w) (hi : Integrable w volume) (h₀ : w 0 = 0)
    (hf : MemLp f 2 volume) :
    (d:ℝ) * (∫ p, endpoint w f p ∂volume.prod volume) =
      (∫ z, w z) * (∫ x, ‖f x‖ ^ 2) := by
  rw [integral_prod_symm _ (end_integrable hi hf),← integral_const_mul,← integral_const_mul]
  exact integral_congr_ae <| ae_of_all _ fun x => isotropic b hw hi h₀ (f x)

theorem shift_slice (hR : 0 ≤ R) (hf : MemLp f 2 volume)
    (hn : ∀ x y, f x ≠ 0 → f y ≠ 0 → ‖y-x‖ < R)
    (hk : ∀ z, 0 ≤ k z) (hd : ∀ z, k z ≠ 0 → ‖z‖ ≤ D) (z : E) :
    (∫ x, endpoint (moment k) f (z,x)) ≤
      (R+D)^2 * (∫ x, shifted k f (z,x)) := by
  by_cases hz : k z = 0
  · simp [endpoint,moment,shifted,hz]
  let g : E → ℝ := fun x => ⟪f x,axis z⟫
  have h0 : MemLp g 2 volume := hf.inner_const (axis z)
  have hs : MemLp (fun x => g (x+z)) 2 volume :=
    h0.comp_measurePreserving (measurePreserving_add_right volume z)
  have h1 : Narrow g R := by
    intro x y hx hy
    exact hn x y (fun h => hx (by simp [g,h])) (fun h => hy (by simp [g,h]))
  have h2 : Integrable (edge g z) volume := (hs.sub h0).integrable_sq
  have h3 := jump_control volume hR h1 h0.integrable_sq h2 (hd z hz)
  have h4 := mul_le_mul_of_nonneg_left h3 (hk z)
  simp only [massSq,jumps,edge,g] at h4
  simp only [endpoint,moment,shifted,inner_sub_left,integral_const_mul]
  exact (by simpa only [mul_assoc,mul_comm,mul_left_comm] using h4)

theorem shift_bound (b : OrthonormalBasis (Fin d) ℝ E)
    (hR : 0 ≤ R) (hf : MemLp f 2 volume)
    (hn : ∀ x y, f x ≠ 0 → f y ≠ 0 → ‖y-x‖ < R)
    (hw : Radial k) (hk : ∀ z, 0 ≤ k z) (hd : ∀ z, k z ≠ 0 → ‖z‖ ≤ D)
    (hi : Integrable (moment k) volume)
    (he : Integrable (shifted k f) (volume.prod volume)) :
    (∫ z, moment k z) * (∫ x, ‖f x‖ ^ 2) ≤
      (d:ℝ) * ((R+D)^2 * ∫ p, shifted k f p ∂volume.prod volume) := by
  have hi' := end_integrable hi hf
  rw [← end_mass b hw.moment_radial hi (by simp [moment]) hf,
    integral_prod _ hi',integral_prod _ he,← integral_const_mul ((R+D)^2)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact integral_mono hi'.integral_prod_left (he.integral_prod_left.const_mul _)
    (shift_slice hR hf hn hk hd)

#print axioms shift_bound

end NonLocalLib.Kernel.RadialMoment
