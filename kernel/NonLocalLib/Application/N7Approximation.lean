module

public import NonLocalLib.Application.N7Oscillation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# N7 · Interpolation and inverse estimates with constants

The derivative error can be controlled by the squared L² error
and the cell integral of the squared weak second derivative.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N7.Aligned
open Set MeasureTheory

variable {b h R : ℝ} {f d w : ℝ → ℝ}

def distSq (f g : ℝ → ℝ) (b : ℝ) := size (fun x => f x-g x) b

lemma bound (g : ℝ → ℝ) {M : ℝ} (hb : 0 < b) (hc : ContinuousOn g (Icc 0 b))
    (hp : ∀ t ∈ Icc 0 b, g t ^ 2 ≤ M) : size g b ≤ b*M := by
  have v := intervalIntegral.integral_mono_on hb.le
    ((hc.pow 2).intervalIntegrable_of_Icc (μ := volume) hb.le) intervalIntegrable_const hp
  rwa [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at v

lemma comparison (g k : ℝ → ℝ) (hb : 0 < b) (hf : ContinuousOn f (Icc 0 b))
    (hg : ContinuousOn g (Icc 0 b)) (hk : ContinuousOn k (Icc 0 b)) :
    distSq g k b ≤ 2*distSq f g b + 2*distSq f k b := by
  have hi := ((hf.sub hg).pow 2).intervalIntegrable_of_Icc (μ := volume) hb.le
  have hj := ((hf.sub hk).pow 2).intervalIntegrable_of_Icc (μ := volume) hb.le
  have ij := ((hg.sub hk).pow 2).intervalIntegrable_of_Icc (μ := volume) hb.le
  have z (t : ℝ) (_ : t ∈ Icc 0 b) :
      (g t-k t)^2 ≤ 2*(f t - g t)^2 + 2*(f t-k t)^2 := by
    linarith only [sq_nonneg (2*f t-g t-k t)]
  have u := intervalIntegral.integral_mono_on hb.le ij ((hi.const_mul 2).add (hj.const_mul 2)) z
  rw [intervalIntegral.integral_add (hi.const_mul 2) (hj.const_mul 2),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at u
  exact u

lemma affine_inverse (hb : 0 < b) (a m : ℝ) :
    b^3 * a^2 ≤ 12 * size (fun t => a*t+m) b := by
  have z := N7Cells.quadratic 0 a m b
  simp only [zero_mul,zero_add] at z
  unfold size
  rw [z]
  linarith only [mul_nonneg hb.le (sq_nonneg (a*b+2*m))]

lemma interpolated (a : Regular b f d w) :
    distSq f (segment f b) b ≤ b^4 * size w b := by
  have c : Continuous (segment f b) := by unfold segment; fun_prop
  apply (bound _ a.pos (a.cont.sub c.continuousOn) (fun _ x => value_error a x)).trans
  exact le_of_eq (by ring)

lemma derivative_error (a : Regular b f d w) (A B : ℝ) :
    b^2 * distSq d (fun _ => A) b ≤
      50*b^4*size w b + 48*distSq f (fun t => A*t+B) b := by
  let p := segment f b
  let g := fun t : ℝ => A*t+B
  have ci : Continuous p := by unfold p segment; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have cmp := comparison p g a.pos a.cont ci.continuousOn cg.continuousOn
  have h := affine_inverse a.pos (angle f b - A) (f 0-B)
  rw [show (fun t => (angle f b - A)*t+(f 0-B)) = (fun t => p t - g t) from by
    funext t; unfold p g segment; ring] at h
  change b^3 * (angle f b - A)^2 ≤ 12*distSq p g b at h
  have v (t : ℝ) (ht : t ∈ Icc 0 b) :
      (d t - A)^2 ≤ 2*b*size w b + 2*(angle f b - A)^2 := by
    linarith only [angle_error a ht,sq_nonneg (d t-2*angle f b+A)]
  have es : distSq d (fun _ => A) b ≤ b*(2*b*size w b + 2*(angle f b-A)^2) :=
    bound _ a.pos (a.dc.sub continuousOn_const) v
  have q := interpolated a
  change distSq f p b ≤ _ at q
  change _ ≤ 50*b^4*size w b + 48*distSq f g b
  linarith only [mul_le_mul_of_nonneg_left es (sq_nonneg b),h,cmp,q]

lemma cell (a : Regular b f d w) (A B : ℝ) (small : b ≤ h) (shape : h ≤ R*b) :
    distSq f (segment f b) b ≤ h^4*size w b ∧
    h^2 * distSq d (fun _ => A) b ≤
      R^2 * (50*h^4*size w b + 48*distSq f (fun t => A*t+B) b) := by
  have p := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.pos.le small 4)
    (size_pos w a.pos.le)
  refine ⟨(interpolated a).trans p,?_⟩
  have z := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (a.pos.le.trans small) shape 2)
    (show 0 ≤ distSq d (fun _ => A) b from size_pos _ a.pos.le)
  rw [mul_pow,mul_assoc] at z
  exact z.trans (mul_le_mul_of_nonneg_left
    (by linarith only [derivative_error a A B,p]) (sq_nonneg R))

end NonLocalLib.Application.N7.Aligned
