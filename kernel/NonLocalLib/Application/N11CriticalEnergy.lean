module

public import NonLocalLib.Application.N11CriticalBall
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 · Dimension-dependent critical estimate for finite energy fields

The constant is independent of the mesh. Critical power integrability is
assumed here, as holds for a finite linear combination of bounded nodal
functions supported in a bounded set. No boundary trace estimate is used.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical

open MeasureTheory Real Metric Filter
variable {d : ℕ} {t p R : ℝ} {u : Space d → ℝ}

def ratio (d : ℕ) (p : ℝ) := 2 * (2:ℝ)^p / ballSize d

def cost (d : ℕ) (t p : ℝ) := 8 / ballSize d * ratio d p ^ (t/d)

theorem ratio_pos (d : ℕ) (p : ℝ) : 0 < ratio d p :=
  div_pos (by positivity) (ball_pos _)

theorem cost_pos (d : ℕ) (t p : ℝ) : 0 < cost d t p :=
  mul_pos (div_pos (by norm_num) (ball_pos _)) (rpow_pos_of_pos (ratio_pos ..) _)

theorem row_pos (t : ℝ) (u : Space d → ℝ) (x : Space d) : 0 ≤ row t u x :=
  integral_nonneg (fun _ => loss_pos ..)

theorem moment_pos (p : ℝ) (u : Space d → ℝ) : 0 ≤ moment p u :=
  integral_nonneg fun _ => by positivity

theorem row_bound (ht : 0 < t) (hsub : t < d) (hp : 0 < p)
    (hscale : p*(t/d)+2=p) (hm : 0 < moment p u)
    (hi : Integrable (fun y => |u y|^p) volume)
    (x : Space d) (hj : Integrable (fun y => loss t u (x,y)) volume) :
    |u x|^p ≤ cost d t p * moment p u ^ (t/d) * row t u x := by
  have hd := ht.trans hsub
  rcases eq_or_lt_of_le (abs_nonneg (u x)) with hx|hx
  · rw [← hx,zero_rpow hp.ne']
    exact mul_nonneg (mul_nonneg (cost_pos ..).le (by positivity)) (row_pos ..)
  let L := ratio d p
  let M := moment p u
  let U := |u x|^p
  let R := (L*M/U)^((d:ℝ)⁻¹)
  have hl : 0 < L := ratio_pos ..
  have hm' : 0 < M := hm
  have hu : 0 < U := by unfold U; positivity
  have hr : 0 < R := by unfold R; positivity
  have he : R^(d:ℝ)*U = L*M := by
    unfold R
    rw [rpow_inv_rpow (by positivity) hd.ne',div_mul_cancel₀ _ hu.ne']
  have hs : R^(d:ℝ)*ballSize d*U = 2*((2:ℝ)^p*M) := by
    rw [mul_right_comm,he]
    unfold L ratio
    have hn := ball_pos d
    field_simp
  have hv : U^(t/d)*R^((d:ℝ)+t) =
      R^(d:ℝ)*(L^(t/d)*M^(t/d)) := by
    rw [← mul_rpow hl.le hm'.le,← he,mul_rpow (by positivity) hu.le,
      ← rpow_mul hr.le,show (d:ℝ)*(t/d)=t by field_simp,rpow_add hr]
    ring
  have hb := ball_bound ht hp hscale hr x hx hi hj
  change R^(d:ℝ)*ballSize d*U ≤ (2:ℝ)^p * M +
      4*U^(t/d)*R^((d:ℝ)+t)*row t u x at hb
  rw [mul_assoc 4,hv] at hb
  apply (mul_le_mul_iff_right₀ (mul_pos (rpow_pos_of_pos hr (d:ℝ)) (ball_pos d))).mp
  change R^(d:ℝ)*ballSize d*U ≤ R^(d:ℝ)*ballSize d*
    (8/ballSize d * L^(t/d)* M^(t/d) * row t u x)
  rw [show R^(d:ℝ)*ballSize d*(8/ballSize d * L^(t/d)* M^(t/d) * row t u x) =
    2*(4*(R^(d:ℝ)*(L^(t/d)*M^(t/d)))*row t u x) by
      have := ball_pos d
      field_simp
      ring]
  linarith only [hs,hb]

def energy (t : ℝ) (u : Space d → ℝ) :=
  ∫ z, loss t u z ∂(volume.prod volume)

theorem energy_pos (t : ℝ) (u : Space d → ℝ) : 0 ≤ energy t u :=
  integral_nonneg fun _ => loss_pos ..

theorem power_info (ht : 0 < t) (hsub : t < d) :
    0 < 1-t/d ∧ 0 < power d t ∧ power d t * (t/d)+2=power d t := by
  have h : 0 < 1-t/d := sub_pos.mpr ((div_lt_one (ht.trans hsub)).mpr hsub)
  unfold power
  exact ⟨h,div_pos (by norm_num) h,by field_simp; ring⟩

-- claim: N11-t5@1
/-- With t=2s and p=2d/(d-2s), the squared critical norm is bounded
by a constant times the whole-space energy. This supplies the Sobolev
step of the lower spectral bound for zero-extended nodal fields. -/
theorem critical_norm (ht : 0 < t) (hsub : t < d)
    (hi : Integrable (fun x => |u x|^(power d t)) volume)
    (hj : Integrable (loss t u) (volume.prod volume)) :
    moment (power d t) u ^ (1-t/d) ≤ cost d t (power d t) * energy t u := by
  obtain ⟨ha,hp,hs⟩ := power_info ht hsub
  rcases eq_or_lt_of_le (moment_pos (power d t) u) with hm|hm
  · rw [← hm,zero_rpow ha.ne']
    exact mul_nonneg (cost_pos ..).le (energy_pos ..)
  let M := moment (power d t) u
  let B := cost d t (power d t)
  have he : ∫ x, row t u x = energy t u := (integral_prod _ hj).symm
  have hrow : Integrable (row t u) volume := hj.integral_prod_left
  have hv : M ≤ ∫ x, (B * M^(t/d)) * row t u x :=
    integral_mono_ae hi (hrow.const_mul _)
      (hj.prod_right_ae.mono fun x hx => row_bound ht hsub hp hs hm hi x hx)
  rw [integral_const_mul,he,mul_right_comm] at hv
  rw [rpow_sub hm,rpow_one,div_le_iff₀ (rpow_pos_of_pos hm _)]
  exact hv

#print axioms row_bound
#print axioms critical_norm

end NonLocalLib.Application.N11.Critical
