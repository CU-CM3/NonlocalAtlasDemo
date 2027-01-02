module

public import NonLocalLib.Application.A7BallGap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Projection of the continuous quadratic datum
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

open ProfileFlow RayleighFlow

variable {a c : ℝ} {J : Space → ℝ}

def datum : State := (local_mem q_cont).toLp _

theorem datum_ae : ⇑datum =ᵐ[μ] q := (local_mem q_cont).coeFn_toLp

theorem datum_bound : ∀ᵐ x ∂μ, |(datum - center datum : State) x| ≤ 1 := by
  have he : (∫ x, datum x ∂μ) = 5*V/7 := (integral_congr_ae datum_ae).trans int_q
  have hv : (∫ x, datum x ∂μ) / μ.real univ = 5/7 := by
    change _ / V = _
    have := vol_pos
    rw [he]
    field_simp
  filter_upwards [regular,Lp.coeFn_sub datum (center datum),datum_ae,center_ae datum]
    with x hx hy hz hh
  rw [hy,Pi.sub_apply,hz,hh,hv,abs_le]
  constructor <;> linarith [hx.1,hx.2]

theorem Tuned.pairing (ha : Tuned a) : ⟪datum-center datum,singular ha⟫ = 5*V/14 := by
  let m := (∫ x, datum x ∂μ) / μ.real univ
  have he : ⟪datum-center datum,singular ha⟫ =
      ∫ x, q x*ψ a x - m*ψ a x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub datum (center datum),datum_ae,center_ae datum,ha.vector.coeFn_toLp]
      with x hx hy hz ht
    unfold singular
    rw [Real.inner_apply,hx,Pi.sub_apply,hy,hz,ht,sub_mul]
  rw [he,integral_sub (weight_int (mem_one ha.vector) q_cont) ((mem_one ha.vector).const_mul _),
    ha.coefficient,integral_const_mul,ha.mean,mul_zero,sub_zero]

def amplitude (ha : Tuned a) := (5*V/14)/‖singular ha‖^2

theorem Tuned.amplitude_pos (ha : Tuned a) : 0 < amplitude ha := by
  have := vol_pos
  have := ha.singular_ne
  unfold amplitude
  positivity

theorem Realizes.projection (hJ : Realizes a c J) {u : State}
    (hp : Projection J Ω (excess J Ω) (datum-center datum) u) :
    u = amplitude hJ.tuned • singular hJ.tuned := by
  have hu := hJ.simple u hp.1
  have he := hp.2 _ hJ.singular_mode
  rw [hu] at he
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hJ.tuned.pairing] at he
  have hb : component (⇑u) = amplitude hJ.tuned := by
    have hz := hJ.tuned.singular_ne
    exact (eq_div_iff (by positivity : ‖singular hJ.tuned‖^2 ≠ 0)).mpr he
  rw [hb] at hu
  exact hu

end NonLocalLib.Application.A7.Threshold
