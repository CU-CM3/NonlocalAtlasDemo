module

public import NonLocalLib.Application.H7ContinueMeshJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The local interpolation residual in L²
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {κ h C t r : ℝ}

variable {B : Set (Plane d)} {v x : Plane d}

theorem radial_integral (hd : d ≤ 3) (hc : IsCompact B)
    (hb : Convex ℝ B) (hv : v ∈ B) {f : Plane d → ℝ}
    (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) :
    (∫ x in B, ∫ t in Icc (0:ℝ) 1, t^6 * f (radialPoint v x t)) ≤
      ∫ x in B, f x := by
  let g := fun x t => t^6 * f (radialPoint v x t)
  have hg : Continuous (Function.uncurry g) := by
    unfold g Function.uncurry radialPoint
    fun_prop
  have hi : Integrable (Function.uncurry g)
      ((volume.restrict B).prod (volume.restrict (Icc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hg.continuousOn.integrableOn_compact (hc.prod isCompact_Icc)
  rw [integral_integral_swap (f := g) hi,integral_Icc_eq_integral_Ioc]
  have hj : IntegrableOn (fun t => ∫ x in B, g x t) (Ioc (0:ℝ) 1) :=
    IntegrableOn.mono_set hi.integral_prod_right Ioc_subset_Icc_self
  refine le_trans (integral_mono_ae hj
    (integrableOn_const (C := ∫ x in B, f x) (by finiteness)) ?_) ?_
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact cell_integral hd hc hb hv hf hp ht
  · rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left zero_le_one,one_smul]

theorem Jet.residual_cont (f : Jet d) (v : Plane d) : Continuous (f.residual v) :=
  (continuous_const.sub f.value_cont).sub (f.grad_cont.inner (continuous_const.sub continuous_id))

theorem Jet.pointwise (f : Jet d) (hv : ‖x-v‖ ≤ h) :
    (f.residual v x)^2 ≤ (4 * h^4) *
      ∫ t in Icc (0:ℝ) 1, t^6 * hsSquare (f.second (radialPoint v x t)) := by
  let g := fun t : ℝ => 2*t^3 * quad (f.second (radialPoint v x t)) (x-v)
  have hc : Continuous (radialPoint v x) := by unfold radialPoint; fun_prop
  have hg : Continuous g := (show Continuous (fun t : ℝ => 2*t^3) by fun_prop).mul
    ((f.quad_cont _).comp hc)
  have hq := f.hs_cont.comp hc
  rw [f.taylor,← integral_const_mul]
  refine (unit_sq_integral hg).trans (integral_mono (hg.pow 2).continuousOn.integrableOn_Icc
    ((((continuous_id.pow 6).mul hq).const_mul _).continuousOn.integrableOn_Icc) ?_)
  intro t
  have hh : (‖x-v‖^2)^2 ≤ h^4 := by
    rw [← pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hv 4
  have he := (quad_bound (f.second (radialPoint v x t)) (x-v)).trans
    (mul_le_mul_of_nonneg_left hh (hsSquare_nonneg _))
  refine (le_of_eq (by unfold g; ring : g t ^ 2 = 4*t^6 * (quad (f.second (radialPoint v x t)) (x-v))^2)).trans ?_
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

theorem Jet.residual_sq (f : Jet d) (hd : d ≤ 3) (hc : IsCompact B)
    (hb : Convex ℝ B) (hv : v ∈ B) (hs : ∀ x ∈ B, ‖x-v‖ ≤ h) :
    (∫ x in B, (f.residual v x)^2) ≤ (4 * h^4) * ∫ x in B, hsSquare (f.second x) := by
  let g := fun x t => t^6 * hsSquare (f.second (radialPoint v x t))
  have hg : Continuous (Function.uncurry g) := by
    exact ((continuous_snd.pow 6).mul (f.hs_cont.comp
      (by dsimp only [radialPoint]; fun_prop)))
  have hi : Integrable (Function.uncurry g)
      ((volume.restrict B).prod (volume.restrict (Icc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hg.continuousOn.integrableOn_compact (hc.prod isCompact_Icc)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (radial_integral hd hc hb hv
    f.hs_cont (fun _ => hsSquare_nonneg _)) (by positivity))
  rw [← integral_const_mul]
  apply integral_mono_ae (((f.residual_cont v).pow 2).continuousOn.integrableOn_compact hc)
    (hi.integral_prod_left.const_mul _)
  filter_upwards [ae_restrict_mem (μ := volume) hc.measurableSet] with x hx
  exact f.pointwise (hs x hx)

#print axioms Jet.residual_sq

end NonLocalLib.Application.H7Continue
