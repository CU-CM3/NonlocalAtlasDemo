module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10ClassicalBV
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional Metric
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

open scoped FourierTransform Real

namespace Inversion

variable {n : ℕ} {s t : ℝ}

def factor (n : ℕ) (s : ℝ) := normalization n s / ((n:ℝ)+s-1)

def riesz (s : ℝ) (z : Space n) := ‖z‖^(1-(n:ℝ)-s)

def heatMass (n : ℕ) (s t : ℝ) := mass n s t / (2*π*t)

theorem denomPos [NeZero n] (hs : 0 < s) : 0 < (n:ℝ)+s-1 := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
  linarith

theorem heatMassValue [NeZero n] (hs : 0 < s) {z : Space n} (hz : z ≠ 0) :
    (∫ t : ℝ in Ioi 0, heatMass n s t * heat t z) = factor n s * riesz s z := by
  let a := order n s - 1
  have ha : 0 < a := by unfold a order; linarith [denomPos (n:=n) hs]
  have he (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      heatMass n s t * heat t z =
      coeff s / (2*π) * (t^(a-1) * Real.exp (-(π*t)*‖z‖^2)) := by
    have hp : 0 < t := ht
    rw [heatMass,mass,heat,Real.rpow_sub_one hp.ne' a,show a = order n s - 1 from rfl]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul,
    laplaceValue _ ha (norm_pos_iff.mpr hz)]
  have h₀ : -2*a = 1-(n:ℝ)-s := by unfold a order; ring
  have h₁ : s + half s + -a - 1 = -(n:ℝ)/2 := by unfold half a order; ring
  have h₂ : Real.Gamma (order n s) = a * Real.Gamma a := by
    rw [← Real.Gamma_add_one ha.ne',show a + 1 = order n s by unfold a; ring]
  have h₃ : (n:ℝ)+s-1 = 2*a := by unfold a order; ring
  rw [h₀,coeff,Real.mul_rpow (by positivity) (by positivity)]
  calc
    _ = 2^s * (π^s * π^(half s) * π^(-a) / π) * Real.Gamma a /
        Real.Gamma (half s) / 2 * ‖z‖^(1-(n:ℝ)-s) := by ring
    _ = _ := by
      rw [← Real.rpow_add Real.pi_pos,← Real.rpow_add Real.pi_pos,
        ← Real.rpow_sub_one Real.pi_pos.ne',h₁,factor,h₃,riesz]
      change _ = 2^s * π^(-(n:ℝ)/2) * Real.Gamma (order n s) /
        Real.Gamma (half s) / (2*a) * ‖z‖^(1-(n:ℝ)-s)
      rw [h₂]
      field_simp

#print axioms heatMassValue

theorem rieszPos (s : ℝ) (z : Space n) : 0 ≤ riesz s z := by unfold riesz; positivity

def smallPart (s : ℝ) (n : ℕ) := (unitBall n).indicator (riesz s)

theorem smallInt [NeZero n] (hs' : s < 1) : Integrable (smallPart s n) := by
  have hn : 1 ≤ n := NeZero.one_le
  rw [smallPart,unitBall,integrable_indicator_iff measurableSet_ball]
  unfold riesz
  rw [integrableOn_fun_norm_addHaar volume (f:=fun r => r^(1-(n:ℝ)-s))]
  have ht : IntegrableOn (fun r : ℝ => r^(-s)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by linarith)
  apply ht.congr_fun _ measurableSet_Ioo
  intro r hr
  dsimp only
  rw [smul_eq_mul,← Real.rpow_natCast,← Real.rpow_add hr.1]
  congr 1
  simp [Space,Nat.cast_sub hn]
  ring

theorem smallBound [NeZero n] (hs : 0 < s) (z : Space n) :
    riesz s z ≤ smallPart s n z + 1 := by
  unfold smallPart
  by_cases hz : z ∈ unitBall n
  · rw [indicator_of_mem hz]
    exact le_add_of_nonneg_right zero_le_one
  rw [indicator_of_notMem hz,zero_add]
  have hp : 1 ≤ ‖z‖ := le_of_not_gt (fun h => hz (mem_ball_zero_iff.mpr h))
  exact Real.rpow_le_one_of_one_le_of_nonpos hp (by linarith [denomPos (n:=n) hs])

theorem exchangeScalar [NeZero n] {w : ℝ → ℝ} {H b : Space n → ℝ}
    (hw : Measurable w) (hp : ∀ t, 0 < t → 0 < w t)
    (hb : Measurable b) (hi : Integrable (fun z => H z * b z))
    (hh : ∀ z, z ≠ 0 → 0 < H z)
    (he : ∀ z, z ≠ 0 → (∫ t in Ioi (0:ℝ), w t * heat t z) = H z) :
    (∫ z, H z * b z) =
      ∫ t in Ioi (0:ℝ), w t * ∫ z, heat t z * b z := by
  have hmc : Measurable (toC b) := Complex.continuous_ofReal.measurable.comp hb
  have hic : Integrable (fun z => (H z:ℂ) * toC b z) := by
    apply (hi.ofReal (𝕜:=ℂ)).congr
    filter_upwards with x
    exact Complex.ofReal_mul _ _
  have h := exchange hw measurable_id hp hmc hic hh he
  apply Complex.ofReal_injective
  simp only [toC,id_eq] at h
  simp only [← integral_complex_ofReal,Complex.ofReal_mul]
  exact h

variable {ψ : Space n → ℝ}

theorem rieszSlice [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : Continuous ψ) (hc : HasCompactSupport ψ) (x : Space n) :
    Integrable (fun z => riesz s z * ψ (x+z)) := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hd
  have hi : Integrable ψ := hd.integrable_of_hasCompactSupport hc
  refine (((smallInt (n:=n) hs').mul_const B).add
    (hi.comp_add_left x).norm).mono' (by apply Measurable.aestronglyMeasurable; unfold riesz; fun_prop) ?_
  filter_upwards with z
  rw [norm_mul,Real.norm_of_nonneg (rieszPos _ _)]
  refine (mul_le_mul_of_nonneg_right (smallBound hs z) (norm_nonneg _)).trans ?_
  rw [add_mul,one_mul]
  have hp : 0 ≤ smallPart s n z := indicator_nonneg (fun _ _ => rieszPos _ _) _
  exact add_le_add (mul_le_mul_of_nonneg_left (hB _) hp) le_rfl

theorem heatSmooth (t : ℝ) : ContDiff ℝ ∞ (heat t (n:=n)) := by
  unfold heat
  have h : ContDiff ℝ ∞ (fun z : Space n => ‖z‖^2) :=
    contDiff_id.norm_sq ℝ
  exact (contDiff_const.mul h).exp

theorem heatOrdinary (t : ℝ) (z v : Space n) :
    ordinary (heat t) v z = -(2*π*t) * (heat t z * ⟪z,v⟫) := by
  have hd := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (-(π*t))).exp
  rw [ordinary,show heat t = (fun y : Space n => Real.exp (-(π*t)*‖y‖^2)) from rfl,
    hd.fderiv]
  simp [two_smul]
  ring

theorem gaussianParts [NeZero n] (ht : 0 < t)
    (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (v : Space n) :
    (∫ z, heat t z * (⟪z,v⟫ * (ψ z-ψ 0))) =
      (2*π*t)⁻¹ * ∫ z, heat t z * ordinary ψ v z := by
  let F := fun z => heat t z * ⟪z,v⟫
  have hi : Integrable F := by
    refine ((first (n:=n) ht).const_mul ‖v‖).mono' (by unfold F heat; fun_prop) ?_
    filter_upwards with z
    rw [show F z = _ from rfl,norm_mul,Gnorm,Real.norm_of_nonneg (by unfold heat; positivity)]
    exact (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _)
      (show 0 ≤ heat t z by unfold heat; positivity)).trans_eq (by ring)
  have hz : (∫ z, F z) = 0 := by
    have h : (∫ z, F (-z)) = -(∫ z, F z) := by
      simp [F,heat,inner_neg_left,integral_neg]
    rw [integral_neg_eq_self] at h
    linarith
  have hi' : Integrable (fun z => F z * ψ z) := by
    have hF : Continuous F := (heatSmooth t).continuous.mul (continuous_id.inner continuous_const)
    exact (hF.mul hd.continuous).integrable_of_hasCompactSupport hc.mul_left
  obtain ⟨hd',hc'⟩ := ordinarySmooth hd hc v
  have hg : Integrable (fun z => heat t z * ordinary ψ v z) :=
    ((heatSmooth t).continuous.mul hd'.continuous).integrable_of_hasCompactSupport hc'.mul_left
  have h := ordinaryZero ((heatSmooth t).mul hd) hc.mul_left v
  have he (z) : ordinary (heat t * ψ) v z = -(2*π*t) * (F z * ψ z) +
      heat t z * ordinary ψ v z := by
    have h₁ := ((heatSmooth t).differentiable (by simp) z).hasFDerivAt
    have h₂ := (hd.differentiable (by simp) z).hasFDerivAt
    rw [show -(2*π*t) * (F z * ψ z) = ordinary (heat t) v z * ψ z by
      rw [heatOrdinary]; unfold F; ring]
    unfold ordinary
    rw [(h₁.mul h₂).fderiv]
    simp
    ring
  change (∫ z, ordinary (heat t * ψ) v z) = 0 at h
  simp only [he] at h
  rw [integral_add (hi'.const_mul _) hg,integral_const_mul] at h
  have he' (z) : heat t z * (⟪z,v⟫ * (ψ z-ψ 0)) = F z * ψ z - F z * ψ 0 := by
    unfold F
    ring
  simp only [he']
  rw [integral_sub hi' (hi.mul_const _),integral_mul_const,hz,zero_mul,sub_zero]
  have he'' : (∫ z, heat t z * ordinary ψ v z) = (2*π*t) * ∫ z, F z * ψ z := by linarith
  rw [he'',inv_mul_cancel_left₀ (by positivity)]

#print axioms gaussianParts

/-- The directionwise Riesz potential identity for scalar tests.
The singular first moment is integrated by parts only after resolving
the kernel into Gaussians, where the ordinary product has compact support. -/
theorem potentialSmooth [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (v x : Space n) :
    ⟪v,grad s ψ x⟫ = factor n s * ∫ z, riesz s z * ordinary ψ v (x+z) := by
  let b := fun z => ⟪z,v⟫ * (ψ (x+z)-ψ x)
  let c := fun z => ordinary ψ v (x+z)
  have hr := (smoothGradient hs hs' hd hc).2.1 x
  have he (z) : ⟪v,increment s ψ x z⟫ = direct n s ‖z‖ * b z := by
    simp only [increment,NonLocalLib.Kernel.Translation.slope,kernelDirect,real_inner_smul_right,
      real_inner_comm v,b]
    ring
  have hb : Measurable b := by have := hd.continuous; unfold b; fun_prop
  have hi : Integrable (fun z => direct n s ‖z‖ * b z) :=
    (hr.const_inner (𝕜:=ℝ) v).congr (ae_of_all _ he)
  obtain ⟨hd',hc'⟩ := ordinarySmooth hd hc v
  have hi' : Integrable (fun z => factor n s * riesz s z * c z) := by
    simp only [mul_assoc]
    exact (rieszSlice hs hs' hd'.continuous hc' x).const_mul _
  change ⟪v, ∫ z, increment s ψ x z⟫ = _
  rw [← integral_inner hr]
  simp only [he]
  rw [exchangeScalar (w:=mass n s) (by unfold mass; fun_prop)
    (fun t => massPos n hs') hb hi
    (fun z hz => mul_pos (normalization_pos n hs hs') (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _))
    (fun _ => directValue (by linarith))]
  have h₁ := exchangeScalar (w:=heatMass n s) (by unfold heatMass mass; fun_prop)
    (fun t ht => div_pos (massPos n hs' ht) (by positivity))
    (show Measurable c from (hd'.continuous.comp (continuous_const.add continuous_id)).measurable)
    hi' (fun z hz => mul_pos (div_pos (normalization_pos n hs hs') (denomPos hs))
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _)) (fun _ => heatMassValue hs)
  rw [← integral_const_mul]
  simp_rw [← mul_assoc (factor n s)]
  rw [h₁]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hdx : ContDiff ℝ ∞ (fun z => ψ (z+x)) := hd.comp (contDiff_id.add contDiff_const)
  have hcx : HasCompactSupport (fun z => ψ (z+x)) := hc.comp_homeomorph (Homeomorph.addRight x)
  have hp : (∫ z, heat t z * b z) = (2*π*t)⁻¹ * ∫ z, heat t z * c z := by
    have hz := gaussianParts ht hdx hcx v
    simp only [ordinaryShift hd,zero_add] at hz
    simpa only [b,c,add_comm _ x] using hz
  dsimp only
  simp only [hp,heatMass,div_eq_mul_inv,mul_assoc]

#print axioms potentialSmooth

end Inversion

end NonLocalLib.Application.C10
