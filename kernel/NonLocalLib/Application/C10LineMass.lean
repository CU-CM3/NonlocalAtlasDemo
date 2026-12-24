module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10Primitive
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

open Derivative NonLocalLib.Kernel.Increment

variable {f u : Space n → ℝ}

def mesh (k : ℕ) := 1 / ((k:ℝ)+1)

def massAt (u : Space n → ℝ) (z : Space n) : ENNReal :=
  ∫⁻ x, ‖diff u z x‖ₑ

theorem costE {z : Space n} (h : Integrable (diff u z)) :
    ENNReal.ofReal (cost u z) = massAt u z := by
  rw [cost,integral_norm_eq_lintegral_eNorm h.1,ENNReal.ofReal_toReal h.2.ne]
  rfl

def lineMass (f : Space n → ℝ) (v : Space n) :=
  liminf (fun k => ENNReal.ofReal (mesh k)⁻¹ * massAt f (-(mesh k • v))) atTop

theorem lineDerivative (hf : Integrable f) (v : Space n) {ψ : Space n → ℝ}
    (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hb : ∀ x, ‖ψ x‖ ≤ 1) :
    ENNReal.ofReal ‖∫ x, f x * ordinary ψ v x‖ ≤ lineMass f v := by
  let F := fun r : ℝ => ∫ x, f x * ψ (x+r • v)
  let A := fun k => (mesh k)⁻¹ * (F (mesh k) - F 0)
  have hp (k) : 0 < mesh k := by unfold mesh; positivity
  have ht : Tendsto mesh atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => (hp k).ne'⟩
  have h₁ : Tendsto A atTop (𝓝 (∫ x, f x * ordinary ψ v x)) := by
    have hh : HasDerivAt F (∫ x, f x * ordinary ψ v x) 0 := by
      simpa only [F,zero_smul,add_zero] using testDerivative hf hd hc v 0
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hh).comp ht
    simpa only [A,zero_add,smul_eq_mul,Function.comp_def] using h
  rw [← (ENNReal.tendsto_ofReal h₁.norm).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards with k
  let w := -(mesh k • v)
  have hi (g : Space n → ℝ) (hg : Integrable g) : Integrable (fun x => g x * ψ x) := by
    refine hg.mono (hg.1.mul hd.continuous.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb x)
  have he : (∫ x, f (x+w) * ψ x) = F (mesh k) := by
    rw [← integral_sub_right_eq_self (fun x => f (x+w) * ψ x) w]
    simp [F,w,sub_eq_add_neg]
  have he' : F (mesh k) - F 0 = ∫ x, diff f w x * ψ x := by
    simp only [diff,sub_mul]
    rw [integral_sub (hi _ (hf.comp_add_right w)) (hi _ hf),he]
    simp [F]
  have h' : ‖F (mesh k) - F 0‖ ≤ cost f w := by
    rw [he']
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      (hi _ (integrable_diff hf w)).norm (integrable_diff hf w).norm ?_)
    intro x
    dsimp only
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb x)
  simp only [A,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr (hp k).le)]
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (hp k).le),← costE (integrable_diff hf _)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal h') _

#print axioms lineDerivative

theorem lineCost (hf : Integrable f) (e : Space n) (he : lineMass f e ≠ ⊤)
    (a : ℝ) : cost f (a • e) ≤ ‖a‖ * (lineMass f e).toReal := by
  let v := a • e
  change (∫ x, ‖diff f v x‖) ≤ _
  apply scalarDual (integrable_diff hf v)
  intro ψ hd hc hb
  let F := fun r : ℝ => ∫ x, f x * ψ (x+r • v)
  have hd' (r) := testDerivative hf hd hc v r
  have hm : ∀ r ∈ univ, DifferentiableAt ℝ F r := fun r _ => (hd' r).differentiableAt
  have hb' : ∀ r ∈ univ, ‖deriv F r‖ ≤ ‖a‖ * (lineMass f e).toReal := by
    intro r _
    rw [show deriv F r = _ from (hd' r).deriv]
    let z := r • v
    have hm' := lineDerivative hf e (ψ:=fun x => ψ (x+z))
      (hd.comp (contDiff_id.add contDiff_const)) (hc.comp_homeomorph (Homeomorph.addRight z))
      (fun _ => hb _)
    simp only [ordinaryShift hd] at hm'
    have h₀ := ENNReal.toReal_mono he hm'
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at h₀
    have hh (x) : f x * ordinary ψ v (x+r • v) = a * (f x * ordinary ψ e (x+z)) := by
      unfold ordinary z
      rw [show v = a • e from rfl,map_smul,smul_eq_mul]
      ring
    simp only [hh,integral_const_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left h₀ (norm_nonneg _)
  have hh := (convex_univ (𝕜:=ℝ)).norm_image_sub_le_of_norm_deriv_le hm hb'
    (mem_univ 0) (mem_univ (-1))
  have hi (g : Space n → ℝ) (hg : Integrable g) : Integrable (fun x => g x * ψ x) := by
    refine hg.mono (hg.1.mul hd.continuous.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb x)
  have he : (∫ x, f (x+v) * ψ x) = F (-1) := by
    rw [← integral_sub_right_eq_self (fun x => f (x+v) * ψ x) v]
    simp [F,sub_eq_add_neg]
  simp only [diff,sub_mul]
  rw [integral_sub (hi _ (hf.comp_add_right v)) (hi _ hf),he,
    show (∫ x, f x * ψ x) = F 0 by simp [F]]
  refine (le_abs_self _).trans ?_
  simpa only [sub_zero,norm_neg,norm_one,mul_one,Real.norm_eq_abs] using hh


theorem costAdd (hf : Integrable f) (v w : Space n) :
    cost f (v+w) ≤ cost f v + cost f w := by
  have h₁ := (integrable_diff hf v).norm
  have h₂ := (integrable_diff hf w).norm.comp_add_right v
  unfold cost
  rw [← integral_add_right_eq_self (fun x => ‖diff f w x‖) v,← integral_add h₁ h₂]
  apply integral_mono (integrable_diff hf _).norm (h₁.add h₂)
  intro x
  have he : diff f (v+w) x = diff f v x + diff f w (x+v) := by
    simp only [diff,add_assoc]
    ring
  simp only [he]
  exact norm_add_le _ _

def sectionMass (f : Space n → ℝ) :=
  ∑ i, lineMass f (EuclideanSpace.basisFun (Fin n) ℝ i)

theorem fullCost (hf : Integrable f) (he : sectionMass f ≠ ⊤)
    (w : Space n) : cost f w ≤ ‖w‖ * (sectionMass f).toReal := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let q := fun i => ⟪b i,w⟫ • b i
  have h₁ (i) : lineMass f (b i) ≠ ⊤ := by
    apply ne_of_lt
    exact (Finset.single_le_sum (f:=fun i => lineMass f (b i))
      (fun _ _ => bot_le) (Finset.mem_univ i)).trans_lt he.lt_top
  have h₂ (J : Finset (Fin n)) : cost f (∑ i ∈ J, q i) ≤ ∑ i ∈ J, cost f (q i) := by
    induction J using Finset.induction_on with
    | empty => simp [cost,diff]
    | @insert i J hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact (costAdd hf _ _).trans (add_le_add le_rfl ih)
  have hh := h₂ Finset.univ
  rw [show ∑ i, q i = w from b.sum_repr' w] at hh
  refine hh.trans ?_
  rw [sectionMass,ENNReal.toReal_sum (fun i _ => h₁ i),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine (lineCost hf (b i) (h₁ i) _).trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
  exact (norm_inner_le_norm (𝕜:=ℝ) (b i) w).trans_eq (by rw [b.orthonormal.1 i,one_mul])

#print axioms fullCost

def level (u : Space n → ℝ) (r : ℝ) :=
  if r < 0 then {x | u x ≤ r} else {x | r < u x}

def tag (u : Space n → ℝ) (r : ℝ) := charField (level u r)

theorem levelMeas (hu : Measurable u) (r : ℝ) : MeasurableSet (level u r) := by
  unfold level
  split
  · exact measurableSet_le hu measurable_const
  exact measurableSet_lt measurable_const hu

theorem tagMeas {X : Type} [MeasurableSpace X] (hu : Measurable u)
    {r : X → ℝ} {y : X → Space n} (hr : Measurable r) (hy : Measurable y) :
    Measurable (fun x => tag u (r x) (y x)) := by
  have he (x : X) : tag u (r x) (y x) =
      if r x < 0 then (if u (y x) ≤ r x then 1 else 0)
        else (if r x < u (y x) then 1 else 0) := by
    by_cases h : r x < 0 <;> simp [tag,charField,level,h,Set.indicator]
  simp only [he]
  exact Measurable.ite (measurableSet_lt hr measurable_const)
    (Measurable.ite (measurableSet_le (hu.comp hy) hr) measurable_const measurable_const)
    (Measurable.ite (measurableSet_lt hr (hu.comp hy)) measurable_const measurable_const)

theorem tagDiff (u : Space n → ℝ) (x y : Space n) :
    (∫⁻ r, ‖tag u r y - tag u r x‖ₑ) = ‖u y - u x‖ₑ := by
  have h (a b : Space n) (h : u a ≤ u b) :
      (∫⁻ r, ‖tag u r b - tag u r a‖ₑ) = ‖u b - u a‖ₑ := by
    have he (r) : ‖tag u r b - tag u r a‖ₑ =
        (Ico (u a) (u b)).indicator (fun _ => (1:ENNReal)) r := by
      by_cases hr : r < 0 <;>
        simp only [tag,charField,level,hr,ite_true,ite_false,Set.indicator,mem_ofPred_eq,mem_Ico] <;>
        split_ifs <;> simp <;> grind
    simp only [he]
    rw [lintegral_indicator measurableSet_Ico,setLIntegral_one,Real.volume_Ico,
      Real.eNorm_eq_ofReal (sub_nonneg.mpr h)]
  rcases le_total (u x) (u y) with h₁|h₁
  · exact h _ _ h₁
  simp_rw [eNorm_sub_rev (tag u _ y) (tag u _ x),eNorm_sub_rev (u y) (u x)]
  exact h y x h₁

theorem tagMassMeas (hu : Measurable u) (z : Space n) :
    Measurable (fun r => massAt (tag u r) z) := by
  have h : Measurable (fun p : ℝ × Space n => ‖diff (tag u p.1) z p.2‖ₑ) :=
    ((tagMeas hu measurable_fst (measurable_snd.add measurable_const)).sub
      (tagMeas hu measurable_fst measurable_snd)).eNorm
  exact h.lintegral_prod_right'

theorem tagMassTotal (hu : Measurable u) (z : Space n) :
    (∫⁻ r, massAt (tag u r) z) = massAt u z := by
  have h : Measurable (Function.uncurry (fun (r : ℝ) (x : Space n) =>
      ‖diff (tag u r) z x‖ₑ)) :=
    ((tagMeas hu measurable_fst (measurable_snd.add measurable_const)).sub
      (tagMeas hu measurable_fst measurable_snd)).eNorm
  unfold massAt
  rw [lintegral_lintegral_swap h.aemeasurable]
  exact lintegral_congr fun x => tagDiff u x (x+z)

theorem tagLineMeas (hu : Measurable u) (v : Space n) :
    Measurable (fun r => lineMass (tag u r) v) := by
  exact Measurable.liminf (fun i => measurable_const.mul (tagMassMeas hu _))

theorem tagSectionsMeas (hu : Measurable u) :
    Measurable (fun r => sectionMass (tag u r)) := by
  exact Finset.measurable_sum _ (fun i _ => tagLineMeas hu _)

#print axioms tagDiff

/-- Slicing along the coordinate directions and summing the lower
limits controls the total translation cost of almost every level set. -/
theorem tagTotal [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫⁻ r, sectionMass (tag (primitive s f) r)) ≤
      (n:ENNReal) * ENNReal.ofReal (∫ x, ‖grad s f x‖) := by
  have hm := primitiveMeas s hd
  have hi (v : Space n) (hv : ‖v‖ = 1) :
      (∫⁻ r, lineMass (tag (primitive s f) r) v) ≤
      ENNReal.ofReal (∫ x, ‖grad s f x‖) := by
    let F := fun k r => ENNReal.ofReal (mesh k)⁻¹ * massAt
      (tag (primitive s f) r) (-(mesh k • v))
    refine (lintegral_liminf_le (f:=F) (fun k =>
      measurable_const.mul (tagMassMeas hm _))).trans ?_
    apply le_trans (b:=liminf (fun _ : ℕ => ENNReal.ofReal (∫ x, ‖grad s f x‖)) atTop)
    · refine liminf_le_liminf ?_
      filter_upwards with k
      have hp : 0 < mesh k := by unfold mesh; positivity
      obtain ⟨h₁,h₂⟩ := primitiveTranslation hs hs' hd hc (-(mesh k • v))
      unfold F
      rw [lintegral_const_mul _ (tagMassMeas hm _),tagMassTotal hm,← costE h₁,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
      apply ENNReal.ofReal_le_ofReal
      rw [inv_mul_le_iff₀ hp]
      simpa only [norm_neg,norm_smul,Real.norm_of_nonneg hp.le,hv,mul_one] using h₂
    exact tendsto_const_nhds.liminf_eq.le
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  unfold sectionMass
  rw [lintegral_finsetSum _ (fun i _ => tagLineMeas hm _)]
  refine (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => hi (b i) (b.orthonormal.1 i))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

#print axioms tagTotal

end Inversion

end NonLocalLib.Application.C10
