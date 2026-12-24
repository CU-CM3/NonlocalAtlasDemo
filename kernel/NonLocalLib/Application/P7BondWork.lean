module

public import NonLocalLib.Application.P7Primitive
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology NonLocalLib.Kernel.Softening NonLocalLib.Kernel.BondHistory
open scoped RealInnerProductSpace NNReal

namespace NonLocalLib.Application.P7.Account

/-!
# P7 · Pointwise work of the irreversible pair force

The ambient observation measure will include the fixed collar, with
velocity zero there. We need no differentiability in the spatial variables.
-/

structure Motion (d : ℕ) (T : ℝ) where
  q : Thresholds
  k : Space d → Space d → ℝ
  u : ℝ → Space d → Space d
  v : ℝ → Space d → Space d
  a : ℝ → Space d → Space d
  b : Space d → Space d
  pos : ∀ x y, 0 ≤ k x y
  symm : ∀ x y, k x y = k y x
  mkernel : Measurable (Function.uncurry k)
  mu : Measurable (Function.uncurry u)
  mv : Measurable (Function.uncurry v)
  cu : ∀ x, Continuous fun r => u r x
  cv : ∀ x, Continuous fun r => v r x
  ca : ∀ x, ContinuousOn (fun r => a r x) (Icc 0 T)
  du : ∀ r ∈ Icc 0 T, ∀ x, HasDerivAt (fun w => u w x) (v r x) r
  dv : ∀ r ∈ Icc 0 T, ∀ x, HasDerivAt (fun w => v w x) (a r x) r
  speed : ℝ≥0
  cap : ∀ r ∈ Icc 0 T, ∀ x, ‖v r x‖ ≤ speed

end NonLocalLib.Application.P7.Account

namespace NonLocalLib.Application.P7.Account.Motion

variable {d : ℕ} {T s t : ℝ} (U : Motion d T) (x y : Space d)

abbrev Pair (d : ℕ) := Space d × Space d

def force (r : ℝ) (x y : Space d) : Space d :=
  U.k x y • (weakening U.q (bond U.u x y) r • radial U.q (bond U.u x y r))

def potential (r : ℝ) (z : Pair d) :=
  ‖z.2-z.1‖ * U.k z.1 z.2 * stored U.q (bond U.u z.1 z.2) r

def power (r : ℝ) (z : Pair d) :=
  ⟪U.v r z.1,U.force r z.1 z.2⟫

def work (s t : ℝ) (z : Pair d) :=
  ∫ r in Ioc s t, U.power r z

def body (r : ℝ) (x : Space d) :=
  1/2 * ‖U.v r x‖^2 - ⟪U.u r x,U.b x⟫

def total (μ : Measure (Space d)) (r : ℝ) :=
  1/2 * (∫ z, U.potential r z ∂μ.prod μ) + ∫ x, U.body r x ∂μ

theorem time : Continuous (bond U.u x y) :=
  (continuous_const (y := ‖y-x‖⁻¹)).smul (((U.cu y).sub (U.cu x)).add (continuous_const (y := y-x)))

theorem dbond (r : ℝ) (h : r ∈ Icc 0 T) :
    HasDerivAt (bond U.u x y) (‖y-x‖⁻¹ • (U.v r y - U.v r x)) r :=
  (((U.du r h y).sub (U.du r h x)).add_const (y-x)).const_smul ‖y-x‖⁻¹

theorem speedBound :
    LipschitzOnWith (‖y-x‖₊⁻¹ * (U.speed + U.speed)) (bond U.u x y) (Icc 0 T) := by
  apply Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc _ _)
    (fun r hr => (U.dbond x y r hr).hasDerivWithinAt)
  intro r hr
  apply NNReal.coe_le_coe.mp
  rw [coe_nnNorm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖y-x‖⁻¹)]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (U.cap r hr y) (U.cap r hr x))) (by positivity)

theorem force_rev (r : ℝ) : U.force r y x = -U.force r x y := by
  have e (w : ℝ) : bond U.u y x w = -bond U.u x y w := by
    rw [bond,bond,norm_sub_rev,← smul_neg]
    congr 1
    abel
  have h : (fun w => stretch (bond U.u y x w)) =
      (fun w => stretch (bond U.u x y w)) := by
    funext w
    simp only [stretch,e w,norm_neg]
  simp only [force,weakening,h,U.symm y x]
  simp only [radial,e,axis,stretch,norm_neg,smul_neg]

theorem force_bound (r : ℝ) : ‖U.force r x y‖ ≤ U.q.bound * U.k x y := by
  rw [force,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (U.pos x y),abs_of_nonneg (show 0 ≤ weakening _ _ _ from
      (U.q.damage_bounds _).1),mul_comm U.q.bound]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (norm_nonneg _) (U.q.damage_bounds _).2).trans
      (radial_bound _ _)) (U.pos _ _)

theorem power_bound (r : ℝ) (h : r ∈ Icc 0 T) :
    ‖U.power r (x,y)‖ ≤ U.speed * U.q.bound * U.k x y := by
  rw [power,Real.norm_eq_abs,mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (U.cap r h x)
    (U.force_bound x y r) (norm_nonneg _) U.speed.coe_nonneg)

private theorem peakMeas {X : Type*} [MeasurableSpace X]
    (r : X → ℝ) (m : Measurable r) (g : X → ℝ → ℝ)
    (c : ∀ z, Continuous (g z))
    (h : ∀ w : X → ℝ, Measurable w → Measurable fun z => g z (w z)) :
    Measurable fun z => P7Energy.peak (g z) (r z) := by
  let l (z : X) (a : ℝ) := min (max 0 a) (max 0 (r z))
  let a := TopologicalSpace.denseSeq ℝ
  have dense : DenseRange a := TopologicalSpace.denseRange_denseSeq ℝ
  have e (z : X) : P7Energy.peak (g z) (r z) = ⨆ i, g z (l z (a i)) := by
    have b := isCompact_Icc.bddAbove_image (K := Icc 0 (max 0 (r z))) (c z).continuousOn
    have mem (w : ℝ) : g z (l z w) ∈ g z '' Icc 0 (max 0 (r z)) :=
      mem_image_of_mem _ ⟨le_min (le_max_left _ _) (le_max_left _ _),min_le_right _ _⟩
    have b' : BddAbove (range fun i => g z (l z (a i))) := b.mono (by
      rintro _ ⟨i,rfl⟩
      exact mem (a i))
    apply le_antisymm _ (ciSup_le fun i => le_csSup b (mem (a i)))
    refine csSup_le ((nonempty_Icc.mpr (le_max_left _ _)).image _) ?_
    rintro _ ⟨w,hw,rfl⟩
    have d : Continuous (fun t => g z (l z t)) :=
      (c z).comp ((continuous_const.max continuous_id).min continuous_const)
    have u : g z (l z w) ≤ ⨆ i, g z (l z (a i)) :=
      dense.induction_on w (isClosed_le d continuous_const) (fun i => le_ciSup b' i)
    simpa only [l,max_eq_right hw.1,min_eq_left hw.2] using u
  simp_rw [e]
  exact Measurable.iSup (f := fun i z => g z (l z (a i))) fun i =>
    h _ ((measurable_const.max measurable_const).min (measurable_const.max m))

theorem forceMeas : Measurable fun z : Pair d × ℝ => U.force z.2 z.1.1 z.1.2 := by
  let b (z : Pair d × ℝ) := bond U.u z.1.1 z.1.2
  have mb (w : Pair d × ℝ → ℝ) (hw : Measurable w) : Measurable fun z => b z (w z) := by
    have p : Measurable (fun z : Pair d × ℝ => z.1.2 - z.1.1) :=
      measurable_fst.snd.sub measurable_fst.fst
    exact p.norm.inv.smul (((U.mu.comp (hw.prodMk measurable_fst.snd)).sub
      (U.mu.comp (hw.prodMk measurable_fst.fst))).add p)
  have mp := peakMeas Prod.snd measurable_snd (fun z r => stretch (b z r))
    (fun z => (U.time _ _).norm.sub continuous_const)
    (fun w m => (mb w m).norm.sub measurable_const)
  have md : LipschitzWith ⟨U.q.loss,U.q.loss_pos.le⟩ U.q.damage :=
    LipschitzWith.of_dist_le_mul fun a b => by
      simpa only [Real.dist_eq] using! U.q.damage_change a b
  have p := mb Prod.snd measurable_snd
  exact (U.mkernel.comp measurable_fst).smul ((md.continuous.measurable.comp mp).smul
    (((forceContinuous U.q).measurable.comp (p.norm.sub measurable_const)).smul
      (p.norm.inv.smul p)))

theorem powerMeas : Measurable fun z : Pair d × ℝ => U.power z.2 z.1 :=
  (U.mv.comp (measurable_snd.prodMk measurable_fst.fst)).inner U.forceMeas

theorem pairCont :
    ContinuousOn (fun r => ⟪radial U.q (bond U.u x y r),‖y-x‖⁻¹ • (U.v r y - U.v r x)⟫ *
      weakening U.q (bond U.u x y) r) (Icc 0 T) := by
  have l : LipschitzWith ⟨3*U.q.slope,mul_nonneg (by norm_num) U.q.slope_pos.le⟩
      (@radial (Space d) _ _ U.q) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [dist_eq_norm,dist_eq_norm]
    exact radial_change _ _ _
  have w := (weakeningLip U.q (U.time x y) (U.speedBound x y)).continuousOn
  exact (((l.continuous.comp (U.time x y)).inner (𝕜 := ℝ)
    ((continuous_const (y := ‖y-x‖⁻¹)).smul ((U.cv y).sub (U.cv x)))).continuousOn).mul w

theorem powerIntegrable (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun r => U.power r (x,y)) (Ioc s t) := by
  have m : Measurable (fun r => U.power r (x,y)) :=
    U.powerMeas.comp (measurable_const.prodMk measurable_id)
  apply (integrableOn_const (s := Ioc s t) (μ := volume)
    (C := U.speed * U.q.bound * U.k x y) (by simp)).mono' m.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact U.power_bound x y r ⟨hs.1.trans hr.1.le,hr.2.trans ht.2⟩

theorem power_split (r : ℝ) :
    ‖y-x‖ * U.k x y * (⟪radial U.q (bond U.u x y r),‖y-x‖⁻¹ • (U.v r y - U.v r x)⟫ *
      weakening U.q (bond U.u x y) r) = -(U.power r (x,y)+U.power r (y,x)) := by
  by_cases h : y = x
  · subst y
    simp only [power,force,bond,sub_self,norm_zero,inv_zero,radial,
      axis,smul_zero,inner_zero_right,zero_add,neg_zero,zero_mul]
  have n := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  change _ = -(⟪U.v r x,U.force r x y⟫ + ⟪U.v r y,U.force r y x⟫)
  rw [U.force_rev x y,inner_neg_right,real_inner_comm _ (U.v r x),real_inner_comm _ (U.v r y)]
  simp only [force,real_inner_smul_left,real_inner_smul_right,inner_sub_right]
  field_simp
  ring

theorem bondEstimate (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (a : s ≤ t) :
    U.potential t (x,y) - U.potential s (x,y) ≤ -(U.work s t (x,y) + U.work s t (y,x)) := by
  have sub : Ioc s t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2)
  have c := ((U.pairCont x y).integrableOn_Icc (μ := volume)).mono_set sub
  have j := bondWork U.q (U.time x y) (U.speedBound x y) (U.dbond x y) hs ht a c
  rw [potential,potential,← mul_sub]
  refine (mul_le_mul_of_nonneg_left j (mul_nonneg (norm_nonneg _) (U.pos x y))).trans_eq ?_
  rw [← integral_const_mul,work,work,← integral_add
    (U.powerIntegrable x y hs ht) (U.powerIntegrable y x hs ht),← integral_neg]
  exact integral_congr_ae (Eventually.of_forall (U.power_split x y))

#print axioms bondEstimate

end NonLocalLib.Application.P7.Account.Motion
end
