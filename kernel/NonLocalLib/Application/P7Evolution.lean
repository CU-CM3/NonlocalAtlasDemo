module

public import NonLocalLib.Application.P7History
public import NonLocalLib.Application.P7Picard
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Topology NonLocalLib.Kernel.Softening NonLocalLib.Kernel.BondHistory
open scoped ENNReal NNReal RealInnerProductSpace

namespace NonLocalLib.Application.P7.Fracture

/-!
# P7 · The distributed history equation

We use displacement–velocity pairs in the ambient L∞ space. Restricting
the observation and source points in the kernel incorporates the body
and interaction masks. We prove both components stay zero outside the
body. Derivatives are taken on the closed time interval, so the endpoint
values are one-sided. There is no short-time hypothesis.
-/

namespace Material

open NonLocalLib.Application.P7Picard

abbrev Pair (d : ℕ) := Field d × Field d

variable {d : ℕ} {T : ℝ} (K : Material d) (hT : 0 ≤ T)
  (W : Pair d) (b : Paths T (Field d)) (U : Paths T (Pair d))

def extend (t : ℝ) : Pair d := U (projIcc 0 T hT t)

theorem extend_continuous : Continuous (extend hT U) :=
  U.continuous.comp continuous_projIcc

def window (t : ℝ) : C(Past T, Field d) :=
  ⟨fun r => (extend hT U (t+r)).1,
    ((extend_continuous hT U).comp (continuous_const.add continuous_subtypeVal)).fst⟩

private theorem window_continuous : Continuous (window hT U) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((extend_continuous hT U).comp (continuous_fst.add
    (continuous_subtypeVal.comp continuous_snd))).fst

def rhs (t : ℝ) : Pair d :=
  ((extend hT U t).2, K.force (now hT) (window hT U t) + b (projIcc 0 T hT t))

theorem rhs_continuous : Continuous (K.rhs hT b U) := by
  have l : LipschitzWith ⟨K.rate, K.rate_pos⟩ (K.force (now hT)) :=
    LipschitzWith.of_dist_le_mul fun w v => by
      simpa only [dist_eq_norm] using! K.change (now hT) w v
  exact (extend_continuous hT U).snd.prodMk ((l.continuous.comp
    (window_continuous hT U)).add (b.continuous.comp continuous_projIcc))

private theorem history (V : Paths T (Pair d)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T)
    (R : ℝ) (h : ∀ r : Icc (0 : ℝ) T, (r : ℝ) ≤ s → dist (U r) (V r) ≤ R) :
    ‖K.rhs hT b U s - K.rhs hT b V s‖ ≤ max 1 K.rate * R := by
  have r := h ⟨s,hs⟩ le_rfl
  have r₀ := dist_nonneg.trans r
  have e (x : ℝ) (hx : x ≤ s) : ‖extend hT U x - extend hT V x‖ ≤ R := by
    rw [← dist_eq_norm]
    exact h _ (max_le hs.1 ((min_le_right T x).trans hx))
  have w : ‖window hT U s - window hT V s‖ ≤ R := by
    apply (ContinuousMap.norm_le _ r₀).mpr
    intro a
    exact (norm_fst_le (extend hT U (s+a) - extend hT V (s+a))).trans
      (e _ (add_le_of_nonpos_right a.property.2))
  change max ‖(extend hT U s).2 - (extend hT V s).2‖
    ‖(K.force (now hT) (window hT U s) + b (projIcc 0 T hT s)) -
      (K.force (now hT) (window hT V s) + b (projIcc 0 T hT s))‖ ≤ _
  rw [add_sub_add_right_eq_sub]
  refine max_le ((norm_snd_le _).trans ((e s le_rfl).trans ?_)) ?_
  · exact (le_mul_of_one_le_left r₀ (le_max_left _ _))
  exact (K.change (now hT) _ _).trans ((mul_le_mul_of_nonneg_left w K.rate_pos).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) r₀))

def primitive (t : ℝ) : Pair d := (∫ s in (0 : ℝ)..t, K.rhs hT b U s) + W

theorem primitive_deriv (t : ℝ) :
    HasDerivAt (K.primitive hT W b U) (K.rhs hT b U t) t := by
  have c := K.rhs_continuous hT b U
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt).add_const W

def picard : Paths T (Pair d) :=
  ⟨fun t => K.primitive hT W b U (t : ℝ),
    (continuous_iff_continuousAt.mpr fun t =>
      (K.primitive_deriv hT W b U t).continuousAt).comp continuous_subtypeVal⟩

private theorem integralMap :
    IntegralMap W (max 1 K.rate) (K.rhs hT b) (K.picard hT W b) :=
  ⟨zero_le_one.trans (le_max_left _ _), K.history hT b,
    fun Y t _ => (K.rhs_continuous hT b Y).intervalIntegrable 0 t,
    fun _ _ => rfl⟩

def Solves : Prop :=
  extend hT U 0 = W ∧ ∀ t ∈ Icc (0 : ℝ) T,
    HasDerivWithinAt (fun r => (extend hT U r).1) (extend hT U t).2 (Icc 0 T) t ∧
    HasDerivWithinAt (fun r => (extend hT U r).2)
      (K.force (now hT) (window hT U t) + b (projIcc 0 T hT t)) (Icc 0 T) t

theorem solves_iff : K.Solves hT W b U ↔
    ∀ t : Icc (0 : ℝ) T, U t = K.primitive hT W b U t := by
  have co (t : Icc (0 : ℝ) T) : extend hT U t = U t := by
    rw [extend,projIcc_val]
  constructor
  · rintro ⟨u,h⟩ t
    have d (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) t) :
        HasDerivAt (extend hT U) (K.rhs hT b U r) r := by
      have k := h r ⟨hr.1.le,hr.2.le.trans t.property.2⟩
      exact (k.1.prodMk k.2).hasDerivAt
        (Icc_mem_nhds hr.1 (hr.2.trans_le t.property.2))
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
      (extend_continuous hT U).continuousOn d ((K.rhs_continuous hT b U).intervalIntegrable 0 t)
    rw [primitive,e,u,sub_add_cancel,co]
  intro h
  have e (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : extend hT U t = K.primitive hT W b U t :=
    (co ⟨t,ht⟩).trans (h ⟨t,ht⟩)
  refine ⟨?_,fun t ht => ?_⟩
  · rw [e 0 (left_mem_Icc.mpr hT),primitive,intervalIntegral.integral_same,zero_add]
  have d : HasDerivWithinAt (extend hT U) (K.rhs hT b U t) (Icc 0 T) t :=
    (K.primitive_deriv hT W b U t).hasDerivWithinAt.congr_of_mem e ht
  exact ⟨(ContinuousLinearMap.fst ℝ (Field _) (Field _)).hasFDerivAt.comp_hasDerivWithinAt t d,
    (ContinuousLinearMap.snd ℝ (Field _) (Field _)).hasFDerivAt.comp_hasDerivWithinAt t d⟩

theorem boundary {Ω : Set (Space d)} (hΩ : MeasurableSet Ω)
    (hk : ∀ᵐ x ∂volume, x ∉ Ω → ∀ᵐ y ∂volume, K.k x y = 0)
    (hw : Supported Ω W.1 ∧ Supported Ω W.2) (hb : ∀ t, Supported Ω (b t))
    (e : K.Solves hT W b U) :
    ∀ t, Supported Ω (U t).1 ∧ Supported Ω (U t).2 := by
  obtain ⟨B,m⟩ := exterior hΩ
  have a := (K.solves_iff hT W b U).mp e
  have r (L : Pair d →L[ℝ] Field d) (hw : B (L W) = 0)
      (hr : ∀ s, B (L (K.rhs hT b U s)) = 0) (t : Icc (0 : ℝ) T) :
      B (L (U t)) = 0 := by
    let D := B.comp L
    change D (U t) = 0
    rw [a t,primitive,map_add,← D.intervalIntegral_comp_comm
      ((K.rhs_continuous hT b U).intervalIntegrable 0 t)]
    change (∫ s in (0 : ℝ)..(t : ℝ), B (L (K.rhs hT b U s))) + B (L W) = 0
    simp [hr,hw]
  have v (t : Icc (0 : ℝ) T) : B (U t).2 = 0 := by
    apply r (ContinuousLinearMap.snd ℝ _ _) ((mask_iff m _).mpr hw.2) _ t
    intro s
    change B (K.force (now hT) (window hT U s) + b (projIcc 0 T hT s)) = 0
    rw [map_add,(mask_iff m _).mpr (K.supported (now hT) hk _),
      (mask_iff m _).mpr (hb _),add_zero]
  intro t
  exact ⟨(mask_iff m _).mp (r (ContinuousLinearMap.fst ℝ _ _)
    ((mask_iff m _).mpr hw.1) (fun s => v (projIcc 0 T hT s)) t), (mask_iff m _).mp (v t)⟩

-- claim: P7-result-1@2
/-- Theorems 2–3, pp. 205–207. Existence and uniqueness of the
displacement and velocity with continuous acceleration, for the
actual irreversible law and zero exterior displacement. -/
theorem wellposed {Ω : Set (Space d)} (hΩ : MeasurableSet Ω)
    (hk : ∀ᵐ x ∂volume, x ∉ Ω → ∀ᵐ y ∂volume, K.k x y = 0)
    (hw : Supported Ω W.1 ∧ Supported Ω W.2) (hb : ∀ t, Supported Ω (b t)) :
    ∃! Y : Paths T (Pair d), K.Solves hT W b Y ∧ Continuous (K.rhs hT b Y) ∧
      (∀ t : Icc (0 : ℝ) T, Y t = K.primitive hT W b Y t) ∧
      (∀ t, Supported Ω (Y t).1 ∧ Supported Ω (Y t).2) := by
  obtain ⟨Y,h,u⟩ := uniqueHistory hT (K.integralMap hT W b)
  have e := (K.solves_iff hT W b Y).mpr h
  exact ⟨Y, ⟨e, K.rhs_continuous hT b Y, h, K.boundary hT W b Y hΩ hk hw hb e⟩,
    fun Z hz => u Z ((K.solves_iff hT W b Z).mp hz.1)⟩

#print axioms wellposed

end Material

end NonLocalLib.Application.P7.Fracture

end
