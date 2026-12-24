module

public import NonLocalLib.Application.P10Rule
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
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
open Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace NonLocalLib.Application.P10.Moments

/-!
# P10 · The three peridynamic bond responses

The reference offset carries a probability density. The mass of the
physical kernel is included in the contrast. We allow the contrast on
the backward increment to differ from the contrast on the forward one.
-/

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {Ω : Set X} {d : ℕ} {A Q B R : ℝ}

/-- Pointwise coefficients, extended to the ambient space. -/
structure Material (X : Type*) [MeasurableSpace X] (A Q : ℝ) where
  α : X → ℝ
  τ : X → ℝ
  mα : Measurable α
  mτ : Measurable τ
  apos : 0 ≤ A
  qpos : 0 ≤ Q
  ha : ∀ x, |α x| ≤ A
  hq : ∀ x, |τ x| ≤ Q

/-- A single interaction scale. The physical displacement between the
two endpoints is Δ. The shift is Δ in space and (Δ,0) in space-time. -/
structure Layer (Ω : Set X) (d : ℕ) (B R : ℝ) where
  domain : MeasurableSet Ω
  ν : Measure (Vec d)
  prob : IsProbabilityMeasure ν
  shift : Vec d → X
  ms : Measurable shift
  Δ : Vec d → Vec d
  md : Measurable Δ
  plus : X × Vec d → ℝ
  minus : X × Vec d → ℝ
  mp : Measurable plus
  mm : Measurable minus
  bpos : 0 ≤ B
  rpos : 0 ≤ R
  hp : ∀ q, |plus q| ≤ B
  hm : ∀ q, |minus q| ≤ B
  radius : ∀ᵐ z ∂ν, ‖Δ z‖ ≤ R

namespace Layer

variable (K : Layer Ω d B R)

def dir (z : Vec d) := ‖K.Δ z‖⁻¹ • K.Δ z

omit [NormedAddCommGroup X] [BorelSpace X] [SecondCountableTopology X] in
theorem dirCap (z : Vec d) : ‖K.dir z‖ ≤ 1 := by
  by_cases h : K.Δ z = 0
  · simp [h, dir]
  exact le_of_eq (by simpa [dir] using norm_smul_inv_norm (𝕜 := ℝ) h)

private theorem gap (a b : Vec d) : ‖b-a‖ ≤ 2*max ‖a‖ ‖b‖ := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (le_max_right _ _) (le_max_left _ _))

def bond (M : Material X A Q) : Rule Ω K.ν (Vec d) (Vec d) (4*B*A) where
  domain := K.domain
  shift := K.shift
  ms := K.ms
  term := fun x z a b => (K.plus (x,z)*(M.α x+M.α (x+K.shift z))*
    ⟪K.dir z,b-a⟫) • K.dir z
  mt := by
    intro a b ma mb
    have j : Measurable (fun q : X × Vec d => K.dir q.2) :=
      (K.md.norm.inv.smul K.md).comp measurable_snd
    have h := (M.mα.comp measurable_fst).add (M.mα.comp
      (measurable_fst.add (K.ms.comp measurable_snd)))
    exact ((K.mp.mul h).mul
      (j.stronglyMeasurable.inner (𝕜 := ℝ) (mb.sub ma).stronglyMeasurable).measurable).smul j
  add := by
    intro x z a b c d
    rw [add_sub_add_comm, inner_add_right, mul_add, add_smul]
  smul := by
    intro x z c a b
    rw [← smul_sub, real_inner_smul_right, mul_left_comm, mul_smul]
  pos := by have := K.bpos; have := M.apos; positivity
  cap := by
    refine .of_forall fun z x a b => ?_
    have i := (abs_real_inner_le_norm (K.dir z) (b-a)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (K.dirCap z)).trans (gap a b))
    have h : |M.α x + M.α (x+K.shift z)| ≤ 2*A := by
      rw [two_mul]
      exact (abs_add_le _ _).trans (add_le_add (M.ha _) (M.ha _))
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) (K.dirCap z)).trans ?_
    rw [abs_mul, abs_mul]
    have cp := K.bpos
    have ap := M.apos
    exact (mul_le_mul (mul_le_mul (K.hp _) h (abs_nonneg _) cp) i
      (abs_nonneg _) (by positivity)).trans_eq (by ring)

def moment : Rule Ω K.ν (Vec d) ℝ (2*B*R) where
  domain := K.domain
  shift := K.shift
  ms := K.ms
  term := fun x z a b => K.minus (x,z)*⟪K.Δ z,b-a⟫
  mt := by
    intro a b ma mb
    exact K.mm.mul ((K.md.comp measurable_snd).stronglyMeasurable.inner
      (𝕜 := ℝ) (mb.sub ma).stronglyMeasurable).measurable
  add := by
    intro x z a b c d
    rw [add_sub_add_comm, inner_add_right, mul_add]
  smul := by
    intro x z c a b
    rw [← smul_sub, real_inner_smul_right, mul_left_comm, smul_eq_mul]
  pos := by have := K.bpos; have := K.rpos; positivity
  cap := by
    filter_upwards [K.radius] with z hz
    intro x a b
    rw [Real.norm_eq_abs, abs_mul]
    have i := (abs_real_inner_le_norm (K.Δ z) (b-a)).trans
      (mul_le_mul hz (gap a b) (norm_nonneg _) K.rpos)
    exact (mul_le_mul (K.hm _) i (abs_nonneg _) K.bpos).trans_eq (by ring)

def state (M : Material X A Q) : Rule Ω K.ν ℝ (Vec d) (2*B*Q*R) where
  domain := K.domain
  shift := K.shift
  ms := K.ms
  term := fun x z a b => (K.minus (x,z)*(M.τ x*a + M.τ (x+K.shift z)*b)) • K.Δ z
  mt := by
    intro a b ma mb
    have h := ((M.mτ.comp measurable_fst).mul ma).add
      ((M.mτ.comp (measurable_fst.add (K.ms.comp measurable_snd))).mul mb)
    exact (K.mm.mul h).smul (K.md.comp measurable_snd)
  add := by
    intro x z a b c d
    rw [mul_add (M.τ x), mul_add (M.τ (x+K.shift z)), add_add_add_comm, mul_add, add_smul]
  smul := by
    intro x z c a b
    simp only [smul_eq_mul, ← mul_smul]
    congr 1
    ring
  pos := by have := K.bpos; have := M.qpos; have := K.rpos; positivity
  cap := by
    filter_upwards [K.radius] with z hz
    intro x a b
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have h : |M.τ x*a + M.τ (x+K.shift z)*b| ≤ 2*(Q*max ‖a‖ ‖b‖) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, two_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul (M.hq _) (le_max_left _ _) (abs_nonneg _) M.qpos)
        (mul_le_mul (M.hq _) (le_max_right _ _) (abs_nonneg _) M.qpos)
    have cp := K.bpos
    have qp := M.qpos
    exact (mul_le_mul (mul_le_mul (K.hm _) h (abs_nonneg _) cp) hz
      (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Layer

variable {m : Measure X} [Measure.IsAddRightInvariant m] [SigmaFinite m]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]

abbrev Field (Ω : Set X) (m : Measure X) (p : ℝ≥0∞) (d : ℕ) := Lp (Vec d) p (m.restrict Ω)
abbrev Scalar (Ω : Set X) (m : Measure X) (p : ℝ≥0∞) := Lp ℝ p (m.restrict Ω)

structure Operators (Ω : Set X) (m : Measure X) (p : ℝ≥0∞) (d : ℕ) [Fact (1 ≤ p)] where
  bond : Field Ω m p d →L[ℝ] Field Ω m p d
  moment : Field Ω m p d →L[ℝ] Scalar Ω m p
  state : Scalar Ω m p →L[ℝ] Field Ω m p d

namespace Operators

variable (U : Operators Ω m p d) (M : Material X A Q) (K : Layer Ω d B R)

def Represents : Prop :=
  (∀ u, ⇑(U.bond u) =ᵐ[m.restrict Ω] (K.bond M).act u) ∧
  (∀ u, ⇑(U.moment u) =ᵐ[m.restrict Ω] K.moment.act u) ∧
  (∀ u, ⇑(U.state u) =ᵐ[m.restrict Ω] (K.state M).act u)

structure Bounds (U : Operators Ω m p d) (A Q B R : ℝ) : Prop where
  bond : ‖U.bond‖ ≤ 2 * (4*B*A)
  moment : ‖U.moment‖ ≤ 2 * (2*B*R)
  state : ‖U.state‖ ≤ 2 * (2*B*Q*R)

theorem exists_ops (m : Measure X) [Measure.IsAddRightInvariant m] [SigmaFinite m]
    (hp : p ≠ ∞) : ∃ U : Operators Ω m p d, U.Represents M K ∧ U.Bounds A Q B R := by
  let _ := K.prob
  obtain ⟨b,hb,eb⟩ := (K.bond M).bounded (m := m) hp
  obtain ⟨g,hg,eg⟩ := K.moment.bounded (m := m) hp
  obtain ⟨s,hs,es⟩ := (K.state M).bounded (m := m) hp
  exact ⟨⟨b,g,s⟩, ⟨eb,eg,es⟩, ⟨hb,hg,hs⟩⟩

omit [m.IsAddRightInvariant] [SigmaFinite m] in
theorem unique {U V : Operators Ω m p d} {M : Material X A Q} {K : Layer Ω d B R}
    (hu : U.Represents M K) (hv : V.Represents M K) : U = V := by
  have b : U.bond = V.bond :=
    ContinuousLinearMap.ext fun u => Lp.ext ((hu.1 u).trans (hv.1 u).symm)
  have g : U.moment = V.moment :=
    ContinuousLinearMap.ext fun u => Lp.ext ((hu.2.1 u).trans (hv.2.1 u).symm)
  have s : U.state = V.state :=
    ContinuousLinearMap.ext fun u => Lp.ext ((hu.2.2 u).trans (hv.2.2 u).symm)
  cases U
  cases V
  congr

def force (V : Operators Ω m p d) :=
  U.bond + V.bond + (U.state + V.state).comp (U.moment + V.moment)

def auxiliary (V : Operators Ω m p d) :=
  U.bond + V.bond + U.state.comp U.moment

end Operators

end NonLocalLib.Application.P10.Moments

end
