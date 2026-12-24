module

public import NonLocalLib.Application.N3
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Compactly supported primitives on the open bar

Tao, Tian and Du (2017), pp. 286–287, (18) and Lemma 3.4.
Compactness gives a distributional derivative on the interior.
Here we construct all the zero-mean derivative tests needed to
recover the primitive representation in the local space S₀.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Energy
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel
open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Neumann NonLocalLib.Kernel.Isotropic
open scoped Classical ContDiff RealInnerProductSpace

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J
local notation "X" => Lp ℝ 2 (volume : Measure ℝ)
local notation "Y" => Lp ℝ 2 μ


variable {q : ℝ → ℝ}

/-- Smooth test supported strictly inside (0,1). -/
structure Probe (q : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ q
  compact : HasCompactSupport q
  inside : tsupport q ⊆ J

theorem Probe.zero (h : Probe q) {x : ℝ} (hx : x ∉ J) : q x = 0 := by
  by_contra hn
  exact hx (h.inside (subset_tsupport q hn))

theorem bump : ∃ q : ℝ → ℝ, Probe q ∧ (∫ x in J, q x) = 1 := by
  let f : ContDiffBump (1/2 : ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  have inside : tsupport (f.normed volume) ⊆ J := by
    rw [f.tsupport_normed_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    change -(1/4 : ℝ) ≤ x-1/2 ∧ x-1/2 ≤ 1/4 at hx
    exact ⟨by linarith, by linarith⟩
  have hq : Probe (f.normed volume) := ⟨f.contDiff_normed, by
    unfold HasCompactSupport
    rw [f.tsupport_normed_eq]
    exact isCompact_closedBall _ _, inside⟩
  refine ⟨_, hq, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx => hq.zero hx)]
  exact f.integral_normed

theorem Probe.sub_scaled (h : Probe q) {b : ℝ → ℝ} (hb : Probe b) (a : ℝ) :
    Probe (fun x => q x - a * b x) := by
  have hs : tsupport (fun x => q x - a * b x) ⊆ tsupport q ∪ tsupport b := by
    apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
    intro x hx
    by_contra hn
    have e : q x = 0 := by
      by_contra he
      exact hn (Or.inl (subset_tsupport q he))
    have f : b x = 0 := by
      by_contra hf
      exact hn (Or.inr (subset_tsupport b hf))
    exact hx (by simp [e, f])
  exact ⟨h.smooth.sub (contDiff_const.mul hb.smooth),
    (h.compact.union hb.compact).of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (union_subset h.inside hb.inside)⟩

theorem Probe.bounds (h : Probe q) :
    ∃ a b : ℝ, 0 < a ∧ b < 1 ∧ tsupport q ⊆ Icc a b := by
  by_cases hn : (tsupport q).Nonempty
  · obtain ⟨a,ha⟩ := h.compact.exists_isLeast hn
    obtain ⟨b,hb⟩ := h.compact.exists_isGreatest hn
    exact ⟨a,b,(h.inside ha.1).1,(h.inside hb.1).2,fun _ hx => ⟨ha.2 hx,hb.2 hx⟩⟩
  · exact ⟨1,0,zero_lt_one,zero_lt_one,fun x hx => (hn ⟨x,hx⟩).elim⟩

/-- Zero total mass ensures that the primitive vanishes on both
components of the exterior of a compact interval inside J. -/
theorem Probe.primitive_support (h : Probe q) (z : (∫ x in J, q x) = 0) :
    HasCompactSupport (primitive q) ∧ tsupport (primitive q) ⊆ J := by
  obtain ⟨a,b,ha,hb,hs⟩ := h.bounds
  have hq : tsupport (primitive q) ⊆ Icc a b := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    constructor
    · by_contra! hxa
      apply hx
      rw [primitive]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro y hy
      by_contra hne
      exact (not_lt.mpr (hs (subset_tsupport q hne)).1) (lt_trans hy hxa)
    · by_contra! hxb
      apply hx
      rw [primitive, setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact z
      · intro y hy
        by_contra hne
        exact hy (lt_of_le_of_lt (hs (subset_tsupport q hne)).2 hxb)
  exact ⟨isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hq,
    hq.trans (Icc_subset_Ioo ha hb)⟩

theorem Probe.primitive_derivative (h : Probe q) (z : (∫ x in J, q x) = 0) (x : ℝ) :
    HasDerivAt (primitive q) (q x) x := by
  by_cases hx : x ∈ J
  · have hc := h.smooth.continuous
    have e : HasDerivAt (fun b => ∫ y in (0 : ℝ)..b, q y) (q x) x :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    apply e.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact primitive_eq q hy
  · rw [h.zero hx]
    have ho : x ∈ (tsupport (primitive q))ᶜ := fun ha => hx ((h.primitive_support z).2 ha)
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds ho] with y hy
    by_contra hn
    exact hy (subset_tsupport _ hn)

theorem Probe.antiderivative (h : Probe q) (z : (∫ x in J, q x) = 0) :
    Probe (primitive q) ∧ ∀ x, fderiv ℝ (primitive q) x 1 = q x := by
  have hd := h.primitive_derivative z
  have hq : deriv (primitive q) = q := funext (fun x => (hd x).deriv)
  refine ⟨⟨?_,(h.primitive_support z).1,(h.primitive_support z).2⟩, fun x => (hd x).deriv⟩
  rw [contDiff_infty_iff_deriv, hq]
  exact ⟨fun x => (hd x).differentiableAt, h.smooth⟩

#print axioms Probe.antiderivative

end NonLocalLib.Application.N3.Energy
