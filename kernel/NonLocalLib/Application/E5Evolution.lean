module

public import NonLocalLib.Kernel.Oleinik
public import NonLocalLib.Kernel.ImplicitFlow
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Positive-time energy comparison with a single implicit step

For h = t − s, compare the true gradient G(r), s < r ≤ t, with
the time-independent Euler gradient F. The previous integrated
error is P. The monotone pressure pairing is tested against the
difference between the solution at r and the *new* discrete state.

Using the backward test of Oleinik bounds the square of the next
integrated error by the previous square plus 2 h ∫ ‖G‖². In
particular no estimate on a time derivative of the trace, nor any
convergence theorem for the discrete flow, enters this argument.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Intervals

open MeasureTheory Filter Set NonLocalLib.Kernel
open scoped RealInnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {s r t : ℝ} {G : ℝ → H}

theorem split {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → Y}
    (hsr : s ≤ r) (hrt : r ≤ t) (h₁ : IntegrableOn f (Ioc s r))
    (h₂ : IntegrableOn f (Ioc r t)) :
    (∫ a in Ioc s r, f a) + (∫ a in Ioc r t, f a) = ∫ a in Ioc s t, f a := by
  rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h₁ h₂,
    Ioc_union_Ioc_eq_Ioc hsr hrt]

theorem future {τ : Measure ℝ} [SFinite τ] (hg : Integrable G τ) :
    Integrable (fun r => ⟪G r, ∫ a in Ioi r, G a ∂τ⟫) τ := by
  refine (Oleinik.ordered_integrable hg).integral_prod_left.congr ?_
  refine Eventually.of_forall fun r => ?_
  change (∫ a, Oleinik.ordered G (r,a) ∂τ) = ⟪G r, ∫ a in Ioi r, G a ∂τ⟫
  rw [← integral_inner (𝕜 := ℝ) (hg.integrableOn (s := Ioi r)) (G r)]
  rw [← integral_indicator measurableSet_Ioi]
  exact integral_congr_ae (Eventually.of_forall fun a => by
    simp [Set.indicator_apply, Oleinik.ordered])

theorem subtract_const (hg : IntegrableOn G (Ioc s t)) (F : H) (hst : s ≤ t) :
    (∫ r in Ioc s t, G r - F) = (∫ r in Ioc s t, G r) - (t-s) • F := by
  rw [integral_sub hg (integrable_const _),setIntegral_const,Real.volume_real_Ioc_of_le hst]

omit [CompleteSpace H] in
theorem lag (F A : H) (hsr : s ≤ r) (hrt : r ≤ t) :
    (t-r)*⟪F,A-F⟫ ≤ (t-s)*‖A‖^2 := by
  have hu : ⟪F,A-F⟫ ≤ ‖A‖^2 := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq]
    nlinarith only [real_inner_le_norm F A,sq_nonneg (‖F‖-‖A‖),sq_nonneg ‖A‖,sq_nonneg ‖F‖]
  exact (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hrt)).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hsr t) (sq_nonneg _))

/-- The energy budget used by one implicit time step. -/
theorem budget (hg : IntegrableOn G (Ioc s t))
    (hq : IntegrableOn (fun r => ‖G r‖^2) (Ioc s t))
    (hst : s ≤ t) (P F : H)
    (mon : ∀ᵐ r ∂volume.restrict (Ioc s t),
      ⟪P + (∫ a in Ioc s r, G a) - (t-s) • F, G r - F⟫ ≤ 0) :
    ‖P + (∫ r in Ioc s t, G r) - (t-s) • F‖^2 ≤
      ‖P‖^2 + 2*(t-s)*(∫ r in Ioc s t, ‖G r‖^2) := by
  let τ := volume.restrict (Ioc s t)
  let D := fun r => G r - F
  let Q := ∫ r, D r ∂τ
  have hd : Integrable D τ := Integrable.sub hg (integrable_const _)
  have hQ : Q = (∫ r in Ioc s t, G r) - (t-s) • F := subtract_const hg F hst
  have h₁ (r : ℝ) (hr : r ∈ Ioc s t) :
      P + Q = (P + (∫ a in Ioc s r, G a) - (t-s) • F) +
        (∫ a in Ioi r, D a ∂τ) + (t-r) • F := by
    have hℓ : IntegrableOn G (Ioc s r) := hg.mono_set (fun _ hu => ⟨hu.1,hu.2.trans hr.2⟩)
    have hᵣ := hg.mono_set (Ioc_subset_Ioc_left hr.1.le)
    rw [hQ,← split hr.1.le hr.2 hℓ hᵣ]
    dsimp only [τ,D]
    rw [Measure.restrict_restrict measurableSet_Ioi,inter_comm,Ioc_inter_Ioi,
      sup_eq_right.mpr hr.1.le,subtract_const hᵣ F hr.2]
    abel
  have h₂ : (fun r => ⟪P + Q, D r⟫) ≤ᵐ[τ]
      (fun r => ⟪D r, ∫ a in Ioi r, D a ∂τ⟫ + (t-s)*‖G r‖^2) := by
    filter_upwards [mon,ae_restrict_mem measurableSet_Ioc] with r hm hr
    rw [h₁ r hr,inner_add_left,inner_add_left,real_inner_smul_left,
      real_inner_comm (D r) (∫ a in Ioi r, D a ∂τ)]
    dsimp only [D] at *
    linarith only [hm,lag F (G r) hr.1.le hr.2]
  have h₃ := integral_mono_ae (hd.const_inner (𝕜 := ℝ) (P+Q))
      ((future hd).add (Integrable.const_mul hq (t-s))) h₂
  simp only [Pi.add_apply] at h₃
  rw [integral_inner hd,integral_add (future hd) (Integrable.const_mul hq (t-s)),
    Oleinik.backward hd,integral_const_mul] at h₃
  change ⟪P+Q,Q⟫ ≤ ‖Q‖^2 / 2 + (t-s)*(∫ r in Ioc s t, ‖G r‖^2) at h₃
  rw [inner_add_left,real_inner_self_eq_norm_sq] at h₃
  rw [add_sub_assoc,← hQ,norm_add_sq_real]
  linarith only [h₃]

end NonLocalLib.Application.E5Intervals

/-!
# Bounded energy tests for weak nonlocal diffusion

A jump measure κ on pairs represents the symmetric energy.
For the half Laplacian, use (1.3) of de Pablo, Quirós, Rodríguez
and Vázquez, with density C_N / (2 |x−y|^(N+1)).
Changing the exponent to N+σ gives the fractional energy.

For a pressure difference the space of tests need contain only
bounded functions with square-integrable increments. Both the
one-sided sign test and the truncations of the pressure difference
are constructed below. In particular no pairing of the datum with
an unbounded pressure is required.
-/

namespace NonLocalLib.Application.E5Tests
open MeasureTheory Filter Set NonLocalLib.Kernel ImplicitFlow OrderGap
open scoped RealInnerProductSpace Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {u v f g w : X → ℝ} {m : ℝ}

abbrev Energy (κ : Measure (X × X)) := Lp ℝ 2 κ

def inc (w : X → ℝ) (z : X × X) : ℝ := w z.1 - w z.2

structure Lift (κ : Measure (X × X)) (w : X → ℝ) (G : Energy κ) : Prop where
  meas : Measurable w
  rep : G =ᵐ[κ] inc w

structure Test (κ : Measure (X × X)) (w : X → ℝ) (G : Energy κ) : Prop
    extends Lift κ w G where
  bound : ∃ M, ∀ x, ‖w x‖ ≤ M

abbrev Power (κ : Measure (X × X)) (m : ℝ) (u : X → ℝ) (G : Energy κ) :=
  Lift κ (pressure m ∘ u) G

def dual (μ : Measure X) (f w : X → ℝ) := ∫ x, f x * w x ∂μ

/-- The integrated weak equation or a single implicit step. -/
def Balance (μ : Measure X) (κ : Measure (X × X)) (u v : X → ℝ) (G : Energy κ) : Prop :=
  ∀ w W, Test κ w W → dual μ u w - dual μ v w = -⟪G,W⟫

variable {P Q G F Z : Energy κ}

theorem Power.sub (hu : Power κ m u G) (hv : Power κ m v F) :
    Lift κ (trace m u v) (G-F) := by
  refine ⟨hu.meas.sub hv.meas,?_⟩
  filter_upwards [Lp.coeFn_sub G F,hu.rep,hv.rep] with z he hx hy
  rw [he,Pi.sub_apply,hx,hy]
  simp only [inc,trace,Function.comp_apply]
  ring

theorem Lift.compose (hw : Lift κ w Z) (p : ℝ → ℝ) (hc : Continuous p)
    (C : ℝ) (hC : 0 ≤ C) (hLip : ∀ a b, |p a - p b| ≤ C*|a-b|)
    (hb : ∃ M, ∀ t, ‖p t‖ ≤ M) : ∃ P, Test κ (p ∘ w) P := by
  have hm := hc.measurable.comp hw.meas
  have h : MemLp (inc (p ∘ w)) 2 κ := by
    refine ((Lp.memLp Z).const_mul C).of_le
      ((hm.comp measurable_fst).sub (hm.comp measurable_snd)).aestronglyMeasurable ?_
    filter_upwards [hw.rep] with z hz
    rw [hz,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg hC]
    exact hLip _ _
  obtain ⟨M,hM⟩ := hb
  exact ⟨h.toLp _,⟨hm,h.coeFn_toLp⟩,M,fun x => hM (w x)⟩

theorem Test.pair (hw : Test κ w P) (hu : Integrable u μ) :
    Integrable (fun x => u x * w x) μ := by
  obtain ⟨M,hM⟩ := hw.bound
  exact hu.mul_bdd hw.meas.aestronglyMeasurable (Eventually.of_forall hM)

theorem Test.subtract (hw : Test κ w P) (hu : Integrable u μ) (hv : Integrable v μ) :
    dual μ u w - dual μ v w = dual μ (u-v) w := by
  unfold dual
  rw [← integral_sub (hw.pair hu) (hw.pair hv)]
  simp only [Pi.sub_apply,sub_mul]

theorem min_bound (a b c : ℝ) : |min a c - min b c| ≤ |a-b| := by
  simpa only [sub_self,abs_zero,max_eq_left (abs_nonneg (a-b))] using
    abs_min_sub_min_le_max a c b c

def positive (n : ℕ) (r : ℝ) := min (max (n*r) 0) 1

theorem positive_range (n : ℕ) (r : ℝ) : positive n r ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

theorem positive_test (hw : Lift κ w Z) (n : ℕ) :
    ∃ P, Test κ (positive n ∘ w) P ∧ 0 ≤ ⟪Z,P⟫ := by
  have hc : Continuous (positive n) :=
    ((continuous_const.mul continuous_id).max continuous_const).min continuous_const
  have hl (a b : ℝ) : |positive n a - positive n b| ≤ n*|a-b| := by
    refine ((min_bound _ _ _).trans (abs_max_sub_max_le_abs _ _ _)).trans ?_
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
  obtain ⟨P,hP⟩ := hw.compose _ hc n (Nat.cast_nonneg n) hl
    ⟨1,fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (positive_range n t).1]
                   exact (positive_range n t).2⟩
  refine ⟨P,hP,?_⟩
  have hmono : Monotone (positive n) :=
    fun _ _ h => min_le_min (max_le_max (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))
      le_rfl) le_rfl
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [hw.rep,hP.rep] with z hz hp
  rw [Real.inner_apply,hz,hp]
  rcases le_total (w z.2) (w z.1) with h|h
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hmono h))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hmono h))

theorem forcing (hw : Lift κ w Z) (hf : Integrable f μ) (hg : Integrable g μ) (n : ℕ) :
    dual μ f (positive n ∘ w) - dual μ g (positive n ∘ w) ≤ gap μ f g := by
  obtain ⟨P,hP,_⟩ := positive_test hw n
  rw [hP.subtract hf hg]
  refine integral_mono (hP.pair (hf.sub hg)) (SignTest.integrable_plus (hf.sub hg)) ?_
  intro x
  rcases le_total 0 ((f-g) x) with h|h
  · exact (mul_le_of_le_one_right h (positive_range n (w x)).2).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonpos_of_nonneg h (positive_range n (w x)).1).trans (le_max_right _ _)

theorem gap_test (hm : 0 < m) (hw : Lift κ (trace m u v) Z)
    (hu : Integrable u μ) (hv : Integrable v μ) {C : ℝ}
    (bound : ∀ n P, Test κ (positive n ∘ trace m u v) P → 0 ≤ ⟪Z,P⟫ →
      dual μ u (positive n ∘ trace m u v) - dual μ v (positive n ∘ trace m u v) ≤ C) :
    gap μ u v ≤ C := by
  let ψ := fun n => positive n ∘ trace m u v
  have hi (n : ℕ) : Integrable (fun x => (u-v) x * ψ n x) μ := by
    obtain ⟨P,hP,_⟩ := positive_test hw n
    exact hP.pair (hu.sub hv)
  have ht : Tendsto (fun n => dual μ (u-v) (ψ n)) atTop (𝓝 (gap μ u v)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖(u-v) x‖)
      (fun n => (hi n).aestronglyMeasurable) (hu.sub hv).norm
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [norm_mul,Real.norm_eq_abs (ψ n x),abs_of_nonneg (show 0 ≤ ψ n x from (positive_range _ _).1)]
      exact mul_le_of_le_one_right (norm_nonneg _) (positive_range _ _).2
    · have he : 0 < trace m u v x ↔ 0 < (u-v) x := by
        rw [trace,Pi.sub_apply,sub_pos,sub_pos,(pressure_strict hm).lt_iff_lt]
      apply tendsto_const_nhds.congr'
      by_cases h : 0 < trace m u v x
      · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
          (eventually_ge_atTop (1 / trace m u v x))] with n hn
        change max ((u-v) x) 0 = (u-v) x * positive n (trace m u v x)
        rw [positive,min_eq_right (((div_le_iff₀ h).mp hn).trans (le_max_left _ _)),
          mul_one,max_eq_left (he.mp h).le]
      · filter_upwards with n
        change max ((u-v) x) 0 = (u-v) x * positive n (trace m u v x)
        rw [positive,max_eq_right (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
          (le_of_not_gt h)),min_eq_left zero_le_one,mul_zero,max_eq_right (le_of_not_gt (mt he.mpr h))]
  apply le_of_tendsto ht
  filter_upwards with n
  obtain ⟨P,hP,hz⟩ := positive_test hw n
  exact (hP.subtract hu hv).symm.trans_le (bound n P hP hz)

def clip (n : ℕ) (r : ℝ) := min (max r (-n:ℝ)) (n:ℝ)

theorem clip_diff (n : ℕ) (r s : ℝ) : |clip n r - clip n s| ≤ |r-s| :=
  (min_bound _ _ _).trans (abs_max_sub_max_le_abs _ _ _)

theorem clip_same (n : ℕ) {r : ℝ} (h : |r| ≤ n) : clip n r = r := by
  rw [clip,max_eq_left (abs_le.mp h).1,min_eq_left (abs_le.mp h).2]

theorem clip_test (hw : Lift κ w Z) (n : ℕ) : ∃ P, Test κ (clip n ∘ w) P := by
  have hc : Continuous (clip n) := (continuous_id.max continuous_const).min continuous_const
  refine hw.compose _ hc 1 zero_le_one (fun r s => by simpa only [one_mul] using clip_diff n r s) ⟨(n:ℝ),fun r => ?_⟩
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_min (le_max_right _ _) (neg_le_self (Nat.cast_nonneg n)),min_le_right _ _⟩

theorem clip_limit (hw : Lift κ w Z) (P : Energy κ)
    {A : ℕ → Energy κ} (hA : ∀ n, Test κ (clip n ∘ w) (A n)) :
    Tendsto (fun n => ⟪P,A n⟫) atTop (𝓝 ⟪P,Z⟫) := by
  simp only [L2.inner_def]
  refine tendsto_integral_of_dominated_convergence (fun z => ‖⟪P z,Z z⟫‖)
    (fun n => (L2.integrable_inner P (A n)).aestronglyMeasurable)
    (L2.integrable_inner (𝕜 := ℝ) P Z).norm (fun n => ?_) ?_
  · filter_upwards [hw.rep,(hA n).rep] with z hwz haz
    rw [Real.inner_apply,Real.inner_apply,norm_mul,norm_mul,haz,hwz]
    exact mul_le_mul_of_nonneg_left (clip_diff n _ _) (norm_nonneg _)
  · filter_upwards [hw.rep,ae_all_iff.mpr (fun n => (hA n).rep)] with z hz ha
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop (max |w z.1| |w z.2|))] with n hn
    rw [ha n,hz]
    simp only [inc,Function.comp_apply,clip_same n (max_le_iff.mp hn).1,
      clip_same n (max_le_iff.mp hn).2]

/-- Recover the monotonicity inequality from bounded tests alone.
The limiting pressure is used only in the energy inner product. -/
theorem Balance.monotone (h : Balance μ κ u v P) (hm : 0 < m)
    (hu : Integrable u μ) (hv : Integrable v μ)
    (hg : Power κ m u G) (hf : Power κ m v F) : ⟪P,G-F⟫ ≤ 0 := by
  have hw := hg.sub hf
  choose A hA using clip_test hw
  apply le_of_tendsto (clip_limit hw P hA)
  filter_upwards with n
  apply neg_nonneg.mp
  rw [← h _ _ (hA n),(hA n).subtract hu hv]
  apply integral_nonneg
  intro x
  have hp : Monotone (clip n) := fun _ _ h => min_le_min (max_le_max h le_rfl) le_rfl
  have hz : clip n 0 = 0 := clip_same n (by simpa only [abs_zero] using Nat.cast_nonneg (α := ℝ) n)
  rcases le_total (v x) (u x) with he|he
  · exact mul_nonneg (sub_nonneg.mpr he) (hz.symm.trans_le
      (hp (sub_nonneg.mpr ((pressure_strict hm).monotone he))))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr he)
      ((hp (sub_nonpos.mpr ((pressure_strict hm).monotone he))).trans_eq hz)

theorem Balance.chain (hu : Balance μ κ u v P) (hv : Balance μ κ v w Q) :
    Balance μ κ u w (P+Q) := by
  intro p Z h
  rw [inner_add_left]
  linarith only [hu p Z h,hv p Z h]

theorem Balance.reverse (hu : Balance μ κ u v P) : Balance μ κ v u (-P) := by
  intro p Z h
  rw [inner_neg_left]
  linarith only [hu p Z h]

theorem Balance.zero (μ : Measure X) (κ : Measure (X × X)) (u : X → ℝ) :
    Balance μ κ u u 0 := by
  intro p Z _
  simp

structure Step (μ : Measure X) (κ : Measure (X × X)) (m h : ℝ)
    (u f : X → ℝ) (G : Energy κ) : Prop where
  finite : Integrable u μ
  power : Power κ m u G
  equation : Balance μ κ u f (h • G)

theorem Step.gap {h : ℝ} (hu : Step μ κ m h u f G) (hv : Step μ κ m h v g F)
    (hm : 0 < m) (hh : 0 < h) (hf : Integrable f μ) (hg : Integrable g μ) :
    OrderGap.gap μ u v ≤ OrderGap.gap μ f g := by
  have hw := hu.power.sub hv.power
  refine gap_test hm hw hu.finite hv.finite ?_
  intro n Z hZ hz
  have h₁ := hu.equation _ _ hZ
  have h₂ := hv.equation _ _ hZ
  rw [real_inner_smul_left] at h₁ h₂
  rw [inner_sub_left] at hz
  linarith only [h₁,h₂,forcing hw hf hg n,mul_nonneg hh.le hz]

end NonLocalLib.Application.E5Tests

/-!
# E5 · Contraction for weak energy trajectories on positive strips

De Pablo, Quirós, Rodríguez and Vázquez, Theorem 2.5 and (2.8),
PDF p. 7, §6.2 on p. 27. Conditional version in the jump form
of (1.3), with the weak increment equation for bounded energy
tests and the existence of each elliptic step (3.1) on a class
containing almost all positive-time slices.

Only the two stationary equations are used for the mesh comparison.
Neither a comparison principle for the resolvent nor convergence of
the Euler approximations is assumed. The error in pairing a trajectory
at a mesh point with a fixed test is at most the test energy norm times
the square root of twice the mesh size times the strip energy.

The initial time is treated by L¹ continuity. No finite energy at
time zero, bounded solution, strong time derivative or admissibility
of an unbounded pressure against the boundary data is needed here.
-/

namespace NonLocalLib.Application.E5Evolution
open MeasureTheory Filter Set NonLocalLib.Kernel OrderGap E5Tests
open scoped RealInnerProductSpace Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {D : (X → ℝ) → Prop} {m a b s t h : ℝ}
    {u v : ℝ → X → ℝ} {f g : X → ℝ} {G F : ℝ → Energy κ} {P Q W : Energy κ}

/-- No monotonicity or comparison estimate is included in the
stationary solvability assumption. -/
def Solvable (μ : Measure X) (κ : Measure (X × X)) (m : ℝ) (D : (X → ℝ) → Prop) :=
  ∀ f, D f → ∀ h : ℝ, 0 < h → ∃ v Z, D v ∧ Step μ κ m h v f Z

def Slice (κ : Measure (X × X)) (m : ℝ) (D : (X → ℝ) → Prop)
    (u : ℝ → X → ℝ) (G : ℝ → Energy κ) (t : ℝ) :=
  D (u t) ∧ Power κ m (u t) (G t)

structure Solution (μ : Measure X) (κ : Measure (X × X)) (m : ℝ)
    (D : (X → ℝ) → Prop) (u : ℝ → X → ℝ) (G : ℝ → Energy κ) : Prop where
  finite : ∀ a, 0 ≤ a → Integrable (u a) μ
  continuous : ∀ a, 0 ≤ a → Tendsto (fun s => distance μ (u s) (u a)) (𝓝[>] a) (𝓝 0)
  flux : ∀ s t, 0 < s → s ≤ t → IntegrableOn G (Ioc s t)
  square : ∀ s t, 0 < s → s ≤ t → IntegrableOn (fun r => ‖G r‖^2) (Ioc s t)
  power : ∀ s t, 0 < s → s < t →
    ∀ᵐ r ∂volume.restrict (Ioc s t), Slice κ m D u G r
  equation : ∀ s t, 0 < s → s < t → Balance μ κ (u t) (u s) (∫ r in Ioc s t, G r)

def cost (G : ℝ → Energy κ) (a b : ℝ) := ∫ r in Ioc a b, ‖G r‖^2

structure Error (μ : Measure X) (κ : Measure (X × X)) (D : (X → ℝ) → Prop)
    (u : ℝ → X → ℝ) (G : ℝ → Energy κ)
    (a s h : ℝ) (f : X → ℝ) (P : Energy κ) : Prop where
  domain : D f
  finite : Integrable f μ
  equation : Balance μ κ (u s) f P
  bound : ‖P‖^2 ≤ 2*h*cost G a s

theorem Solution.start (hu : Solution μ κ m D u G) (ha : 0 < a) (hd : D (u a)) (h : ℝ) :
    Error μ κ D u G a a h (u a) 0 := by
  refine ⟨hd,hu.finite a ha.le,Balance.zero _ _ _,?_⟩
  simp [cost]

/-- Compare one implicit step to the weak trajectory. The monotone
pairing is with the new discrete pressure throughout the interval. -/
theorem Solution.advance (hu : Solution μ κ m D u G) (hm : 0 < m)
    (ha : 0 < a) (hs : a ≤ s) (ht : s < t)
    (old : Error μ κ D u G a s (t-s) f P) (hd : D g)
    (step : Step μ κ m (t-s) g f W) :
    ∃ R, Error μ κ D u G a t (t-s) g R := by
  have hs' := ha.trans_le hs
  have pair (r : ℝ) (hr : s < r) : Balance μ κ (u r) g
      (P + (∫ z in Ioc s r, G z) - (t-s) • W) := by
    rw [add_comm P,sub_eq_add_neg]
    exact ((hu.equation s r hs' hr).chain old.equation).chain step.equation.reverse
  have budget := E5Intervals.budget (hu.flux s t hs' ht.le)
    (hu.square s t hs' ht.le) ht.le P W
  have mon : ∀ᵐ r ∂volume.restrict (Ioc s t),
      ⟪P + (∫ z in Ioc s r, G z) - (t-s) • W, G r - W⟫ ≤ 0 := by
    filter_upwards [hu.power s t hs' ht,ae_restrict_mem measurableSet_Ioc] with r h₁ h₂
    exact (pair r h₂.1).monotone hm (hu.finite r (hs'.trans h₂.1).le) step.finite
      h₁.2 step.power
  refine ⟨_,hd,step.finite,pair t ht,(budget mon).trans ?_⟩
  have sum : cost G a s + cost G s t = cost G a t :=
    E5Intervals.split hs ht.le (hu.square a s ha hs) (hu.square s t hs' ht.le)
  rw [← sum,mul_add]
  exact add_le_add old.bound le_rfl

theorem Solution.mesh (hu : Solution μ κ m D u G) (hv : Solution μ κ m D v F)
    (solve : Solvable μ κ m D) (hm : 0 < m)
    (ha : 0 < a) (du : D (u a)) (dv : D (v a)) (hh : 0 < h) (n : ℕ) :
    ∃ f g P Q, Error μ κ D u G a (a + n*h) h f P ∧
      Error μ κ D v F a (a + n*h) h g Q ∧ gap μ f g ≤ gap μ (u a) (v a) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact ⟨_,_,_,_,hu.start ha du h,hv.start ha dv h,le_rfl⟩
  | succ n ih =>
    obtain ⟨f,g,P,Q,hu',hv',he⟩ := ih
    obtain ⟨f',Z,df,sf⟩ := solve f hu'.domain h hh
    obtain ⟨g',W,dg,sg⟩ := solve g hv'.domain h hh
    have hs : a ≤ a + n*h := le_add_of_nonneg_right (by positivity)
    have ht : a + n*h < a + (n.succ:ℝ)*h := by
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact lt_add_of_pos_right _ hh
    have heq : a + (n.succ:ℝ)*h - (a + n*h) = h := by rw [Nat.cast_succ]; ring
    have h₁ := hu.advance hm ha hs ht (P := P) (f := f) (g := f') (W := Z)
    have h₂ := hv.advance hm ha hs ht (P := Q) (f := g) (g := g') (W := W)
    rw [heq] at h₁ h₂
    obtain ⟨P',e₁⟩ := h₁ hu' df sf
    obtain ⟨Q',e₂⟩ := h₂ hv' dg sg
    exact ⟨f',g',P',Q',e₁,e₂,(sf.gap sg hm hh hu'.finite hv'.finite).trans he⟩

theorem Error.test (old : Error μ κ D u G a b h f P)
    {w : X → ℝ} (hw : Test κ w W) :
    |dual μ (u b) w - dual μ f w| ≤ Real.sqrt (2*h*cost G a b) * ‖W‖ := by
  rw [old.equation _ _ hw,abs_neg]
  have hp : ‖P‖ ≤ Real.sqrt (2*h*cost G a b) := by
    simpa only [Real.sqrt_sq (norm_nonneg P)] using Real.sqrt_le_sqrt old.bound
  exact (abs_real_inner_le_norm P W).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))

def meshWidth (a b : ℝ) (n : ℕ) := (b-a) * (1 / ((n:ℝ)+1))

theorem mesh_zero (a b : ℝ) :
    Tendsto (meshWidth a b) atTop (𝓝 0) := by
  unfold meshWidth
  simpa only [mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b-a)

theorem error_zero (a b C : ℝ) :
    Tendsto (fun n => Real.sqrt (2*meshWidth a b n*C)) atTop (𝓝 0) := by
  simpa only [mul_zero,zero_mul,Real.sqrt_zero] using
    (((mesh_zero a b).const_mul 2).mul_const C).sqrt

theorem Solution.slices (hu : Solution μ κ m D u G) (hv : Solution μ κ m D v F)
    (solve : Solvable μ κ m D) (hm : 0 < m) (ha : 0 < a) (hb : a < b)
    (au : Slice κ m D u G a) (av : Slice κ m D v F a)
    (bu : Slice κ m D u G b) (bv : Slice κ m D v F b) :
    gap μ (u b) (v b) ≤ gap μ (u a) (v a) := by
  have hw := bu.2.sub bv.2
  refine gap_test hm hw (hu.finite b (ha.trans hb).le) (hv.finite b (ha.trans hb).le) ?_
  intro k W hW _
  have ht := (((error_zero a b (cost G a b)).add (error_zero a b (cost F a b))).mul_const
    ‖W‖).const_add (gap μ (u a) (v a))
  rw [zero_add,zero_mul,add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards with n
  have hh : 0 < meshWidth a b n :=
    mul_pos (sub_pos.mpr hb) (one_div_pos.mpr (by positivity))
  have last : a + ((n+1:ℕ):ℝ)*meshWidth a b n = b := by
    unfold meshWidth
    rw [Nat.cast_add,Nat.cast_one]
    have h₁ : 0 < (n:ℝ)+1 := by positivity
    field_simp
    ring
  obtain ⟨f,g,P,Q,h₁,h₂,h₃⟩ := hu.mesh hv solve hm ha au.1 av.1 hh (n+1)
  rw [last] at h₁ h₂
  have h₄ := forcing hw h₁.finite h₂.finite k
  linarith only [h₃,h₄,(abs_le.mp (h₁.test hW)).2,(abs_le.mp (h₂.test hW)).1]

theorem Solution.near (hu : Solution μ κ m D u G) (hv : Solution μ κ m D v F)
    (ha : 0 ≤ a) {p : ℝ → Prop} (hp : ∀ᶠ r in 𝓝[>] a, p r) :
    ∃ r, a < r ∧ p r ∧ Slice κ m D u G r ∧ Slice κ m D v F r := by
  obtain ⟨c,hc,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hp
  obtain ⟨s,has,hsc⟩ := exists_between (show a < c from hc)
  have hn : volume (Ioc s c) ≠ 0 := by
    rw [Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hsc)).ne'
  obtain ⟨r,hr,h₁,h₂⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn
    ((hu.power s c (ha.trans_lt has) hsc).and (hv.power s c (ha.trans_lt has) hsc))
  exact ⟨r,has.trans hr.1,hs ⟨has.trans hr.1,hr.2⟩,h₁,h₂⟩

-- Auxiliary stronger test class. For the actual claim see E5TraceEvolution.
/-- Equation (2.8) for the weak pair-energy formulation with
stationary solvability on a class of regular slices. -/
theorem contraction (hu : Solution μ κ m D u G) (hv : Solution μ κ m D v F)
    (solve : Solvable μ κ m D) (hm : 0 < m) (ha : 0 ≤ a) (hb : a < b) :
    gap μ (u b) (v b) ≤ gap μ (u a) (v a) := by
  by_contra! he
  obtain ⟨C,h₁,h₂⟩ := exists_between he
  have hb' := (ha.trans_lt hb).le
  have ta := ((hu.continuous a ha).add (hv.continuous a ha)).const_add (gap μ (u a) (v a))
  have tb := ((hu.continuous b hb').add (hv.continuous b hb')).const_add C
  rw [zero_add,add_zero] at ta tb
  obtain ⟨s,has,⟨hs,hs'⟩,su,sv⟩ := hu.near hv ha
    ((ta.eventually (gt_mem_nhds h₁)).and (Ioo_mem_nhdsGT hb))
  obtain ⟨t,hbt,ht,tu,tv⟩ := hu.near hv hb' (tb.eventually (gt_mem_nhds h₂))
  have hs₀ := ha.trans_lt has
  have ht₀ := hb'.trans_lt hbt
  have h₃ := hu.slices hv solve hm hs₀ (hs'.2.trans hbt) su sv tu tv
  have h₄ := perturb (hu.finite s hs₀.le) (hv.finite s hs₀.le)
    (hu.finite a ha) (hv.finite a ha)
  have h₅ := perturb (hu.finite b hb') (hv.finite b hb')
    (hu.finite t ht₀.le) (hv.finite t ht₀.le)
  rw [symmetric μ (u b),symmetric μ (v b)] at h₅
  linarith only [h₃,h₄,h₅,hs,ht]

#print axioms contraction

end NonLocalLib.Application.E5Evolution
