module

public import NonLocalLib.Application.F5LocalCompetitors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, the local trace comparison for arbitrary exterior data
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J H : Test n}

theorem PairIn.local_sign [NeZero n] (hp : PairIn s B E F) (hs : 0 < s)
    (hpq : perimeter s B E ≤ perimeter s B F) :
    s * liftMass n s * ((perimeter s B E).toReal - (perimeter s B F).toReal) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (mul_pos hs (liftWeight_mass hs)).le
    (sub_nonpos.mpr (ENNReal.toReal_mono hp.finF hpq))

/-- In the Green identity the only minimization used is the
comparison with the particular competitor F. -/
theorem Traces.local_comparison [NeZero n] (h : Traces s B E F J H) (hp : PairIn s B E F)
    (hs : 0 < s) (hm : perimeter s B E ≤ perimeter s B F) (hH : sameGradient s E F H)
    (hi : Integrable (changeAt s E J) πx) :
    0 ≤ ∫ p, changeAt s E J p ∂πx := by
  have h₁ := (h.tend_zero hp hs).congr'
    (Eventually.mono (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0) fun t ht =>
      (h.current_eq hp hs (show 0 < t from ht)).symm)
  have h₂ := (h.tend_top hp hs).congr' ((eventually_gt_atTop 0).mono
    fun t ht => (h.current_eq hp hs ht).symm)
  rw [integral_prod_symm _ hi,← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioi (0:ℝ))]
  · apply height_balance hi.integral_prod_right h₁ (hp.local_sign hs hm) h₂
      (fun a ha => (h.current_d hp hs ha).2)
    exact fun a ha => integral_mono (h.current_d hp hs ha).1 (h.slice hp hs ha)
      (hp.work_le hs ha hH J)
  intro t ht
  simp only [mem_Ioi] at ht
  simp [changeAt,ht]

#print axioms PairIn.local_sign
#print axioms Traces.local_comparison

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

/-- Only ask for finite incoming interaction inside the ball. The
two height traces in the first variation are subtracted before
taking limits on the exterior. -/
theorem local_displacement [NeZero n] (hs : 0 < s) (hk : 0 < k) (hd : 0 < δ)
    (hp : PairIn s (ball 0 1) E (competitor k δ E)) :
    ∀ᵐ x ∂vol, Tendsto (((deformed hs hk hd E).difference (lifted hs E)).val x)
      (𝓝[>] 0) (𝓝 (liftMass n s * (bit (competitor k δ E) x-bit E x))) := by
  obtain ⟨K,hK⟩ := moveR_lip hk hd n
  have ha := good_inside hp.start hp.region hp.finE
  have hu : ∀ᵐ x ∂vol, preR k δ x ∈ ball 0 1 → goodAt s E (preR k δ x) := by
    rw [ae_iff]
    refine le_antisymm (le_trans (measure_mono ?_)
      ((lipschitz_volume vol hK {y | ¬(y ∈ ball 0 1 → goodAt s E y)}).trans ?_)) bot_le
    · exact fun x hx => ⟨preR k δ x,hx,moveR_after hk hd x⟩
    rw [ae_iff.mp ha,mul_zero]
  filter_upwards [ha,hu] with x hx hy
  by_cases he : x ∈ ball (0:X) 1
  · have h₁ := (hx he).trace (z:=fun _ => x) (r:=id) (M:=0) hs hp.start
      (tendsto_id.mono_right nhdsWithin_le_nhds) (fun t ht => by simp [ht])
    have h₂ := (hy ((preR_unit hk hd x).mpr he)).trace hs hp.start
      (z:=fun t => (backward k δ (x,t)).1) (displaced_height hk hd x)
      (fun t ht => ⟨ht.trans_le (height_grows hk hd (p:=(x,t)) ht.le),displaced hk hd x ht⟩)
    rw [mul_sub]
    exact h₂.sub h₁
  have hh : bit (competitor k δ E) x = bit E x := by simp [bit,hp.agree x he]
  rw [hh,sub_self,mul_zero]
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (deformed_local hs hk hd E x he t ht).1.symm

#print axioms local_displacement

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

/-- The localized radial energy comparison used below. All traces
and costs are justified by minimality in the single unit ball. -/
theorem change_on_ball [NeZero n] (hs : 0 < s) (hs' : s < 1) (hk : 0 < k) (hd : 0 < δ)
    (he : MeasurableSet E) (hm : Minimal s (ball 0 1) E)
    (hi : Integrable (changeAt s E ((deformed hs hk hd E).difference (lifted hs E))) πx) :
    0 ≤ ∫ p, changeAt s E ((deformed hs hk hd E).difference (lifted hs E)) p ∂πx := by
  let F := competitor k δ E
  have hp := local_pair hk hd hs hs' he hm.1
  have h : Traces s (ball 0 1) E F ((deformed hs hk hd E).difference (lifted hs E))
      ((lifted hs F).difference (lifted hs E)) := by
    refine ⟨deformed_local hs hk hd E,⟨liftMass n s + liftMass n s,
      add_pos (liftWeight_mass hs) (liftWeight_mass hs),fun x t ht => ?_⟩,?_⟩
    · have h₁ := lift_le hs ht E x
      exact ⟨(abs_sub _ _).trans (add_le_add (changed_size hs hk hd E (p:=(x,t)) ht) h₁),
        (abs_sub _ _).trans (add_le_add (lift_le hs ht F x) h₁)⟩
    exact (local_displacement hs hk hd hp).and
      (hp.trace_difference hs (finite_ball hs hs' le_rfl))
  have hh : perimeter s (ball 0 1) E ≤ perimeter s (ball 0 1) F :=
    hm.2 (show F ∈ admissible (ball 0 1) E from ⟨hp.finish,hp.agree⟩)
  exact h.local_comparison hp hs hh (lift_difference hs E F) hi

#print axioms change_on_ball

end NonLocalLib.Application.F5.Reduction
