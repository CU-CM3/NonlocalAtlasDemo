module

public import NonLocalLib.Application.H6Tail
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

@[expose] public section
noncomputable section

/-!
# H6 · the semigroup generator

The generator is the right derivative at zero. Its closed graph is
recognized by the family of real resolvent identities. In particular,
integrable graph-valued pairs remain in the graph after averaging.
-/

namespace NonLocalLib.Application.H6Generator
open MeasureTheory Set Real Filter Topology NonLocalLib.Application.H6Laplace NonLocalLib.Application.H6Memory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ → E →L[ℝ] E} {x y : E} {a r : ℝ}

def orbit (T : ℝ → E →L[ℝ] E) (x : E) (r : ℝ) := T r x

/-- The values at negative times can be extended constantly by the identity. -/
structure Action (T : ℝ → E →L[ℝ] E) : Prop where
  start : ∀ x, T 0 x = x
  add : ∀ r ≥ 0, ∀ t ≥ 0, ∀ x, T (r+t) x = T r (T t x)
  strong : ∀ x, Continuous (orbit T x)
  bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ‖T t‖ ≤ M

def graph (T : ℝ → E →L[ℝ] E) (x y : E) :=
  HasDerivWithinAt (orbit T x) y (Ici 0) 0

namespace Action

variable (h : Action T)
include h

omit [CompleteSpace E] in
theorem curve (x : E) : Curve (orbit T x) := by
  obtain ⟨M,hM,hb⟩ := h.bounded
  exact ⟨h.strong x,M*‖x‖,by positivity,fun t =>
    ((T t).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _))⟩

omit [CompleteSpace E] in
theorem commutes (hxy : graph T x y) (hr : 0 ≤ r) :
    graph T (T r x) (T r y) := by
  have H := (T r).hasFDerivAt.comp_hasDerivWithinAt 0 hxy
  refine H.congr_of_eventuallyEq_of_mem ?_ (show (0:ℝ) ∈ Ici 0 from le_rfl)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change T t (T r x) = T r (T t x)
  rw [← h.add r hr t ht, ← h.add t ht r hr, add_comm]

omit [CompleteSpace E] in
theorem right (hxy : graph T x y) (hr : 0 ≤ r) :
    HasDerivWithinAt (orbit T x) (T r y) (Ioi r) r := by
  have H : HasDerivWithinAt (orbit T (T r x)) (T r y) (Ici 0) 0 :=
    h.commutes hxy hr
  have hm : MapsTo (fun t => t-r) (Ici r) (Ici 0) :=
    fun _ ht => sub_nonneg.mpr ht
  have ht := H.scomp_of_eq r ((hasDerivAt_id' r).sub_const r).hasDerivWithinAt hm (sub_self r).symm
  rw [one_smul] at ht
  refine HasDerivWithinAt.mono
    (ht.congr_of_eventuallyEq_of_mem ?_ (show r ∈ Ici r from le_rfl)) Ioi_subset_Ici_self
  filter_upwards [self_mem_nhdsWithin] with t ht
  change T t x = T (t-r) (T r x)
  rw [← h.add _ (sub_nonneg.mpr ht) _ hr,sub_add_cancel]

theorem primitive (hxy : graph T x y) (hr : 0 ≤ r) :
    prim (orbit T y) r = orbit T x r - x := by
  have H := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hr (h.strong x).continuousOn
    (f' := orbit T y) (fun t ht => h.right hxy ht.1.le) ((h.strong y).intervalIntegrable _ _)
  rw [show orbit T x 0 = x from h.start _] at H
  exact H

theorem identity : graph T x y ↔
    ∀ a > 0, lap a (orbit T y) = a • lap a (orbit T x) - x := by
  have hx := (h.curve x).good
  have hy := (h.curve y).good
  have hc := (curve_const x).good
  constructor
  · intro hg a ha
    have h₀ : lap a (prim (orbit T y)) = lap a (fun t => orbit T x t - x) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      rw [weighted,weighted,h.primitive hg (le_of_lt ht)]
    rw [lap_prim hy ha, lap_sub ha hx hc, lap_const ha] at h₀
    have H := congrArg (fun z : E => a • z) h₀
    rwa [smul_sub,smul_smul,smul_smul,mul_one_div,div_self ha.ne',one_smul,one_smul] at H
  intro hg
  have he (t : ℝ) (ht : 0 ≤ t) : orbit T x t - x = prim (orbit T y) t := by
    rcases ht.eq_or_lt with h₀|h₀
    · subst t
      simp [orbit,h.start,prim]
    refine unique (hx.sub hc) (good_prim hy) ((h.strong x).sub continuous_const)
      (prim_cont (h.strong y)) (fun a ha => ?_) h₀
    rw [lap_sub ha hx hc,lap_const ha,lap_prim hy ha,hg _ ha,smul_sub,
      smul_smul,div_mul_cancel₀ _ ha.ne',one_smul]
  have H := (prim_deriv (h.strong y) 0).add_const x
  rw [show orbit T y 0 = y from h.start _] at H
  refine H.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (show (0:ℝ) ∈ Ici 0 from le_rfl)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (sub_eq_iff_eq_add.mp (he t ht))

omit [CompleteSpace E] in
theorem resolvent (ha : 0 < a) :
    ∃ R : E →L[ℝ] E, ∀ x, R x = lap a (orbit T x) := by
  let R : E →ₗ[ℝ] E := {
    toFun := fun x => lap a (orbit T x)
    map_add' := by
      intro x y
      unfold lap
      rw [← integral_add ((h.curve x).good a ha) ((h.curve y).good a ha)]
      simp [weighted,orbit,smul_add]
    map_smul' := by
      intro c x
      change lap a (orbit T (c • x)) = c • lap a (orbit T x)
      unfold lap
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards with t
      rw [weighted,weighted,orbit,orbit,map_smul,smul_comm] }
  obtain ⟨M,hM,hb⟩ := h.bounded
  have hR (x : E) : ‖R x‖ ≤ (1/a*M) * ‖x‖ := by
    have hi := (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).mul_const (M*‖x‖)
    refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
    · filter_upwards with t
      rw [weighted, norm_smul,Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (((T t).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _))) (exp_pos _).le
    rw [integral_mul_const,integral_exp_mul_Ioi (neg_neg_of_pos ha),mul_zero,exp_zero]
    ring
  exact ⟨R.mkContinuous _ hR,fun _ => rfl⟩

theorem average {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → E}
    (hx : Integrable X P) (hy : Integrable Y P) (hg : ∀ᵐ ω ∂P, graph T (X ω) (Y ω)) :
    graph T (∫ ω, X ω ∂P) (∫ ω, Y ω ∂P) := by
  rw [h.identity]
  intro a ha
  obtain ⟨R,hR⟩ := h.resolvent ha
  rw [← hR, ← hR, ← R.integral_comp_comm hy,← R.integral_comp_comm hx,
    ← integral_smul, ← integral_sub (show Integrable (fun ω => a • R (X ω)) P from
      (R.integrable_comp hx).smul a) hx]
  refine integral_congr_ae ?_
  filter_upwards [hg] with ω hω
  rw [hR,hR]
  exact h.identity.mp hω a ha

theorem weighted_graph {u v : ℝ → E} (hu : Good u) (hv : Good v)
    (hg : ∀ t ≥ 0, graph T (u t) (v t)) (ha : 0 < a) :
    graph T (lap a u) (lap a v) := by
  refine h.average (hu a ha) (hv a ha) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  unfold weighted graph
  have H : HasDerivWithinAt (orbit T (u t)) (v t) (Ici 0) 0 := hg _ (le_of_lt ht)
  have he : orbit T (exp (-a*t) • u t) = exp (-a*t) • orbit T (u t) := by
    ext r
    exact map_smul _ _ _
  rw [he]
  exact H.const_smul _

end Action

#print axioms Action.identity
#print axioms Action.average

end NonLocalLib.Application.H6Generator
