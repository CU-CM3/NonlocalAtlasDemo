module

public import NonLocalLib.Application.T2Backward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# T2 · Positive-part and L¹ contraction

Theorem 2.3, arXiv:1611.08726v1, (2.11). The repaired domain is the
strong solution class defined in T2Backward. No weak contraction
inequality is assumed. In particular the result is not a uniqueness
claim for arbitrary distributional or entropy solutions.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.T2.Flow
open MeasureTheory Set Filter Topology Function Entropy

variable {μ : Measure ℝ} [SFinite μ] {g : ℝ → ℝ → ℝ} {L T a b s t : ℝ}
  {U V : Field} {u v : ℝ → ℝ}

lemma scalar_bound (i j k l A B D : ℝ) :
    max (i-j) 0 + D * ((if j < i then 1 else 0) * (A-B)) ≤
      max (k-l) 0 + (|(k-i) - D*A| + |(l-j) - D*B|) := by
  split
  next r =>
    rw [max_eq_left (sub_nonneg.mpr r.le), one_mul]
    linarith [le_max_left (k-l) (0:ℝ), neg_le_abs (k-i-D*A), le_abs_self (l-j-D*B)]
  next r =>
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt r)), zero_mul, mul_zero, add_zero]
    exact add_nonneg (le_max_right _ _) (add_nonneg (abs_nonneg _) (abs_nonneg _))

lemma one_step (f : Flux g L) (p : Solution μ g T a U) (q : Solution μ g T b V)
    (ab : a ≤ b) (ht : t ∈ Ioc 0 T) (hs : s ∈ Icc 0 t) :
    cost U V t ≤ cost U V s +
      ((∫ x, |defect μ g U s t x|) + ∫ x, |defect μ g V s t x|) := by
  have ts : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
  have ss : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  let H := fun x => test (U t) (V t) x * (rate μ g (U t) x - rate μ g (V t) x)
  have ha : Integrable (rate μ g (U t)) :=
    (show Integrable (uncurry (jump g (U t))) (μ.prod volume) from p.joint t ht).integral_prod_right
  have hb : Integrable (rate μ g (V t)) :=
    (show Integrable (uncurry (jump g (V t))) (μ.prod volume) from q.joint t ht).integral_prod_right
  have hH : Integrable H :=
    (ha.sub hb).bdd_mul (test_meas (p.space _ ts) (q.space _ ts)).aestronglyMeasurable
      (Eventually.of_forall (test_bound _ _))
  have hH0 : 0 ≤ ∫ x, H x :=
    spatial f (p.space _ ts) (q.space _ ts) ab (p.joint t ht) (q.joint t ht)
  have et := pos_int (p.space _ ts) (q.space _ ts) ab
  have es := pos_int (p.space _ ss) (q.space _ ss) ab
  have du := (back_error p ss ht).abs
  have dv := (back_error q ss ht).abs
  apply le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hs.2) hH0))
  unfold cost
  rw [← integral_const_mul, ← integral_add et (hH.const_mul _),
    ← integral_add du dv, ← integral_add es (show Integrable (fun x => |defect μ g U s t x| + |defect μ g V s t x|) from du.add dv)]
  exact integral_mono (et.add (hH.const_mul _)) (es.add (du.add dv)) fun _ =>
    scalar_bound _ _ _ _ _ _ _

theorem positive_part (f : Flux g L) (p : Solution μ g T a U) (q : Solution μ g T b V)
    (ab : a ≤ b) (ht : t ∈ Icc 0 T) : cost U V t ≤ cost U V 0 := by
  apply backwards ht.1 ((cost_continuous p q ab).mono (Icc_subset_Icc_right ht.2))
  intro r hr ε he
  have rt : r ∈ Ioc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
  have h := (p.equation r rt).add (q.equation r rt)
  rw [zero_add] at h
  filter_upwards [Icc_mem_nhdsLT hr.1, self_mem_nhdsWithin, (tendsto_order.mp h).2 ε he]
    with z hz zr near
  rw [← add_div] at near
  exact (one_step f p q ab rt hz).trans (add_le_add_right
    ((div_lt_iff₀ (sub_pos.mpr (show z < r from zr))).mp near).le _)

lemma symmetric_cost (p : Slice (U t) 0) (q : Slice (V t) 0) :
    error U V t = cost U V t + cost V U t := by
  unfold error cost
  rw [← integral_add (pos_int p q le_rfl) (pos_int q p le_rfl)]
  apply integral_congr_ae
  filter_upwards with x
  unfold excess
  rcases le_total (U t x) (V t x) with e|e
  · rw [abs_of_nonpos (sub_nonpos.mpr e), max_eq_right (sub_nonpos.mpr e),
      max_eq_left (sub_nonneg.mpr e)]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr e), max_eq_right (sub_nonpos.mpr e),
      max_eq_left (sub_nonneg.mpr e), add_zero]

-- claim: T2-result-2@2
/-- The L¹ distance of two strong trajectories of the same pair-interaction
law cannot increase. Equal initial data determine all subsequent slices
up to null sets, without a finite mass assumption on the rate measure. -/
theorem strong_contraction (f : Flux g L) (p : Solution μ g T 0 U)
    (q : Solution μ g T 0 V) (ht : t ∈ Icc 0 T) :
    error U V t ≤ error U V 0 ∧ (U 0 =ᵐ[volume] V 0 → U t =ᵐ[volume] V t) := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have main : error U V t ≤ error U V 0 := by
    rw [symmetric_cost (p.space _ ht) (q.space _ ht), symmetric_cost (p.space _ h0) (q.space _ h0)]
    exact add_le_add (positive_part f p q le_rfl ht) (positive_part f q p le_rfl ht)
  have ui : ∀ s ∈ Icc 0 T, Integrable (U s) := fun s hs => by simpa using (p.space s hs).tail
  have vi : ∀ s ∈ Icc 0 T, Integrable (V s) := fun s hs => by simpa using (q.space s hs).tail
  refine ⟨main, fun eq => (zero_error (ui _ ht) (vi _ ht)).mp ?_⟩
  rw [(zero_error (ui _ h0) (vi _ h0)).mpr eq] at main
  exact le_antisymm main (integral_nonneg fun _ => abs_nonneg _)

#print axioms strong_contraction
end NonLocalLib.Application.T2.Flow
