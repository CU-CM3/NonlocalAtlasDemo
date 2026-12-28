module

public import Mathlib.Topology.Order.Cadlag
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interpolation of ordered time marks

Construct a global increasing time change fixing zero and matching
finite lists of marks. The resulting order isomorphism is automatically
a homeomorphism.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Skorokhod

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [MetricSpace E] {x y : ℝ → E} {s t : ℕ → ℝ}
    {n : ℕ} {a b c d h T ε δ : ℝ}

def bend (a b c u : ℝ) := if u ≤ a then u else a + (u-a)*(c-a)/(b-a)

theorem bend_above (hab : a < b) (hac : a < c) {u : ℝ} (hu : a < u) :
    a < bend a b c u := by
  rw [bend,ite_eq_right hu.not_ge]
  exact lt_add_of_pos_right _ (div_pos (mul_pos (sub_pos.mpr hu) (sub_pos.mpr hac)) (sub_pos.mpr hab))

theorem bend_cancel (hab : a < b) (hac : a < c) (u : ℝ) :
    bend a c b (bend a b c u) = u := by
  rcases le_or_gt u a with hu|hu
  · simp [bend,hu]
  have h := bend_above hab hac hu
  rw [bend,ite_eq_right h.not_ge,bend,ite_eq_right hu.not_ge,add_sub_cancel_left]
  have hb := (sub_pos.mpr hab).ne'
  have hc := (sub_pos.mpr hac).ne'
  field_simp
  ring

def stretch (hab : a < b) (hac : a < c) : ℝ ≃o ℝ :=
  { toFun := bend a b c
    invFun := bend a c b
    left_inv := bend_cancel hab hac
    right_inv := bend_cancel hac hab
    map_rel_iff' := by
      have hm : StrictMono (bend a b c) := by
        intro u v huv
        by_cases hv : v ≤ a
        · simp only [bend,ite_eq_left hv,ite_eq_left (huv.le.trans hv),huv]
        have hv' := lt_of_not_ge hv
        by_cases hu : u ≤ a
        · rw [bend,ite_eq_left hu]
          exact hu.trans_lt (bend_above hab hac hv')
        simp only [bend,ite_eq_right hu,ite_eq_right hv]
        exact add_lt_add_right (div_lt_div_of_pos_right
          (mul_lt_mul_of_pos_right (sub_lt_sub_right huv _) (sub_pos.mpr hac)) (sub_pos.mpr hab)) _
      intro x y
      exact hm.le_iff_le }

theorem stretch_mark (hab : a < b) (hac : a < c) : stretch hab hac b = c := by
  change bend a b c b = c
  rw [bend,ite_eq_right hab.not_ge,mul_div_cancel_left₀ _ (sub_pos.mpr hab).ne',add_sub_cancel]

theorem interpolate (hs : s 0 = 0) (ht : t 0 = 0)
    (ps : ∀ i < n, s i < s (i+1)) (pt : ∀ i < n, t i < t (i+1)) :
    ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ ∀ i ≤ n, τ (s i) = t i := by
  induction n with
  | zero =>
    refine ⟨OrderIso.refl ℝ,rfl,?_⟩
    intro i hi
    simp [Nat.eq_zero_of_le_zero hi,hs,ht]
  | succ n ih =>
    obtain ⟨f,hf,h⟩ := ih (fun i hi => ps i (Nat.lt_succ_of_lt hi))
      (fun i hi => pt i (Nat.lt_succ_of_lt hi))
    have he : t n < f (s (n+1)) := by
      rw [← h n le_rfl]
      exact f.strictMono (ps _ (Nat.lt_succ_self n))
    have ha := pt n (Nat.lt_succ_self n)
    let g := f.trans (stretch he ha)
    have hv (i) (hi : i ≤ n+1) : g (s i) = t i := by
      rcases eq_or_lt_of_le hi with rfl|hi
      · exact stretch_mark he ha
      have hle : t i ≤ t n := by
        have aux (j) (hj : i ≤ j) (hj' : j ≤ n) : t i ≤ t j := by
          induction j, hj using Nat.le_induction with
          | base => exact le_rfl
          | succ j hj ih => exact (ih (Nat.le_of_succ_le hj')).trans (pt _ (by omega)).le
        exact aux n (Nat.le_of_lt_succ hi) le_rfl
      change bend _ _ _ (f (s i)) = t i
      rw [h i (Nat.le_of_lt_succ hi),bend,ite_eq_left hle]
    exact ⟨g,by simpa [hs,ht] using hv 0 (Nat.zero_le _),hv⟩

#print axioms interpolate

end NonLocalLib.Kernel.Skorokhod
