module

public import NonLocalLib.Application.N3EnergyVariation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · A decreasing comparison on the open interval

Tao, Tian and Du (2017), Lemma 3.7, pp. 289–290.
A continuous function can have its largest value at the
free endpoint 0. To avoid evaluating the equation there, we
compare the running supremum with the original operator at an
interior maximizer on each right tail.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1


variable {a δ x y q B : ℝ} {m w : ℝ → ℝ} {k : ℝ → ℝ≥0}

structure Envelope (a : ℝ) (w m : ℝ → ℝ) : Prop where
  anti : Antitone m
  above : ∀ x ∈ Ioc 0 a, w x ≤ m x
  attained : ∀ x ∈ Ioc 0 a, ∃ q ∈ Icc x a, w q = m x

theorem envelope_exists (ha : 0 < a) (hc : ContinuousOn w (Icc 0 a)) :
    ∃ m B, Envelope a w m ∧ Decreasing m B := by
  let left (x : ℝ) := min a (max 0 x)
  have sub (x : ℝ) : Icc (left x) a ⊆ Icc 0 a :=
    Icc_subset_Icc (le_min ha.le (le_max_left _ _)) le_rfl
  have pick (x : ℝ) : ∃ q ∈ Icc (left x) a, IsMaxOn w (Icc (left x) a) q :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (min_le_left _ _)) (hc.mono (sub x))
  choose point mem top using pick
  let m := fun x => w (point x)
  have hl (x : ℝ) (hx : x ∈ Ioc 0 a) : left x = x := by
    unfold left
    rw [max_eq_right hx.1.le,min_eq_right hx.2]
  have anti : Antitone m := by
    intro x y hxy
    exact top x (show point y ∈ Icc (left x) a from
      ⟨le_trans (min_le_min le_rfl (max_le_max le_rfl hxy)) (mem y).1, (mem y).2⟩)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨m,B,⟨anti,?_,?_⟩,anti,?_⟩
  · intro x hx
    exact top x (show x ∈ Icc (left x) a from ⟨(hl x hx).le, hx.2⟩)
  · intro x hx
    exact ⟨point x, by simpa only [hl x hx] using mem x,rfl⟩
  · intro x
    exact (Real.norm_eq_abs _).symm.le.trans (hB _ (sub x (mem x)))

theorem apex (hd : 0 < δ) (hc : ContinuousOn w (Icc 0 (1+δ)))
    (hx : x ∈ J) (hb : ∀ y ∈ Icc 1 (1+δ), w y < w x) :
    ∃ a ∈ J, ∀ y ∈ Icc a (1+δ), w y ≤ w a := by
  have h : x ∈ Icc x (1+δ) := ⟨le_rfl,hx.2.le.trans (le_add_of_nonneg_right hd.le)⟩
  obtain ⟨a,ha,m⟩ := isCompact_Icc.exists_isMaxOn ⟨x,h⟩
    (hc.mono (Icc_subset_Icc hx.1.le le_rfl))
  refine ⟨a,⟨hx.1.trans_le ha.1,?_⟩,fun _ hy => m ⟨ha.1.trans hy.1,hy.2⟩⟩
  exact lt_of_not_ge (fun he => (hb a ⟨he,ha.2⟩).not_ge (m h))

theorem Envelope.plateau (hm : Envelope a w m) (hx : x ∈ Ioc 0 a)
    (hq : q ∈ Icc x a) (he : w q = m x) {y : ℝ} (hy : y ∈ Icc x q) :
    m y = m x := by
  refine le_antisymm (hm.anti hy.1) ?_
  exact he.ge.trans ((hm.above q ⟨hx.1.trans_le hq.1,hq.2⟩).trans (hm.anti hy.2))

/-- The signed kernel comparison at a contact point. -/
theorem Envelope.compare (hm : Envelope a w m) (hx : x ∈ Ioc 0 a)
    (hq : q ∈ Icc x a) (he : w q = m x)
    (mono : AntitoneOn k (Ioi 0)) (hy : y ∈ Ioc 0 a) :
    2*(k |y-x| : ℝ)*(m x-m y) ≤ 2*(k |y-q| : ℝ)*(w q-w y) := by
  rw [he]
  have mid : 2*(k |y-q| : ℝ)*(m x-m y) ≤ 2*(k |y-q| : ℝ)*(m x-w y) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left (hm.above y hy) _) (by positivity)
  refine le_trans ?_ mid
  rcases lt_trichotomy y x with l | e | r
  · rw [abs_of_neg (sub_neg.mpr l),abs_of_neg (sub_neg.mpr (l.trans_le hq.1))]
    have hk : (k (-(y-q)) : ℝ) ≤ (k (-(y-x)) : ℝ) :=
      mono (by rw [mem_Ioi]; linarith) (by rw [mem_Ioi]; linarith [hq.1]) (by linarith [hq.1])
    exact mul_le_mul_of_nonpos_right (by linarith) (sub_nonpos.mpr (hm.anti l.le))
  · simp [e]
  · by_cases h : y ≤ q
    · simp [hm.plateau hx hq he (show y ∈ Icc x q from ⟨r.le,h⟩)]
    · have h' := lt_of_not_ge h
      rw [abs_of_pos (sub_pos.mpr r),abs_of_pos (sub_pos.mpr h')]
      have hk : (k (y-x) : ℝ) ≤ (k (y-q) : ℝ) :=
        mono (sub_pos.mpr h') (sub_pos.mpr r) (by linarith [hq.1])
      exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (hm.anti r.le))

#print axioms Envelope.compare

end NonLocalLib.Application.N3.Mixed
