module

public import NonLocalLib.Kernel.IndependentLimits
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent increments and finite-dimensional convergence

Induct on the largest distinct observation time. Capping every coordinate at the preceding time leaves its index unchanged, even when observations repeat.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.IndependentLimits

open MeasureTheory Set Filter Topology
open scoped ENNReal
open ProbabilityTheory Real
open Finset

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W] {P : Measure Ω} {Q : Measure W}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ι : Type*} {l : Filter ι}
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {I : Type*} [Fintype I]

def Separated (I : Type*) (P : Measure Ω) (X : Ω → ℝ → E) :=
  ∀ s t : ℝ, 0 ≤ s → s < t → ∀ z : I → ℝ, (∀ i, z i ∈ Icc (0:ℝ) s) →
    IndepFun (fun ω i => X ω (z i)) (fun ω => X ω t-X ω s) P

def appendAt (a : ℝ) (z : I → ℝ) (v : (I → E) × E) (i : I) :=
  if z i = a then v.1 i + v.2 else v.1 i

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [Fintype I] in
theorem append_cont (a : ℝ) (z : I → ℝ) : Continuous (appendAt (E := E) a z) := by
  apply continuous_pi
  intro i
  by_cases hi : z i = a
  · simp only [appendAt,hi,↓reduceIte]
    fun_prop
  · simp only [appendAt,hi,↓reduceIte]
    fun_prop

omit [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [Fintype I] in
theorem append_exact {s a : ℝ} (ha : s < a) (z : I → ℝ)
    (hz : ∀ i, z i = a ∨ z i ≤ s) (X : Ω → ℝ → E) :
    appendAt a z ∘ (fun ω => (fun i => X ω (min (z i) s), X ω a - X ω s)) =
    fun ω i => X ω (z i) := by
  funext ω i
  rcases hz i with h|h
  · simp [appendAt,h,ha.le,add_sub_cancel]
  · simp [appendAt,(h.trans_lt ha).ne,h]

theorem vector {X : ι → Ω → ℝ → E} {A : W → ℝ → E}
    (hx : ∀ n, ∀ᵐ ω ∂P, X n ω 0 = 0) (ha : ∀ᵐ w ∂Q, A w 0 = 0)
    (hi : ∀ n, Separated I P (X n)) (hj : Separated I Q A)
    (h : ∀ s t : ℝ, 0 ≤ s → s < t → TendstoInDistribution
      (fun n ω => X n ω t-X n ω s) l (fun w => A w t-A w s) (fun _ => P) Q)
    (z : I → ℝ) (hz : ∀ i, 0 ≤ z i) :
    TendstoInDistribution (fun n ω i => X n ω (z i)) l (fun w i => A w (z i))
      (fun _ => P) Q := by
  suffices H : ∀ S : Finset ℝ, ∀ u : I → ℝ, (∀ i, 0 ≤ u i) →
      (∀ i, u i ∈ insert 0 S) →
      TendstoInDistribution (fun n ω i => X n ω (u i)) l (fun w i => A w (u i))
      (fun _ => P) Q from H (univ.image z) z hz (fun i => mem_insert_of_mem (mem_image_of_mem z (mem_univ i)))
  intro S
  induction S using Finset.induction_on_max with
  | empty =>
    intro u _ hu
    have hu' : ∀ i, u i = 0 := by simpa using hu
    refine (TendstoInDistribution.const_const (c := (0 : I → E))).congr ?_ ?_
    · intro n
      filter_upwards [hx n] with ω he
      funext i
      rw [hu',he,Pi.zero_apply]
    filter_upwards [ha] with w he
    funext i
    rw [hu',he,Pi.zero_apply]
  | insert a S top ih =>
    intro u hu hm
    by_cases hp : 0 < a
    · let R := insert (0:ℝ) S
      have hR : R.Nonempty := insert_nonempty _ _
      let s := R.max' hR
      have hs : 0 ≤ s := le_max' _ _ (mem_insert_self _ _)
      have hsa : s < a := by
        rcases mem_insert.mp (max'_mem R hR) with h0|h0
        · exact h0.trans_lt hp
        exact top _ h0
      have he (i) : u i = a ∨ u i ∈ R := by
        simp only [R,Finset.mem_insert] at hm ⊢
        exact or_left_comm.mp (hm i)
      have hu' (i) : u i = a ∨ u i ≤ s := (he i).imp_right fun e => le_max' _ _ e
      let v := fun i => min (u i) s
      have hv (i) : v i ∈ Icc (0:ℝ) s :=
        ⟨le_min (hu i) hs,min_le_right _ _⟩
      have hw (i) : v i ∈ R := by
        rcases he i with h'|h'
        · rw [show v i = s by simp [v,h',hsa.le]]
          exact max'_mem R hR
        · simpa only [v,min_eq_left (show u i ≤ s from le_max' _ _ h')] using h'
      have p := pair (ih v (fun i => (hv i).1) hw) (h s a hs hsa)
        (fun n => hi n s a hs hsa v hv) (hj s a hs hsa v hv)
      have f := p.continuous_comp (append_cont (E := E) a u)
      unfold v at f
      simp only [append_exact hsa u hu'] at f
      exact f
    · apply ih u hu
      intro i
      rcases mem_insert.mp (hm i) with h0|h0
      · exact mem_insert.mpr (Or.inl h0)
      rcases mem_insert.mp h0 with h1|h1
      · exact mem_insert.mpr (Or.inl (le_antisymm (h1.le.trans (le_of_not_gt hp)) (hu i)))
      exact mem_insert_of_mem h1

#print axioms vector

end NonLocalLib.Kernel.IndependentLimits
