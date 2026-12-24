module

public import NonLocalLib.Application.F4
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set Metric Module NonLocalLib.Kernel.Pucci
open scoped RealInnerProductSpace NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.F4

variable {E : Type*} [NormedAddCommGroup E]

section Harnack

variable [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

-- claim: F4-t11-1@1
/-- Theorem 11.1, pp. 32-35, normalized barrier argument for continuous
solutions. Construct a contact point for the optimal power barrier.
The global level estimate and a lower superlevel-density bound at contact
force a universal Harnack bound by cancellation of the dimension power.
The lower density estimate from the extremal inequalities is an input. -/
theorem contactHarnack [Nontrivial E] (u : E → ℝ) (hu : Continuous u)
    {ε c C : ℝ} (hε : 0 < ε) (hc : 0 < c) (hC : 0 < C)
    (ht : ∀ t, 0 < t → tail u 1 t ≤ C * t^(-ε))
    (hd : ∀ x ∈ ball (0:E) 1, 0 < u x →
      (∀ y ∈ ball (0:E) 1, u y * (1-‖y‖)^((finrank ℝ E:ℝ)/ε) ≤
        u x * (1-‖x‖)^((finrank ℝ E:ℝ)/ε)) →
      c * (1-‖x‖)^(finrank ℝ E) ≤ tail u 1 (u x / 2))
    {z : E} (hz : z ∈ ball (0:E) (1/2)) :
    u z ≤ 2 * (C/c)^ε⁻¹ * 2^((finrank ℝ E:ℝ)/ε) := by
  by_cases hpos : 0 < u z
  swap
  · exact (le_of_not_gt hpos).trans (by positivity)
  let γ := (finrank ℝ E:ℝ)/ε
  have hg : 0 < γ := div_pos (by exact_mod_cast finrank_pos) hε
  let w := fun y => u y * (1-‖y‖)^γ
  have hw : Continuous w := by unfold w; fun_prop
  rw [mem_ball,dist_zero_right] at hz
  obtain ⟨x,hx,hmax⟩ := (isCompact_closedBall (0:E) 1).exists_isMaxOn
    ⟨0,mem_closedBall_self zero_le_one⟩ hw.continuousOn
  have hz' : z ∈ closedBall (0:E) 1 := by rw [mem_closedBall,dist_zero_right];linarith
  have hwz : 0 < w z := mul_pos hpos (Real.rpow_pos_of_pos (by linarith) _)
  have hwx := hwz.trans_le (hmax hz')
  rw [mem_closedBall,dist_zero_right] at hx
  have hdx : 0 < 1-‖x‖ := by
    apply sub_pos.mpr
    exact hx.lt_of_ne fun he => by simp [w,he,Real.zero_rpow hg.ne'] at hwx
  have hux : 0 < u x :=
    pos_of_mul_pos_left hwx (Real.rpow_nonneg hdx.le γ)
  have hbx : x ∈ ball (0:E) 1 := by rw [mem_ball,dist_zero_right];linarith
  have hb := hd x hbx hux (fun _ hy => hmax (ball_subset_closedBall hy))
  have hy := hb.trans (ht _ (half_pos hux))
  rw [Real.rpow_neg (half_pos hux).le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hy
  have hbound : (w x / 2)^ε ≤ C/c := by
    rw [le_div_iff₀ hc]
    unfold w
    rw [mul_div_right_comm,Real.mul_rpow (half_pos hux).le (by positivity),
      ← Real.rpow_mul hdx.le,show γ*ε = (finrank ℝ E:ℝ) by unfold γ; field_simp,
      Real.rpow_natCast]
    linarith
  have hw' : w x ≤ 2*(C/c)^ε⁻¹ := by
    have ht' := Real.rpow_le_rpow (by positivity) hbound (inv_pos.mpr hε).le
    rw [Real.rpow_rpow_inv (half_pos hwx).le hε.ne'] at ht'
    linarith
  have hg' : 1 ≤ (1-‖z‖)^γ * 2^γ := by
    rw [← Real.mul_rpow (by linarith : 0 ≤ 1-‖z‖) (by norm_num)]
    exact Real.one_le_rpow (by linarith) hg.le
  exact (le_mul_of_one_le_right hpos.le hg').trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hmax hz').trans hw') (by positivity))

#print axioms contactHarnack

end Harnack

-- claim: F4-t12-1@1
/-- Theorem 12.1, equation (12.1), pp. 35-36. At every center assume
one side of the current enclosing interval improves by the prescribed
fraction on the next quarter-ball. Construct nested barriers by induction
and pass from discrete scales to a two-point Hölder bound. The PDE
estimate ensuring the one-sided improvement is still required. -/
theorem quarterOscillation (u : E → ℝ) {B α : ℝ}
    (hB : 0 ≤ B) (ha : 0 < α) (hb : ∀ x, |u x| ≤ B)
    (hstep : ∀ x ∈ ball (0:E) (1/2), ∀ n : ℕ, ∀ lo hi : ℝ,
      hi-lo = (2*B)*(((1/4:ℝ)^n)^α) →
      (∀ y, dist x y ≤ (1/4:ℝ)^n → u y ∈ Icc lo hi) →
      (∀ y, dist x y ≤ (1/4:ℝ)^(n+1) →
        u y ≤ lo + (2*B)*(((1/4:ℝ)^(n+1))^α)) ∨
      (∀ y, dist x y ≤ (1/4:ℝ)^(n+1) →
        hi - (2*B)*(((1/4:ℝ)^(n+1))^α) ≤ u y))
    {x y : E} (hx : x ∈ ball (0:E) (1/2)) (hy : y ∈ ball (0:E) (1/2)) :
    |u x-u y| ≤ 2*B * 4^α * dist x y^α := by
  have hn (n : ℕ) : ∃ lo hi, hi-lo = 2*B * (((1/4:ℝ)^n)^α) ∧
      ∀ z, dist x z ≤ (1/4:ℝ)^n → u z ∈ Icc lo hi := by
    induction n with
    | zero =>
      refine ⟨-B,B,by simp;ring,fun z _ => abs_le.mp (hb z)⟩
    | succ n ih =>
      obtain ⟨lo,hi,h,h'⟩ := ih
      have hq : (1/4:ℝ)^(n+1) ≤ (1/4:ℝ)^n := by
        rw [pow_succ];exact mul_le_of_le_one_right (by positivity) (by norm_num)
      rcases hstep x hx n lo hi h h' with hm|hm
      · exact ⟨lo,lo + 2*B*((1/4:ℝ)^(n+1))^α,by ring,
          fun z hz => ⟨(h' z (hz.trans hq)).1,hm z hz⟩⟩
      · exact ⟨hi - 2*B*((1/4:ℝ)^(n+1))^α,hi,by ring,
          fun z hz => ⟨hm z hz,(h' z (hz.trans hq)).2⟩⟩
  by_cases he : x = y
  · simp [he,Real.zero_rpow ha.ne']
  rw [mem_ball] at hx hy
  have hdist : dist x y ≤ 1 := by linarith [dist_triangle x 0 y,dist_comm y 0]
  obtain ⟨n,hn₁,hn₂⟩ := exists_nat_pow_near_of_lt_one (dist_pos.mpr he) hdist
    (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  obtain ⟨lo,hi,h,h'⟩ := hn n
  have hx' := h' x (by rw [dist_self];positivity)
  have hy' := h' y hn₂
  have hosc : |u x-u y| ≤ hi-lo := abs_sub_le_iff.mpr
    ⟨sub_le_sub hx'.2 hy'.1,sub_le_sub hy'.2 hx'.1⟩
  rw [pow_succ] at hn₁
  apply hosc.trans
  rw [h,mul_assoc (2*B),← Real.mul_rpow (by norm_num) dist_nonneg]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) ha.le)
    (by positivity)

#print axioms quarterOscillation

-- claim: F4-t8-7@1
/-- Theorem 8.7, pp. 25-26, finite disjoint stopping cover of the contact
set K. Index the retained open cubes (those meeting K in closure) by ι.
Good encodes the diameter, gradient-image and density tests. Assume a
good scale at each point, as obtained by the annulus estimates. If a
cube had no finite good cover, choosing unresolved children would give
a nested sequence whose common contact point contradicts that scale.
The annulus estimates and their geometric transfer to cubes are inputs. -/
theorem contactCover {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set X} (hK : IsCompact K) (Q : ι → Set X)
    (root : ι) (depth : ι → ℕ) (children : ι → Set ι) (Good : ι → Prop)
    (hroot : K ⊆ closure (Q root)) (hzero : depth root = 0)
    (hmeet : ∀ i, (K ∩ closure (Q i)).Nonempty)
    (hfin : ∀ i, (children i).Finite)
    (hsub : ∀ i, ∀ j ∈ children i, Q j ⊆ Q i)
    (hdis : ∀ i, (children i).PairwiseDisjoint Q)
    (hlevel : ∀ i, ∀ j ∈ children i, depth j = depth i + 1)
    (hsplit : ∀ i, ¬ Good i → ∀ x ∈ K ∩ closure (Q i),
      ∃ j ∈ children i, x ∈ closure (Q j))
    (hscale : ∀ x ∈ K, ∃ n, ∀ i, depth i = n → x ∈ closure (Q i) → Good i) :
    ∃ L : Set ι, L.Finite ∧ L.PairwiseDisjoint Q ∧
      (∀ i ∈ L, Good i ∧ (K ∩ closure (Q i)).Nonempty) ∧
      ∀ x ∈ K, ∃ i ∈ L, x ∈ closure (Q i) := by
  classical
  let solved := fun i => ∃ L : Set ι, L.Finite ∧ L.PairwiseDisjoint Q ∧
    (∀ j ∈ L, Good j ∧ Q j ⊆ Q i) ∧ ∀ x ∈ K ∩ closure (Q i),
      ∃ j ∈ L, x ∈ closure (Q j)
  have single (i) (hi : Good i) : solved i :=
    ⟨{i},finite_singleton i,pairwiseDisjoint_singleton i Q,
      fun j hj => by rw [mem_singleton_iff] at hj; subst j; exact ⟨hi,Subset.rfl⟩,
      fun _ hx => ⟨i,mem_singleton i,hx.2⟩⟩
  have combine (i) (hi : ¬ Good i) (h : ∀ j ∈ children i, solved j) : solved i := by
    unfold solved at h
    choose! L hf hd hg hc using h
    refine ⟨⋃ j ∈ children i, L j,(hfin i).biUnion hf,?_,?_,?_⟩
    · intro a ha b hb hab
      obtain ⟨j,hj,hja⟩ := mem_iUnion₂.mp ha
      obtain ⟨k,hk,hkb⟩ := mem_iUnion₂.mp hb
      by_cases he : j = k
      · subst k
        exact hd j hj hja hkb hab
      · exact disjoint_of_subset (hg j hj a hja).2 (hg k hk b hkb).2 (hdis i hj hk he)
    · intro a ha
      obtain ⟨j,hj,hja⟩ := mem_iUnion₂.mp ha
      exact ⟨(hg j hj a hja).1,(hg j hj a hja).2.trans (hsub i j hj)⟩
    · intro x hx
      obtain ⟨j,hj,hxj⟩ := hsplit i hi x hx
      obtain ⟨k,hk,hxk⟩ := hc j hj x ⟨hx.1,hxj⟩
      exact ⟨k,mem_iUnion₂.mpr ⟨j,hj,hk⟩,hxk⟩
  have doneRoot : solved root := by
    by_contra hbad
    have next (i : {i // ¬ solved i}) :
        ∃ j : {j // ¬ solved j}, j.val ∈ children i.val := by
      by_contra h
      apply i.property
      apply combine i.val (fun hi => i.property (single _ hi))
      intro j hj
      by_contra h'
      exact h ⟨⟨j,h'⟩,hj⟩
    choose child hchild using next
    let a : ℕ → {i // ¬ solved i} := Nat.rec ⟨root,hbad⟩ (fun _ i => child i)
    have ht (n : ℕ) : (a (n+1)).val ∈ children (a n).val := hchild (a n)
    have hn (n : ℕ) : depth (a n).val = n := by
      induction n with
      | zero => exact hzero
      | succ n ih => rw [hlevel _ _ (ht n),ih]
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => K ∩ closure (Q (a n).val))
      (fun n => inter_subset_inter_right _ (closure_mono (hsub _ _ (ht n))))
      (fun _ => hmeet _) (hK.inter_right isClosed_closure)
      (fun _ => hK.isClosed.inter isClosed_closure)
    have hx' := mem_iInter.mp hx
    obtain ⟨n,hs⟩ := hscale x (hx' 0).1
    exact (a n).property (single _ (hs _ (hn n) (hx' n).2))
  obtain ⟨L,hf,hd,hg,hc⟩ := doneRoot
  exact ⟨L,hf,hd,fun i hi => ⟨(hg i hi).1,hmeet i⟩,fun x hx => hc x ⟨hx,hroot hx⟩⟩

#print axioms contactCover

end NonLocalLib.Application.F4
