module

public import NonLocalLib.Application.E6ContinueBarrier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Identifying a weak trajectory with the contractive evolution

The stationary comparison and the scalar barriers compare a weak
trajectory with the Euler grid started at any resolvent datum. Such
data approximate the initial state in L¹. At the matching time the
barrier tends to the chosen initial tolerance as the grid is refined.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Entropy

open E6TimePairing Density Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {σ c m r δ a b : ℝ}
    {u v y g f : Lp ℝ 1 μ} {P V Q H : Energy (jumps μ σ c)}

open E6EulerGrid

theorem initial_barrier {D : ℝ → ℝ} {t ε : ℝ}
    (hd : Continuous D) (ht : 0 ≤ t) (hε : 0 < ε) (h₀ : D 0 < ε/2) (C : ℝ) :
    ∃ A ≥ (0:ℝ), (∀ s ∈ Icc 0 t, D s ≤ ε + A*s^2) ∧
      ∀ s : ℝ, D 0 + s*C ≤ ε + A*s^2 := by
  obtain ⟨η,hη,hh⟩ := Metric.eventually_nhds_iff.mp
    ((hd.tendsto 0).eventually (gt_mem_nhds (h₀.trans (half_lt_self hε))))
  obtain ⟨b,_,hb⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hd.continuousOn
  let A := max (|D b|/η^2) (C^2/ε)
  have hp : 0 ≤ A := by unfold A; positivity
  refine ⟨A,hp,?_,?_⟩
  · intro s hs
    by_cases hx : s < η
    · have h := hh (y := s) (by rw [Real.dist_eq,sub_zero,abs_of_nonneg hs.1]; exact hx)
      exact h.le.trans (le_add_of_nonneg_right (mul_nonneg hp (sq_nonneg _)))
    have h₁ : |D b| ≤ A*η^2 :=
      (div_le_iff₀ (by positivity : 0 < η^2)).mp (le_max_left _ _)
    have h₂ : A*η^2 ≤ A*s^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le (le_of_not_gt hx) 2) hp
    exact ((hb hs).trans ((le_abs_self _).trans (h₁.trans h₂))).trans
      (le_add_of_nonneg_left hε.le)
  intro s
  have h₁ : C^2 ≤ A*ε := (div_le_iff₀ hε).mp (le_max_right _ _)
  apply le_of_mul_le_mul_right _ hε
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg s),sq_nonneg (ε-s*C),
    mul_le_mul_of_nonneg_right h₀.le hε.le,mul_nonneg hp (mul_nonneg hε.le (sq_nonneg s))]

variable {J : Resolver μ} {T : Flow (bounded μ)}
    {U : ℝ → Lp ℝ 1 μ} {G : ℝ → Energy (jumps μ σ c)} {t ε : ℝ}

theorem Input.near (h : Input μ (jumps μ σ c) m U G)
    (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c) (hm : 0 < m)
    (hT : BoundedFlow (jumps μ σ c) m J T) (ht : 0 < t) (hε : 0 < ε)
    (w : bounded μ) (hr : 0 < r) (hw : dist (U 0) (J r w).val < ε/2) :
    dist (U t) (T.evolve t.toNNReal (J r w).val) ≤ ε := by
  let C := dist (J r w).val w.val/r
  let v := J r w
  obtain ⟨A,hA,h₀,h₁⟩ := initial_barrier (h.time.dist continuous_const) ht.le hε hw C
  have grid (s : ℝ) (hs : 0 < s) (i : ℕ) :
      dist (U t) ((J s)^[i] v).val ≤ barrier ε A s i t := by
    let D := fun (j : ℕ) y => dist (U y) ((J s)^[j] v).val
    have hc' (j : ℕ) : Continuous (D j) := h.time.dist continuous_const
    have ha (x : ℝ) (hx : x ∈ Icc 0 t) : D 0 x ≤ barrier ε A s 0 x := by
      simpa only [D,barrier,v,Function.iterate_zero_apply,Nat.cast_zero,zero_mul,
        sub_zero,add_zero] using h₀ x hx
    have hb (j : ℕ) : D j 0 ≤ barrier ε A s j 0 := by
      have h₂ := E6EulerComparison.along hm hT.equation hs hr w j
      rw [dist_comm] at h₂
      apply (dist_triangle (U 0) v.val _).trans
      apply (add_le_add le_rfl h₂).trans
      apply (h₁ (j*s)).trans
      rw [barrier,zero_sub,neg_sq]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (by positivity)) hA)
    refine compare_grid hs ht.le D hc' ha hb ?_ i t (right_mem_Icc.mpr ht.le)
    intro j a b ha hb
    obtain ⟨V,hV⟩ := hT.equation s hs ((J s)^[j] v)
    simp only [D,Function.iterate_succ_apply']
    exact h.comparison hσ hc hm hs hV ha hb
  rw [T.agree]
  have ht' := Real.toNNReal_pos.mpr ht
  have hx := tendsto_const_nhds (x := U t) |>.dist (hT.limit v _ ht')
  have hy : Tendsto (fun n => ε + A*(t*width t.toNNReal n)) atTop (𝓝 ε) := by
    simpa only [mul_zero,add_zero] using
      (((width_zero t.toNNReal).const_mul t).const_mul A).const_add ε
  apply le_of_tendsto_of_tendsto hx hy
  refine Eventually.of_forall fun n => ?_
  have hi := grid _ (width_pos ht' n) (n+1)
  rw [barrier,exact_time,Real.coe_toNNReal _ ht.le,sub_self,zero_pow (by decide : 2 ≠ 0),
    zero_add,sq,← mul_assoc ((n+1:ℕ):ℝ),exact_time,Real.coe_toNNReal _ ht.le] at hi
  exact hi

theorem Input.identify (h : Input μ (jumps μ σ c) m U G)
    (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c) (hm : 0 < m)
    (hT : BoundedFlow (jumps μ σ c) m J T) (ht : 0 < t) :
    U t = T.evolve t.toNNReal (U 0) := by
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨v,hv,_⟩ := truncate (U 0)
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hv (ε/8) (by positivity)).exists
  obtain ⟨r,hr,hw⟩ := E6EulerDense.near hσ hc hm hT.equation (v n)
    (show 0 < ε/8 by positivity)
  have hx : dist (U 0) (J r (v n)).val < ε/2/2 := by
    rw [dist_comm]
    exact (dist_triangle _ (v n).val _).trans_lt (by linarith only [hn,hw])
  have he := h.near hσ hc hm hT ht (half_pos hε) (v n) hr hx
  apply (dist_triangle _ (T.evolve t.toNNReal (J r (v n)).val) _).trans
  apply (add_le_add he (T.nonexpansive _ _ _)).trans
  rw [dist_comm]
  linarith only [hx,hε]

#print axioms Input.identify

end Entropy

end NonLocalLib.Application.E6Continue
