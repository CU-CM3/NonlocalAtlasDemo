module

public import NonLocalLib.Application.E6BayComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every weak trajectory is the implicit semigroup trajectory
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue E6Continue.Spectral Module E6Continue.Entropy
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω


local notation "everywhere" => (univ : Set E)
open E6Mild (Resolver width)
open E6EulerGrid E6EulerContinuity
open E6Continue.Clock (mu mu_pos)
open E6TimePairing (lin)
local notation "State₀" => Lp ℝ 1 (volume.restrict Ω)
variable {R : Flow (bounded (volume.restrict Ω))}
    {U : ℝ → Lp ℝ 1 (volume.restrict Ω)}
    {J : Resolver (volume.restrict Ω)}
    {Z : ℝ → bounded (volume.restrict Ω) → chamber volume Ω hσ}
    {V : ℝ → chamber volume Ω hσ} {a b t ε : ℝ}

variable {P F G W : chamber volume Ω hσ} {u v y g f : Lp ℝ 1 (volume.restrict Ω)}
local notation "H₀" => chamber volume Ω hσ

theorem OnStrips.near (h : OnStrips hb hσ m U)
    (ho : IsOpen Ω) (hm : 0 < m)
    (hJ : Resolves volume hb hσ m J Z) (hT : Limit J R.run) (ht : 0 < t) (hε : 0 < ε)
    (w : bounded (volume.restrict Ω)) (hr : 0 < r) (hw : dist (U 0) (J r w).val < ε/2) :
    dist (U t) (R.evolve t.toNNReal (J r w).val) ≤ ε := by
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
      have h₂ := (hJ.compare ho hm).along hs hr w j
      rw [dist_comm] at h₂
      apply (dist_triangle (U 0) v.val _).trans
      apply (add_le_add le_rfl h₂).trans
      apply (h₁ (j*s)).trans
      rw [barrier,zero_sub,neg_sq]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (by positivity)) hA)
    refine compare_grid hs ht.le D hc' ha hb ?_ i t (right_mem_Icc.mpr ht.le)
    intro j a b ha hb
    simp only [D,Function.iterate_succ_apply']
    exact h.comparison ho hm hJ hs _ ha hb
  rw [R.agree]
  have ht' := Real.toNNReal_pos.mpr ht
  have hx := tendsto_const_nhds (x := U t) |>.dist (hT.endpt _ ht' v)
  have hy : Tendsto (fun n => ε + A*(t*width t.toNNReal n)) atTop (𝓝 ε) := by
    simpa only [mul_zero,add_zero] using
      (((width_zero t.toNNReal).const_mul t).const_mul A).const_add ε
  apply le_of_tendsto_of_tendsto hx hy
  refine Eventually.of_forall fun n => ?_
  have hi := grid _ (width_pos ht' n) (n+1)
  rw [barrier,exact_time,Real.coe_toNNReal _ ht.le,sub_self,zero_pow (by decide : 2 ≠ 0),
    zero_add,sq,← mul_assoc ((n+1:ℕ):ℝ),exact_time,Real.coe_toNNReal _ ht.le] at hi
  exact hi

theorem OnStrips.identify (h : OnStrips hb hσ m U)
    (ho : IsOpen Ω) (hm : 0 < m)
    (hJ : Resolves volume hb hσ m J Z) (hT : Limit J R.run) (ht : 0 < t) :
    U t = R.evolve t.toNNReal (U 0) := by
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨v,hv,_⟩ := truncate (U 0)
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hv (ε/8) (by positivity)).exists
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨r,hr,hw⟩ := (hJ.scheme ho hm).approx (v n) _
    (show 0 < ε/8 by positivity)
  have hx : dist (U 0) (J r (v n)).val < ε/2/2 := by
    rw [dist_comm]
    exact (dist_triangle _ (v n).val _).trans_lt (by linarith only [hn,hw])
  have he := h.near ho hm hJ hT ht (half_pos hε) (v n) hr hx
  apply (dist_triangle _ (R.evolve t.toNNReal (J r (v n)).val) _).trans
  apply (add_le_add he (R.nonexpansive _ _ _)).trans
  rw [dist_comm]
  linarith only [hx,hε]


theorem OnStrips.evolve (h : OnStrips hb hσ m U) (ho : IsOpen Ω) (hm : 0 < m)
    (hr : Dynamics hb hσ m R) (t : ℝ≥0) : U t = R.evolve t (U 0) := by
  obtain ⟨J,Z,hJ,hT⟩ := hr.resolvents
  rcases t.coe_nonneg.eq_or_lt with ht|ht
  · have he : t = 0 := NNReal.coe_eq_zero.mp ht.symm
    rw [he,NNReal.coe_zero,R.zero]
  simpa only [Real.toNNReal_coe] using h.identify ho hm hJ hT ht

theorem OnStrips.unique {U₁ U₂ : ℝ≥0 → State₀}
    (h : OnStrips hb hσ m (fun t => U₁ t.toNNReal))
    (k : OnStrips hb hσ m (fun t => U₂ t.toNNReal))
    (ho : IsOpen Ω) (hm : 0 < m) (he : U₁ 0 = U₂ 0) : U₁ = U₂ := by
  obtain ⟨R,hr⟩ := dynamics ho hb hσ hm
  funext t
  have h₁ := h.evolve ho hm hr t
  have h₂ := k.evolve ho hm hr t
  simp only [Real.toNNReal_coe,Real.toNNReal_zero,he] at h₁ h₂
  exact h₁.trans h₂.symm

#print axioms OnStrips.unique

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
