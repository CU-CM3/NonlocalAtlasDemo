module

public import NonLocalLib.Application.N3EnergyRatio
public import NonLocalLib.Application.N3Layer
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Regular data and the uniform defect-to-barrier estimate

Tao, Tian and Du (2017), pp. 290–291. A direct comparison of
the physical row with the barrier controls the whole ratio
without dividing by a small boundary-layer moment. The proof
uses (24)–(26) and does not use the printed cubic coefficient.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1


variable {δ x y A : ℝ} {u du v f g : ℝ → ℝ} {k : ℝ → ℝ≥0}

theorem derivative_control (r : ClassicalData A u du f g) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Icc (0:ℝ) 2, ∀ y ∈ Icc (0:ℝ) 2,
      |u x-u y| ≤ L*|y-x| := by
  have h : ContinuousOn du (Icc 0 2) :=
    fun t ht => (r.dv t ht).continuousAt.continuousWithinAt
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  have h1 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (by norm_num))
  have b (x : ℝ) (hx : x ∈ Icc 0 2) (y : ℝ) (hy : y ∈ Icc 0 2) (hxy : x < y) :
      |u x-u y| ≤ L*|y-x| := by
    have sub : Icc x y ⊆ Icc 0 2 := Icc_subset_Icc hx.1 hy.2
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope u du hxy
      (fun t ht => (r.du t (sub ht)).continuousAt.continuousWithinAt)
      (fun t ht => r.du t (sub (Ioo_subset_Icc_self ht)))
    rw [eq_div_iff (sub_pos.mpr hxy).ne'] at he
    rw [abs_sub_comm, ← he,abs_mul, ← Real.norm_eq_abs (du t)]
    exact mul_le_mul_of_nonneg_right (hL t (sub (Ioo_subset_Icc_self ht))) (abs_nonneg _)
  refine ⟨L,h1,fun x hx y hy => ?_⟩
  rcases lt_trichotomy x y with l|e|r
  · exact b x hx y hy l
  · simp [e]
  · rw [abs_sub_comm (u x), abs_sub_comm y]
    exact b y hy x hx r

/-- Smooth local data supply ordinary spatial rows whenever the
kernel has finite first moment. No global smoothness is used. -/
theorem classical_rows (p : Radial k δ) (hi : MomentOne k) (hd : δ ≤ 1)
    (r : ClassicalData A u du f g) : FiniteRows δ k u := by
  obtain ⟨L,hL,h⟩ := derivative_control r
  let clamp := fun t : ℝ => min 2 (max 0 t)
  let w := fun t => u (clamp t)
  have hc : Continuous w := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hm : clamp t ∈ Icc (0:ℝ) 2 :=
      ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
    exact (r.du _ hm).continuousAt.comp (by unfold clamp; fun_prop)
  have eq (z : ℝ) (hz : z ∈ Icc (0:ℝ) 2) : w z = u z := by
    simp only [w, clamp,max_eq_right hz.1,min_eq_right hz.2]
  have sub : Icc (0:ℝ) (1+δ) ⊆ Icc 0 2 := Icc_subset_Icc le_rfl (by linarith)
  intro x hx
  have hx' : x ∈ Icc (0:ℝ) 2 := ⟨hx.1.le,by linarith [hx.2]⟩
  have hw : Integrable (spatial δ k w x) := by
    apply spatial_integrable p hi hL hc.measurable
    intro y hy
    rw [eq x hx',eq y (sub hy)]
    exact h x hx' y (sub hy)
  apply hw.congr
  filter_upwards with y
  simp only [spatial,indicator,eq x hx']
  split
  · rename_i hy
    rw [eq y (sub hy)]
  · rfl

theorem physical_cost (p : Radial k δ) (hi : MomentOne k) (hd : 0 < δ) (hx : x ∈ J) :
    Integrable (cost x) (increments k) ∧
    (∫ s, cost x s ∂increments k) = -action δ k barrier x := by
  obtain ⟨h,e⟩ := spatial_jump p hx (barrier_rows p hi hd hx).1
  refine ⟨h.neg,?_⟩
  unfold cost
  rw [integral_neg,e]

/-- The pointwise ratio estimate before taking any suprema.
The physical denominator is at least one by barrier_rows. -/
theorem uniform_ratio (p : Radial k δ) (hi : MomentOne k) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hA : 0 ≤ A) (r : ClassicalData A u du f g)
    (hj : Integrable (reflected δ k f x)) (hx : x ∈ J) :
    |truncation δ k u f x| ≤ 6*(2*A)*δ^2 * (-action δ k barrier x) := by
  have hx' : x ∈ Ico (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  obtain ⟨_,e⟩ := NonLocalLib.Application.N3.Layer.physical p hx'
    (classical_rows p hi hd.2 r x hx) hj
  obtain ⟨hc,ec⟩ := physical_cost p hi hd.1 hx
  have bd : ‖∫ s, defect u f x s ∂increments k‖ ≤
      ∫ s, 6*(2*A)*δ^2 * cost x s ∂increments k := by
    apply norm_integral_le_of_norm_le (hc.const_mul _)
    filter_upwards [p.horizon.range] with s hs
    rw [Real.norm_eq_abs]
    exact relative (by positivity) (r.regular hA hd.2) hx' hs
  rw [integral_const_mul, ec, e, Real.norm_eq_abs] at bd
  rw [show truncation δ k u f x = -((∫ y, spatial δ k u x y) +
    (∫ y, reflected δ k f x y) - f x) from by unfold truncation action;ring, abs_neg]
  exact bd

#print axioms classical_rows
#print axioms uniform_ratio

end NonLocalLib.Application.N3.Mixed
