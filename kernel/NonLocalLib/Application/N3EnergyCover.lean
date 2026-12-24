module

public import NonLocalLib.Application.N3EnergyBody
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Integrability derived from the individual rows

For a nonincreasing nonnegative normalized profile, an
ordinary finite row controls the field on a neighborhood
of its center. Compactness up to the two endpoints gives
L¹ on the entire open interval. No regularity or separate
measurability assumption on the field is needed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

variable {k : ℝ → ℝ≥0} {v : ℝ → ℝ} {δ r x : ℝ}

theorem positive_radius (p : Radial k δ) : ∃ r : ℝ, 0 < r ∧ 0 < (k r : ℝ) := by
  by_contra! h
  have e (s : ℝ) : moment k s = 0 := by
    by_cases hs : s = 0
    · simp [moment,hs]
    rw [moment,le_antisymm (h _ (abs_pos.mpr hs)) (by positivity),zero_mul]
  have a := p.unit
  simp only [e,integral_zero] at a
  exact zero_ne_one a

theorem row_l1 (p : Radial k δ) (hd : 0 < δ) (mono : AntitoneOn k (Ioi 0))
    (hr : 0 < (k r : ℝ)) (i : Integrable (spatial δ k v x)) :
    IntegrableOn v (Metric.ball x r ∩ J) := by
  let S := Metric.ball x r ∩ J
  have m : MeasurableSet S := measurableSet_ball.inter measurableSet_Ioo
  let R := spatial δ k v x
  let G (y : ℝ) := R y / (2*(k |y-x| : ℝ))
  have ae : ∀ᵐ y ∂volume.restrict S, 0 < |y-x| ∧ |y-x| < r ∧ y ∈ body δ := by
    have n : ∀ᵐ y ∂volume, y ≠ x := by simp [ae_iff]
    filter_upwards [ae_restrict_mem m,n.filter_mono (ae_mono Measure.restrict_le_self)]
      with y hy hn
    exact ⟨abs_pos.mpr (sub_ne_zero.mpr hn),by simpa [Metric.mem_ball,Real.dist_eq] using hy.1,
      left_subset hd (Ioo_subset_Ico_self hy.2)⟩
  have lower (y : ℝ) (a : 0 < |y-x|) (b : |y-x| < r) :
      2*(k r : ℝ) ≤ 2*(k |y-x| : ℝ) :=
    mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (mono a (a.trans b) b.le)) (by norm_num)
  have hk := p.measurable
  have meas : Measurable (fun y => 2*(k |y-x| : ℝ)) := by fun_prop
  have j : IntegrableOn G S := by
    have mg : AEStronglyMeasurable G volume :=
      (i.aemeasurable.div meas.aemeasurable).aestronglyMeasurable
    refine (i.norm.div_const (2*(k r : ℝ))).integrableOn.mono' mg.restrict ?_
    filter_upwards [ae] with y hy
    unfold G R
    rw [norm_div,Real.norm_of_nonneg (by positivity : 0 ≤ 2*(k |y-x| : ℝ))]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (lower y hy.1 hy.2.1)
  have c : IntegrableOn (fun _ => v x) S :=
    (integrableOn_const measure_Ioo_lt_top.ne).mono_set inter_subset_right
  refine (Integrable.congr (c.sub j)) ?_
  filter_upwards [ae] with y hy
  have a : 0 < 2*(k |y-x| : ℝ) :=
    lt_of_lt_of_le (by positivity) (lower y hy.1 hy.2.1)
  change v x-G y = v y
  unfold G R
  rw [spatial,indicator_of_mem (show y ∈ Icc 0 (1+δ) from hy.2.2),mul_div_cancel_left₀ _ a.ne']
  ring

theorem finite_rows_l1 (p : Radial k δ) (hd : 0 < δ) (mono : AntitoneOn k (Ioi 0))
    (i : FiniteRows δ k v) : Integrable v μ := by
  obtain ⟨r,hr,he⟩ := positive_radius p
  let U (x : J) := Metric.ball (x : ℝ) r
  have cover : Icc (0:ℝ) 1 ⊆ ⋃ x, U x := by
    rw [← closure_Ioo zero_ne_one]
    intro y hy
    obtain ⟨x,hx,hxy⟩ := Metric.mem_closure_iff.mp hy r hr
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hxy⟩
  obtain ⟨t,h⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => Metric.isOpen_ball) cover
  have j : IntegrableOn v (⋃ x ∈ t, U x ∩ J) :=
    integrableOn_finset_iUnion.mpr fun x _ => row_l1 p hd mono he (i _ x.property)
  apply j.mono_set
  intro y hy
  obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (h (Ioo_subset_Icc_self hy))
  exact mem_iUnion₂.mpr ⟨x,hx,hxy,hy⟩

#print axioms finite_rows_l1

end NonLocalLib.Application.N3.Mixed
