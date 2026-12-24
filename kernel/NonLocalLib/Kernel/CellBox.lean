module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith

/-!
# Box constraints and control averages in L²

The admissible box uses almost-everywhere pointwise inequalities.
An orthogonal projection onto a space of cellwise constants preserves
the box because the cell indicators are available as tests. This
conclusion only requires that the cells cover almost everywhere.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace NonLocalLib.Kernel.Optimality

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {a b : ℝ}

local notation "H" => Lp ℝ 2 μ

def boxOf (μ : Measure X) (lo hi : X → ℝ) : Set (Lp ℝ 2 μ) :=
  {u | ∀ᵐ x ∂μ, u x ∈ Icc (lo x) (hi x)}

theorem boxOf_nonempty {lo hi : H} (hab : ∀ᵐ x ∂μ, lo x ≤ hi x) :
    (boxOf μ lo hi).Nonempty :=
  ⟨lo, hab.mono fun _ h => ⟨le_rfl, h⟩⟩

theorem boxOf_closed (μ : Measure X) (lo hi : X → ℝ) : IsClosed (boxOf μ lo hi) := by
  apply isSeqClosed_iff_isClosed.mp
  intro u z hu lim
  obtain ⟨ψ, _, conv⟩ := (tendstoInMeasure_of_tendsto_Lp lim).exists_seq_tendsto_ae
  have good : ∀ᵐ x ∂μ, ∀ n, u n x ∈ Icc (lo x) (hi x) := ae_all_iff.mpr hu
  filter_upwards [conv, good] with x hx h
  exact isClosed_Icc.mem_of_tendsto hx (Eventually.of_forall fun n => h (ψ n))

theorem boxOf_convex (μ : Measure X) (lo hi : X → ℝ) : Convex ℝ (boxOf μ lo hi) := by
  intro u hu v hv c d hc hd one
  filter_upwards [hu, hv, Lp.coeFn_smul c u, Lp.coeFn_smul d v,
    Lp.coeFn_add (c • u) (d • v)] with x ux vx cu dv sum
  rw [sum, Pi.add_apply, cu, dv, Pi.smul_apply, Pi.smul_apply]
  exact convex_Icc (lo x) (hi x) ux vx hc hd one

def box (μ : Measure X) (a b : ℝ) : Set (Lp ℝ 2 μ) :=
  boxOf μ (fun _ => a) (fun _ => b)

theorem box_nonempty [IsFiniteMeasure μ] (hab : a ≤ b) : (box μ a b).Nonempty := by
  have m : MemLp (fun _ : X => a) 2 μ := memLp_const a
  refine ⟨m.toLp _, ?_⟩
  filter_upwards [m.coeFn_toLp] with x hx
  rw [hx]
  exact ⟨le_rfl, hab⟩

theorem box_closed (μ : Measure X) (a b : ℝ) : IsClosed (box μ a b) :=
  boxOf_closed μ _ _

theorem box_convex (μ : Measure X) (a b : ℝ) : Convex ℝ (box μ a b) :=
  boxOf_convex μ _ _

structure Cells (μ : Measure X) (A : ι → Set X) (W : Submodule ℝ (Lp ℝ 2 μ)) : Prop where
  measurable : ∀ i, MeasurableSet (A i)
  positive : ∀ i, 0 < μ.real (A i)
  cover : ∀ᵐ x ∂μ, ∃ i, x ∈ A i
  test : ∀ i, ∃ χ ∈ W, ⇑χ =ᵐ[μ] (A i).indicator (fun _ => (1 : ℝ))
  step : ∀ v ∈ W, ∀ i, ∃ c : ℝ, ∀ᵐ x ∂μ.restrict (A i), v x = c

variable {A : ι → Set X} {W : Submodule ℝ (Lp ℝ 2 μ)} [W.HasOrthogonalProjection]

theorem Cells.mean (cells : Cells μ A W) (u : H) (i : ι) :
    (∫ x in A i, W.starProjection u x ∂μ) = ∫ x in A i, u x ∂μ := by
  obtain ⟨χ, hχ, eq⟩ := cells.test i
  have integral (v : H) : ⟪v, χ⟫ = ∫ x in A i, v x ∂μ := by
    rw [L2.inner_def, ← integral_indicator (cells.measurable i)]
    apply integral_congr_ae
    filter_upwards [eq] with x hx
    rw [Real.inner_apply, hx]
    by_cases inside : x ∈ A i <;> simp [inside]
  have h := W.starProjection_inner_eq_zero u χ hχ
  rw [inner_sub_left, integral, integral, sub_eq_zero] at h
  exact h.symm

theorem Cells.project [Countable ι] [IsFiniteMeasure μ] (cells : Cells μ A W)
    {u : H} (hu : u ∈ box μ a b) : W.starProjection u ∈ box μ a b := by
  have all (i : ι) : ∀ᵐ x ∂μ, x ∈ A i → W.starProjection u x ∈ Icc a b := by
    apply (ae_restrict_iff' (cells.measurable i)).mp
    obtain ⟨c, eq⟩ := cells.step _ (W.starProjection_apply_mem u) i
    have mean := cells.mean u i
    rw [integral_congr_ae eq, setIntegral_const, smul_eq_mul] at mean
    have integrable : Integrable (fun x => u x) (μ.restrict (A i)) :=
      ((Lp.memLp u).mono_measure Measure.restrict_le_self).integrable (by norm_num)
    have within : ∀ᵐ x ∂μ.restrict (A i), u x ∈ Icc a b :=
      Filter.Eventually.filter_mono (ae_mono Measure.restrict_le_self) hu
    have low := integral_mono_ae (integrable_const a) integrable (within.mono fun _ h => h.1)
    have high := integral_mono_ae integrable (integrable_const b) (within.mono fun _ h => h.2)
    rw [setIntegral_const, smul_eq_mul, ← mean] at low high
    filter_upwards [eq] with x hx
    rw [hx]
    exact ⟨le_of_mul_le_mul_left low (cells.positive i),
      le_of_mul_le_mul_left high (cells.positive i)⟩
  filter_upwards [cells.cover, ae_all_iff.mpr all] with x cover hx
  obtain ⟨i, hi⟩ := cover
  exact hx i hi

end NonLocalLib.Kernel.Optimality
