module

public import NonLocalLib.Application.H5PathAverages
public import NonLocalLib.Application.H5PathCoefficients
public import NonLocalLib.Application.H5PathConnection
public import NonLocalLib.Application.H5PathJumpKernel
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Kernel.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5 · Jump measures under the integrability condition (2.6)
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

omit [MeasurableSpace X] [BorelSpace X] [NormedSpace ℝ X] [ProperSpace X] in
theorem phase_le (u : Phase X) (z : X × ℝ) : |u z| ≤ ‖u‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact u.toBCF.norm_coe_le_norm z

#print axioms phase_le

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem kernel_finite_at_each (K : Kernel α β) (h : ∀ z, K z univ ≠ ∞) :
    IsSFiniteKernel K := by
  classical
  let S : ℕ → Set α := fun n => {z | K z univ ≤ n}
  have hs : ∀ n, MeasurableSet (S n) :=
    fun _ => measurableSet_le (K.measurable_coe MeasurableSet.univ) measurable_const
  have hd := MeasurableSet.disjointed hs
  let j : ℕ → Kernel α β := fun n => Kernel.piecewise (hd n) K 0
  refine ⟨j,?_,?_⟩
  · intro n
    refine ⟨n,ENNReal.natCast_lt_top _,fun z => ?_⟩
    dsimp only [j]
    rw [Kernel.piecewise_apply]
    split
    · next h' => exact disjointed_subset S n h'
    · simp
  apply Kernel.ext
  intro z
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (h z)
  have hu : z ∈ ⋃ i, disjointed S i := by
    rw [iUnion_disjointed]
    exact mem_iUnion.mpr ⟨n,hn.le⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hu
  ext s hmeas
  rw [Kernel.sum_apply' _ z hmeas,tsum_eq_single i]
  · simp only [j,Kernel.piecewise_apply,ite_eq_left hi]
  intro m hne
  have hnm : z ∉ disjointed S m := fun hmem =>
    Set.disjoint_left.mp (disjoint_disjointed S hne) hmem hi
  simp [j,Kernel.piecewise_apply,hnm]

theorem kernel_partition (K : Kernel α β) (S : ℕ → Set β)
    (hs : ∀ n, MeasurableSet (S n)) (hm : ∀ n z, K z (S n) ≠ ∞) :
    IsSFiniteKernel (K.restrict (MeasurableSet.iUnion hs)) := by
  let j : ℕ → Kernel α β := fun n => K.restrict (MeasurableSet.disjointed hs n)
  have hf : ∀ n, IsSFiniteKernel (j n) := by
    intro n
    apply kernel_finite_at_each
    intro z
    dsimp only [j]
    rw [Kernel.restrict_apply,Measure.restrict_apply_univ]
    exact ne_top_of_le_ne_top (hm n z) (measure_mono (disjointed_subset S n))
  have he : K.restrict (MeasurableSet.iUnion hs) = Kernel.sum j := by
    apply Kernel.ext
    intro z
    rw [Kernel.restrict_apply,Kernel.sum_apply,← iUnion_disjointed,
      Measure.restrict_iUnion (disjoint_disjointed S) (MeasurableSet.disjointed hs)]
    rfl
  rw [he]
  infer_instance

#print axioms kernel_finite_at_each
#print axioms kernel_partition

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem kernel_atom [MeasurableSingletonClass β] (K : Kernel α β) (w : β) :
    IsSFiniteKernel (K.restrict (measurableSet_singleton w)) := by
  classical
  let S := {z | K z {w} = ∞}
  have hs : MeasurableSet S := measurableSet_eq_fun
    (K.measurable_coe (measurableSet_singleton _)) measurable_const
  let G := K.restrict (measurableSet_singleton w)
  let M := Kernel.piecewise hs (0 : Kernel α β) G
  have hf : IsSFiniteKernel M := by
    apply kernel_finite_at_each
    intro z
    by_cases hz : z ∈ S
    · simp [M,Kernel.piecewise_apply, hz]
    simp only [M,G,Kernel.piecewise_apply,ite_eq_right hz,
      Kernel.restrict_apply,Measure.restrict_apply_univ]
    exact hz
  have he : G = Kernel.piecewise hs (Kernel.const α (∞ • Measure.dirac w)) M := by
    apply Kernel.ext
    intro z
    by_cases hz : z ∈ S
    · have htop : K z {w} = ∞ := hz
      simp [G,Kernel.piecewise_apply,hz,Kernel.restrict_apply,Measure.restrict_singleton,htop]
    simp [Kernel.piecewise_apply,hz,M]
  change IsSFiniteKernel G
  rw [he]
  infer_instance

theorem kernel_moment [MeasurableSingletonClass β] (K : Kernel α β) (w : β)
    {φ : β → ℝ} (hm : Measurable φ) (hz : φ w = 0) (hp : ∀ y, y ≠ w → 0 < φ y)
    (hi : ∀ z, Integrable φ (K z)) : IsSFiniteKernel K := by
  let S : ℕ → Set β := fun n => {y | 1 / ((n:ℝ)+1) ≤ φ y}
  have hs : ∀ n, MeasurableSet (S n) := fun _ => measurableSet_le measurable_const hm
  have hu : ⋃ i, S i = {w}ᶜ := by
    ext y
    rw [mem_iUnion,mem_compl_iff,mem_singleton_iff]
    constructor
    · rintro ⟨i,h⟩ rfl
      change 1 / ((i:ℝ)+1) ≤ φ y at h
      rw [hz] at h
      exact not_lt_of_ge h (by positivity)
    intro h
    obtain ⟨i,hi⟩ := exists_nat_one_div_lt (hp y h)
    exact ⟨i,hi.le⟩
  have hf := kernel_partition K S hs fun n z =>
    ((hi z).measure_ge_lt_top (show 0 < (1:ℝ) / (n+1) by positivity)).ne
  have ha := kernel_atom K w
  have he : K = K.restrict (measurableSet_singleton w) + K.restrict (MeasurableSet.iUnion hs) := by
    apply Kernel.ext
    intro z
    rw [add_apply,Kernel.restrict_apply,Kernel.restrict_apply,hu,
      Measure.restrict_add_restrict_compl (measurableSet_singleton w)]
  exact he.symm ▸ (inferInstance :
    IsSFiniteKernel (K.restrict (measurableSet_singleton w) + K.restrict (MeasurableSet.iUnion hs)))

#print axioms kernel_atom
#print axioms kernel_moment

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

variable {K : X → Measure (X × ℝ)} {z : X × ℝ} {du : Measure ℝ≥0}

def clockK (K : X → Measure (X × ℝ)) : JumpLaw X := fun z => K z.1

omit [NormedSpace ℝ X] [ProperSpace X] in
theorem clock_marks
    (hm : ∀ s, MeasurableSet s → Measurable fun y => K y s)
    (hi : ∀ y, Integrable (fun q => min 1 (‖q.1‖^2 + |q.2|)) (K y)) :
    Marks (clockK K) := by
  let κ : Kernel (X × ℝ) (X × ℝ) :=
    ⟨clockK K,(Measure.measurable_of_measurable_coe K hm).comp measurable_fst⟩
  let φ : X × ℝ → ℝ := fun q => min 1 (‖q.1‖^2 + |q.2|)
  have hφ : Measurable φ :=
    measurable_const.min ((measurable_fst.norm.pow_const 2).add (continuous_abs.measurable.comp measurable_snd))
  have hp : ∀ y, y ≠ 0 → 0 < φ y := by
    intro y hy
    apply lt_min zero_lt_one
    by_cases hy₁ : y.1 = 0
    · have hy₂ : y.2 ≠ 0 := fun hh => hy (Prod.ext hy₁ hh)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (abs_pos.mpr hy₂)
    exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hy₁) _) (abs_nonneg _)
  have : IsSFiniteKernel κ := kernel_moment κ 0 hφ (by simp [φ]) hp (fun z => hi z.1)
  exact Marks.of_kernel κ (fun z => wait_tail _ (hi z.1))

#print axioms clock_marks

end NonLocalLib.Application.H5Path
