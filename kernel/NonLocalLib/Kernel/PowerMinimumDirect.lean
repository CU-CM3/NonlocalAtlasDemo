module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.Topology
public import NonLocalLib.Kernel.PowerMinimumControl
public import NonLocalLib.Kernel.PowerMinimumConvex
public import NonLocalLib.Kernel.PowerMinimumAttained
public import NonLocalLib.Kernel.PowerMinimumLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Existence for convex energies under affine constraints
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PowerMinimum

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {p x y ε C : ℝ}

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {F : Y → E → ℝ}


variable [Fact (1 ≤ ENNReal.ofReal p)]

theorem minimum (hp : 1 < p) (hF : Density μ p F)
    (G : Values μ p →L[ℝ] Vector μ p E) (L : Values μ p →L[ℝ] ℝ)
    {A : Set (Values μ p)} {M D : ℝ} (hM : 0 ≤ M)
    (hg : ∀ u ∈ A, ‖u‖ ≤ M * ‖G u‖ + D)
    (hne : A.Nonempty) (hc : Convex ℝ A) (hcl : IsClosed A) :
    ∃ u ∈ A, ∀ v ∈ A, energy F G L u ≤ energy F G L v := by
  obtain ⟨R,hR⟩ := control hp hF G L hM hg
  have hp' := zero_lt_one.trans hp
  refine attained hp A _ hne ?_ ?_ ?_ ?_
  · refine ⟨-R,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    linarith only [norm_nonneg u,hR u hu]
  · intro b
    refine ⟨|b+R|^p,by positivity,fun u hu he => ?_⟩
    exact Real.rpow_le_rpow (norm_nonneg _) ((hR u hu).trans
      ((add_le_add_left he _).trans (le_abs_self _))) hp'.le
  · intro b u hu v hv a c ha hb he
    refine ⟨hc hu.1 hv.1 ha hb he,?_⟩
    have hi := (convex_value hF hp').2 (mem_univ (G u)) (mem_univ (G v)) ha hb he
    simp only [energy,map_add,map_smul,smul_eq_mul]
    simp only [smul_eq_mul] at hi
    have ha' := mul_le_mul_of_nonneg_left hu.2 ha
    have hc' := mul_le_mul_of_nonneg_left hv.2 hb
    unfold energy at ha' hc'
    linarith only [hi,ha',hc',congrArg (fun t => t*b) he]
  · intro b
    apply IsSeqClosed.isClosed
    intro u v hu ht
    refine ⟨hcl.mem_of_tendsto ht (.of_forall fun i => (hu i).1),?_⟩
    apply sub_le_iff_le_add.mpr
    exact pass_value hF hp' ((G.continuous.tendsto _).comp ht)
      (tendsto_const_nhds.add ((L.continuous.tendsto _).comp ht))
      (fun i => sub_le_iff_le_add.mp (hu i).2)

end NonLocalLib.Kernel.PowerMinimum
