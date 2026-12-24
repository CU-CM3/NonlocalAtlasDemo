module

public import NonLocalLib.Application.S12InterpolationSlices
public import NonLocalLib.Application.S12InterpolationProjection
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Symmetric principal values for (1)

Both the original displacement and the reconstructed
displacement have local integrable centered differences.
The integral of the truncated one-sided row tends to the
centered integral as the cutoff radius decreases to zero.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

variable {δ : ℝ}

def Principal (ν : Measure (ι → ℝ)) (u : ScalarMap ι) : Prop :=
  ∀ i j x, Tendsto (fun ε => ∫ s, sliced ε (directRow i j u x) s ∂ν)
    (𝓝[>] (0:ℝ)) (𝓝 (pairOp ν i j u x))

theorem principal (q : SymmetricBonds ν δ) (hu : Measurable u)
    (g : ∀ i x, Integrable (gradRow i u x) ν)
    (b : ∀ i j x, Integrable (pairRow i j u x) ν) : Principal ν u := by
  intro i j x
  have h : Tendsto (fun ε => ∫ s, sliced ε (pairRow i j u x) s ∂ν)
      (𝓝[>] (0:ℝ)) (𝓝 (pairOp ν i j u x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun ε => sliced ε (pairRow i j u x)) (f := pairRow i j u x)
      (fun s => ‖pairRow i j u x s‖) ?_ ?_ (b i j x).norm ?_
    · exact Eventually.of_forall fun ε =>
        ((b i j x).indicator (horizon_measurable ι ε).compl).aestronglyMeasurable
    · refine Eventually.of_forall fun ε => ae_of_all _ fun s => ?_
      rw [sliced_apply]
      split <;> simp
    filter_upwards with s
    apply tendsto_const_nhds.congr'
    by_cases z : lengthSq s = 0
    · filter_upwards with ε
      simp [sliced_apply,pairRow,z]
    have p := Real.sqrt_pos.mpr (lt_of_le_of_ne (length_nonneg s) (Ne.symm z))
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds p)] with ε hε
    simp [sliced_apply,le_of_lt hε]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (sliced_average q hε hu i j x (g i x) (b i j x)).symm

theorem rk_principal (m : Mesh h Hmax) (q : SymmetricBonds ν δ) (a : Angular ν)
    (d : Jet u B) (hb : 0 ≤ B) : Principal ν u ∧ Principal ν (RK h u) := by
  have b (i j : ι) (x : ι → ℝ) := (pair_local q a d hb i j x).1
  refine ⟨principal q d.smooth.continuous.measurable (q.grad_integrable d.smooth
    (by norm_num)) b,principal q (RK_measurable h u) (projected_integrable m q d hb) ?_⟩
  intro i j x
  have e := error_second m (smooth d.smooth) hb d.fourth
  have ce := (RK_measurable h u).sub d.smooth.continuous.measurable
  have hc := C0_nonneg ι
  have p := e.pair_bound (by positivity) i j x
  have g : Integrable (pairRow i j (RK h u-u) x) ν := by
    apply q.toMoment.integrable _ p (by positivity)
    generalize RK h u-u = v at ce ⊢
    change (ι → ℝ) → ℝ at v
    unfold pairRow lengthSq
    fun_prop
  have k : pairRow i j (RK h u) x = pairRow i j (RK h u-u) x + pairRow i j u x := by
    funext s
    simp only [pairRow,Pi.sub_apply,Pi.add_apply]
    ring
  rw [k]
  exact g.add (b i j x)

#print axioms rk_principal

end NonLocalLib.Application.S12.Interpolation
