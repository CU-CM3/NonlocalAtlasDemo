module

public import NonLocalLib.Application.S12InterpolationTrial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Integrability on the discrete trial space

The gradient of any projected bounded array is bounded
for each fixed mesh. The projected divergence is therefore
the interpolation of another bounded array. Integrability
here requires only the normalized second moment.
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

variable {δ R H₀ K E : ℝ} {Ω : Set (ι → ℝ)}
variable {U V W F : Displacement ι}

structure Rows (ν : Measure (ι → ℝ)) (h : ι → ℝ) (U : Displacement ι) : Prop where
  pair : ∀ i j x, Integrable (pairRow i j (RK h (U j)) x) ν
  inner : ∀ j x, Integrable (gradRow j (RK h (U j)) x) ν
  outer : ∀ i x, Integrable (gradRow i (RK h (divergence ν (project h U))) x) ν

def Coefficients (U : Displacement ι) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ j, BoundedBy (U j) B

theorem trial_lip (m : Mesh h Hmax) (b : BoundedBy u B) (hb : 0 ≤ B) :
    Lip (RK h u) (dim ι*(inverseScale h*B)) :=
  (trial_axis m b hb).lip (mul_nonneg (inverse_nonneg m) hb)

theorem trial_rows (m : Mesh h Hmax) (q : Moment ν) (a : Coefficients U) :
    Rows ν h U := by
  obtain ⟨A,ha,z⟩ := a
  have hd := dim_nonneg ι
  have hh := inverse_nonneg m
  have l (j : ι) := trial_lip m (z j) ha
  have b : BoundedBy (divergence ν (project h U)) (dim ι*(dim ι*(inverseScale h*A)*dim ι)) :=
    fun x => sum_abs _ (fun j => (l j).grad_bound q (by positivity) j x)
  exact ⟨fun i j x => (trial_hessian m (z j) ha).pair_int q (by positivity) (l j).cont i j x,
    fun j x => (l j).grad_int q (by positivity) j x,
    fun i x => (trial_lip m b (by positivity)).grad_int q (by positivity) i x⟩

theorem smooth_rows (m : Mesh h Hmax) (q : SymmetricBonds ν δ) (a : Angular ν)
    (d : ∀ j, Jet (U j) B) (hb : 0 ≤ B) : Rows ν h U := by
  have hd := dim_nonneg ι
  have hc := C0_nonneg ι
  refine ⟨?_,fun j => projected_integrable m q (d j) hb j,?_⟩
  · intro i j x
    have e := error_second m (smooth (d j).smooth) hb (d j).fourth
    have ce := (RK_measurable h (U j)).sub (d j).smooth.continuous.measurable
    have p := e.pair_bound (by positivity) i j x
    have g : Integrable (pairRow i j (RK h (U j)-U j) x) ν := by
      apply q.toMoment.integrable _ p (by positivity)
      generalize RK h (U j)-U j = v at ce ⊢
      change (ι → ℝ) → ℝ at v
      unfold pairRow lengthSq
      fun_prop
    have k : pairRow i j (RK h (U j)) x =
        pairRow i j (RK h (U j)-U j) x + pairRow i j (U j) x := by
      funext s
      simp only [pairRow,Pi.sub_apply,Pi.add_apply]
      ring
    rw [k]
    exact g.add (pair_local q a (d j) hb i j x).1
  intro i x
  exact (grad_stability q.toMoment (divergence_correction m q d hb) (by positivity)
    i x (divergence_local q d hb i x).1).1

#print axioms trial_rows
#print axioms smooth_rows

end NonLocalLib.Application.S12.Interpolation
