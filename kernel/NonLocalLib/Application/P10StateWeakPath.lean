module

public import NonLocalLib.Application.P10StateTimeTransfer
public import NonLocalLib.Application.P10StateIntegrated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-scale convergence at each time with bounded dual action
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {V U Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {V' U' Z' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup U'] [NormedSpace ℝ U'] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']

variable {R : Bridge U V Z} {T : Bridge U' V' Z'} {D : Pairing R T}
  {δ : Measure ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

open NonLocalLib.Kernel.LinearEvolution NonLocalLib.Kernel.SecondOrder
variable {t : ℝ}
local notation "τ" => Measure.restrict (volume : Measure ℝ) (Icc 0 t)


/-- Only boundedness of the action on tests is needed. -/
structure WeakPath (D : Pairing R T) (t : ℝ) (a : ℕ → ℝ → V) (u : ℝ → Z) : Prop where
  physical : ∀ n, ContinuousOn (a n) (Icc 0 t)
  limit : ContinuousOn u (Icc 0 t)
  tests : ∀ s ∈ Icc 0 t, Tests D (fun n => a n s) (u s)
  uniform : ∃ C : ℝ, ∀ n s, s ∈ Icc 0 t → ‖D.bulk (a n s)‖ ≤ C

variable {a b : ℕ → ℝ → V} {u v : ℝ → Z}

theorem WeakPath.add (h : WeakPath D t a u) (k : WeakPath D t b v) :
    WeakPath D t (fun n => a n + b n) (u + v) := by
  refine ⟨fun n => (h.physical n).add (k.physical n), h.limit.add k.limit,?_,?_⟩
  · intro s hs z
    simp only [Pi.add_apply,map_add,clm_add]
    exact (h.tests s hs z).add (k.tests s hs z)
  · obtain ⟨c,hc⟩ := h.uniform
    obtain ⟨d,hd⟩ := k.uniform
    refine ⟨c+d,fun n s hs => ?_⟩
    rw [Pi.add_apply,map_add]
    exact (norm_add_le _ _).trans (add_le_add (hc n _ hs) (hd n _ hs))

theorem WeakPath.constant [CompleteSpace V'] (hT : HasLift T)
    {x : ℕ → V} {z : Z} (h : Tests D x z) :
    WeakPath D t (fun n _ => x n) (fun _ => z) := by
  obtain ⟨c,hc⟩ := h.bounded hT
  exact ⟨fun _ => continuousOn_const,continuousOn_const,fun _ _ => h,
    c,fun n _ _ => hc n⟩

theorem WeakPath.apply_entry [CompleteSpace Z] (h : WeakPath D t a u) (A : Entry D) :
    WeakPath D t (fun n => A.direct.micro n ∘ a n) (A.direct.effective ∘ u) := by
  obtain ⟨c,hc⟩ := h.uniform
  obtain ⟨k,hk⟩ := A.dual.uniform
  refine ⟨fun n => (A.direct.micro n).continuous.comp_continuousOn (h.physical n),
    A.direct.effective.continuous.comp_continuousOn h.limit,?_,?_⟩
  · intro s hs z
    dsimp only [Function.comp_apply]
    rw [A.limit_adjoint]
    exact (shift_pairing (f := fun n => D.bulk (a n s)) ⟨c,fun n => hc n s hs⟩
      (A.dual.strong z) (h.tests s hs _)).congr'
        (Eventually.of_forall fun n => (A.adjoint n _ _).symm)
  · refine ⟨c*k,fun n s hs => ?_⟩
    have he : D.bulk ((A.direct.micro n ∘ a n) s) =
        (D.bulk (a n s)).comp (A.dual.micro n) := by
      ext z
      exact A.adjoint n _ _
    rw [he]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hc n s hs) (hk n) (norm_nonneg _) ((norm_nonneg _).trans (hc n s hs)))

omit [NormedSpace ℝ V] in
theorem path_mem {v : ℝ → V} (h : ContinuousOn v (Icc 0 t)) (p : ℝ≥0∞) :
    MemLp v p τ := by
  obtain ⟨c,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact MemLp.of_bound (h.aestronglyMeasurable measurableSet_Icc) c
    (ae_restrict_of_forall_mem measurableSet_Icc hc)

theorem WeakPath.time (h : WeakPath D t a u) (z : Lp U' q τ) :
    Tendsto (fun n => ∫ s in Icc 0 t, D.bulk (a n s) (T.sample n (z s))) atTop
      (𝓝 (∫ s in Icc 0 t, D.limit (u s) (z s))) := by
  obtain ⟨c,hc⟩ := h.uniform
  apply tendsto_integral_of_dominated_convergence (fun s => c * ‖z s‖)
  · intro n
    have hm : AEStronglyMeasurable (a n) τ := (h.physical n).aestronglyMeasurable measurableSet_Icc
    exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((D.bulk.continuous.comp_aestronglyMeasurable hm).prodMk
        (((T.sample n).continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable z)).aestronglyMeasurable))
  · exact ((Lp.memLp z).integrable (Fact.out : 1 ≤ q)).norm.const_mul _
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact ((D.bulk (a n s)).le_of_opNorm_le (hc n s hs) _).trans
      (mul_le_mul_of_nonneg_left (T.le n _) ((norm_nonneg _).trans (hc n s hs)))
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact h.tests _ hs (z s)

end NonLocalLib.Application.P10.Periodic.State
