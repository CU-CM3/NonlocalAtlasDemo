module

public import NonLocalLib.Kernel.BoundedJumps
public import NonLocalLib.Kernel.TrajectoryWeak
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Averaging bounded matrix kernels on finite measures

The matrix at each pair is self-adjoint. No continuity in either
endpoint is needed. Weak tests at each fixed first endpoint will later
give strong convergence of the averages.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BoundedAverage

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel.JumpSpace

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure X} [IsFiniteMeasure μ]
    {K : X × X → E → E} {B M : ℝ}

structure Rows (K : X × X → E → E) (B : ℝ) : Prop where
  pos : 0 ≤ B
  meas : Measurable (fun p : (X × X) × E => K p.1 p.2)
  bound : ∀ p v, ‖K p v‖ ≤ B * ‖v‖
  symm : ∀ p v w, ⟪v,K p w⟫ = ⟪w,K p v⟫

def average (μ : Measure X) (K : X × X → E → E) (u : Lp E 2 μ) (x : X) :=
  ∫ y, K (x,y) (u y) ∂μ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem field_l1 (u : Lp E 2 μ) (h : ‖u‖ ≤ M) :
    (∫ x, ‖u x‖ ∂μ) ≤ M ^ 2 + μ.real univ := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp
    (Lp.memLp u)
  have hu := (Lp.memLp u).integrable (by norm_num)
  have he : (∫ x, ‖u x‖ ∂μ) ≤ ∫ x, (‖u x‖ ^ 2 + 1) ∂μ :=
    integral_mono hu.norm (hi.add (integrable_const 1)) (fun x => by
      dsimp
      nlinarith [sq_nonneg (‖u x‖ - 1)])
  rw [integral_add hi (integrable_const 1),integral_norm_sq,integral_const,
    smul_eq_mul,mul_one] at he
  exact he.trans (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) h 2) _)

theorem Rows.row (hk : Rows K B) (u : Lp E 2 μ) (x : X) :
    Integrable (fun y => K (x,y) (u y)) μ := by
  have h := (Lp.memLp u).integrable (by norm_num)
  refine (h.norm.const_mul B).mono' ?_ (ae_of_all _ (fun y => hk.bound (x,y) (u y)))
  exact (hk.meas.comp ((measurable_const.prodMk measurable_id).prodMk
    (Lp.stronglyMeasurable u).measurable)).aestronglyMeasurable

theorem Rows.average_bound (hk : Rows K B) {u : Lp E 2 μ} (hu : ‖u‖ ≤ M) (x : X) :
    ‖average μ K u x‖ ≤ B * (M ^ 2 + μ.real univ) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := (Lp.memLp u).integrable (by norm_num)
  have he := integral_mono (hk.row u x).norm (h.norm.const_mul B)
    (fun y => hk.bound (x,y) (u y))
  rw [integral_const_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left (field_l1 u hu) hk.pos)

theorem Rows.avg_mem (hk : Rows K B) (u : Lp E 2 μ) :
    MemLp (average μ K u) 2 μ := by
  have he : Measurable (fun p : X × X => K p (u p.2)) :=
    hk.meas.comp (measurable_id.prodMk ((Lp.stronglyMeasurable u).measurable.comp measurable_snd))
  exact MemLp.of_bound he.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable _
    (ae_of_all _ (hk.average_bound (u:=u) le_rfl))

theorem Rows.test (hk : Rows K B) (x : X) (v : E) :
    ∃ w : Lp E 2 μ, ∀ u : Lp E 2 μ, ⟪v,average μ K u x⟫ = ⟪u,w⟫ := by
  have hi : MemLp (fun y => K (x,y) v) 2 μ := by
    apply MemLp.of_bound _ (B * ‖v‖) (ae_of_all _ fun y => hk.bound (x,y) v)
    exact (hk.meas.comp ((measurable_const.prodMk measurable_id).prodMk
      measurable_const)).aestronglyMeasurable
  refine ⟨hi.toLp _,fun u => ?_⟩
  rw [average,← integral_inner (hk.row u x),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hi.coeFn_toLp] with y hy
  rw [hk.symm,hy]

def mixed (K : X × X → E → E) (v u : Lp E 2 μ) (p : X × X) :=
  ⟪v p.1,K p (u p.2)⟫

theorem Rows.mixed_integrable (hk : Rows K B) (v u : Lp E 2 μ) :
    Integrable (mixed K v u) (μ.prod μ) := by
  have hv := (Lp.memLp v).integrable (by norm_num)
  have hu := (Lp.memLp u).integrable (by norm_num)
  have he : Measurable (fun p : X × X => K p (u p.2)) :=
    hk.meas.comp (measurable_id.prodMk ((Lp.stronglyMeasurable u).measurable.comp measurable_snd))
  refine (hv.norm.mul_prod (hu.norm.const_mul B)).mono' ?_ ?_
  · exact (((Lp.stronglyMeasurable v).measurable.comp measurable_fst).inner he).aestronglyMeasurable
  filter_upwards with p
  rw [mixed,Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hk.bound _ _) (norm_nonneg _))

theorem Rows.pairing (hk : Rows K B) (v u : Lp E 2 μ) :
    (∫ p, mixed K v u p ∂μ.prod μ) = ⟪v,(hk.avg_mem u).toLp _⟫ := by
  rw [integral_prod _ (hk.mixed_integrable v u),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hk.avg_mem u).coeFn_toLp] with x hx
  rw [hx,average,← integral_inner (hk.row u x)]
  rfl

#print axioms Rows.test

end NonLocalLib.Kernel.BoundedAverage
