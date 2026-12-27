module

public import NonLocalLib.Application.E6CylinderTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The global discrete energy inequality including the initial time
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

open E6Mild (Resolver)
open E6StepMoment NonLocalLib.Kernel ContractiveExtension ImplicitFlow
open E6Continue.Clock (mu mu_pos)
open E6EulerContinuity (Limit)

variable {X H : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] Base ν} {J : Resolver ν} {Z : ℝ → bounded ν → H}
    {U : ℝ≥0 → bounded ν → bounded ν} {m h c B : ℝ} {hm : 0 < m}

def series {X H : Type*} [MeasurableSpace X] {ν : Measure X} [NormedAddCommGroup H]
    (J : Resolver ν) (Z : ℝ → bounded ν → H) (h : ℝ) (f : bounded ν) : ℕ → H
  | 0 => 0
  | i+1 => Z h ((J h)^[i] f)

def fieldAt (J : Resolver ν) (Z : ℝ → bounded ν → H) (h : ℝ) (f : bounded ν) (t : ℝ) :=
  series J Z h f (index h t)

def gridAt (J : Resolver ν) (h : ℝ) (f : bounded ν) (t : ℝ) :=
  (J h)^[index h t] f

variable [IsFiniteMeasure ν]

theorem Scheme.discharge (S : Scheme T hm c J Z) (hh : 0 < h) (f : bounded ν) :
    h*c*‖Z h f‖^2 + storage ν m (J h f).val ≤ storage ν m f.val := by
  have h₁ := E6Continue.potential_int hm (J h f)
  have h₂ := E6Continue.potential_int hm f
  have he := S.eqn h hh f (Z h f)
  rw [S.trace h hh f,real_inner_self_eq_norm_sq,L2.inner_def] at he
  have hb : (∫ x, potential m ((J h f).val x) - potential m (f.val x) ∂ν) ≤
      -(h*c)*‖Z h f‖^2 := by
    rw [← he]
    apply integral_mono_ae (h₁.sub h₂) (L2.integrable_inner _ _)
    filter_upwards [Lp.coeFn_sub (data (J h f)) (data f),
      data_ae (J h f),data_ae f,state_ae hm (J h f)] with x hx hy hz hw
    simp only [Real.inner_apply,hx,Pi.sub_apply,hy,hz,hw]
    exact ImplicitFlow.support hm _ _
  rw [integral_sub h₁ h₂] at hb
  unfold storage
  linarith only [hb]

theorem Scheme.accumulate (S : Scheme T hm c J Z) (hh : 0 < h) (f : bounded ν) (N : ℕ) :
    c*(∑ i ∈ Finset.range N, h*‖Z h ((J h)^[i] f)‖^2) +
      storage ν m ((J h)^[N] f).val ≤ storage ν m f.val := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Function.iterate_succ_apply']
    linarith only [ih,S.discharge hh ((J h)^[n] f)]

theorem Scheme.integral (S : Scheme T hm c J Z) (hh : 0 < h) (f : bounded ν) :
    Integrable (fun t => ‖fieldAt J Z h f t‖^2) ∧
    (∫ t, ‖fieldAt J Z h f t‖^2) ≤ storage ν m f.val / c := by
  let V := fun t => ‖fieldAt J Z h f t‖^2
  let I := fun n : ℕ => Ioc (0:ℝ) (n*h)
  have hr (N : ℕ) := rows (V := V) (b := fun i => ‖Z h ((J h)^[i] f)‖^2) hh
    (fun i t ht => by unfold V; rw [fieldAt,(index_succ hh).mpr ht,series]) N
  have hm' : StronglyMeasurable (fieldAt J Z h f) := samples hh _
  apply E6Continue.bounded_ae (f := fun n => (I n).indicator V)
    (K := fun _ => storage ν m f.val / c)
  · exact fun n => (integrable_indicator_iff measurableSet_Ioc).mpr (hr n).1
  · exact fun n t => indicator_nonneg (fun _ _ => sq_nonneg _) t
  · intro n
    rw [integral_indicator measurableSet_Ioc,(hr n).2,le_div_iff₀ S.positive,mul_comm]
    exact (le_add_of_nonneg_right (E6Continue.storage_nn hm ((J h)^[n] f))).trans
      (S.accumulate hh f n)
  · exact tendsto_const_nhds
  · exact hm'.norm.measurable.pow_const _
  apply Eventually.of_forall
  intro t
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (index h t)] with n hn
  rcases lt_or_ge 0 t with ht|ht
  · have hb : t ≤ n*h := (div_le_iff₀ hh).mp (Nat.ceil_le.mp hn)
    exact (indicator_of_mem (show t ∈ I n from ⟨ht,hb⟩) V).symm
  rw [indicator_of_notMem (show t ∉ I n from fun h => ht.not_gt h.1)]
  simp only [fieldAt,index_zero hh ht,series,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow]

theorem Scheme.path (S : Scheme T hm c J Z) (hh : 0 < h) (f : bounded ν) :
    MemLp (fieldAt J Z h f) 2 volume :=
  (memLp_two_iff_integrable_sq_norm
    (samples hh (series J Z h f)).aestronglyMeasurable).mpr (S.integral hh f).1

end NonLocalLib.Application.E6Cylinder
