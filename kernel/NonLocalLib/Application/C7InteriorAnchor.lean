module

public import NonLocalLib.Application.C7InteriorDirections
public import NonLocalLib.Application.C7InteriorEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · Recover a field from its projections using the exterior condition
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7.Interior
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open C7Weighted C7Tripods C7Tails

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open C7Fubini

variable {s r a b : ℝ} {k : E → ℝ} {u v : Fields E E} {Ω Λ : Set E}


theorem directions_field [Nontrivial E] (w : E) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Fields E E,
      IntegrableOn (fun z => ‖ax z u‖^2) (ball w ρ) ∧
      c * ‖u‖^2 ≤ ∫ z in ball w ρ, ‖ax z u‖^2 := by
  obtain ⟨c,hc,H⟩ := directions w hρ
  refine ⟨c,hc,fun u => ?_⟩
  let F (z x : E) := ⟪unit z,u x⟫^2
  let μ := (volume : Measure E).restrict (ball w ρ)
  have : IsFiniteMeasure μ := by exact ⟨by simp [μ,measure_ball_lt_top]⟩
  have hi : Integrable (Function.uncurry F) (μ.prod volume) := by
    refine ((sq_int u).1.comp_snd μ).mono_nonneg ?_
      (Eventually.of_forall fun p => sq_nonneg _) (Eventually.of_forall fun p => axial_bound _ _)
    have hm := (Lp.stronglyMeasurable u).measurable
    unfold Function.uncurry F unit
    fun_prop
  have he : (fun z => ‖ax z u‖^2) = fun z => ∫ x, F z x := by
    funext z
    rw [← (sq_int (ax z u)).2]
    apply integral_congr_ae
    filter_upwards [ax_ae z u] with x hx
    simp only [hx,F,Real.norm_eq_abs,sq_abs]
  rw [he]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [← (sq_int u).2,← integral_const_mul,integral_integral_swap hi]
  exact integral_mono ((sq_int u).1.const_mul _) hi.integral_prod_right (fun x => H (u x))

theorem nstep (u : Fields E V) (z : E) (n : ℕ) :
    ‖diff (n • z) u‖ ≤ n * ‖diff z u‖ := by
  induction n with
  | zero => simp [diff_apply,tr_zero]
  | succ n ih =>
    have he : diff ((n+1) • z) u = tr (n • z) (diff z u) + diff (n • z) u := by
      simp only [succ_nsmul,diff_apply,map_sub,tr_tr]
      abel
    rw [he,Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ) * _)]
    exact (norm_add_le _ _).trans (by rw [LinearIsometry.norm_map]; exact add_le_add le_rfl ih)

theorem supported_shift (hu : Supported Ω u) {R : ℝ} (hR : Ω ⊆ ball 0 R)
    (z h : E) (hh : 2*R ≤ ‖h‖) : ‖ax z u‖ ≤ ‖diff h (ax z u)‖ := by
  apply Lp.norm_le_norm_of_ae_le
  have hz : ∀ᵐ x : E, x ∉ Ω → ax z u x = 0 := by
    filter_upwards [hu,ax_ae z u] with x hx he
    intro ho
    rw [he,hx ho,inner_zero_right]
  filter_upwards [hz,diff_ae h (ax z u),
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hz] with x hx he ht
  by_cases hmem : x ∈ Ω
  · have ho : x+h ∉ Ω := by
      intro ha
      have h₁ := hR hmem
      have h₂ := hR ha
      rw [mem_ball,dist_zero_right] at h₁ h₂
      have h₃ := norm_sub_le (x+h) x
      rw [add_sub_cancel_left] at h₃
      linarith
    rw [he,ht ho,zero_sub,norm_neg]
  rw [hx hmem,norm_zero]
  exact norm_nonneg _

end NonLocalLib.Application.C7.Interior
