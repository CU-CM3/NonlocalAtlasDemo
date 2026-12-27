module

public import NonLocalLib.Application.E6ChamberLoss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonnegative smooth competitors above a nonnegative whole-space trace
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E5Harmonic E6Continue E6Continue.Spectral E5Physical Module
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {u v : Space E → ℝ} {f g w : E → ℝ}
    {P Q : Bulk (volume : Measure E)} {A D : Layer.Dir E hσ}
    {W : Sobolev E hσ} {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω

open E6Mild E6MildTests E5Tests
variable {L : Approximation W w}

theorem majorants (hδ : 0 < δ) (hr : Represents w W) (hw : ∀ᵐ x, 0 ≤ w x) :
    ∃ (a : ℕ → E6Cylinder.tests (univ : Set E)) (b : ℕ → ℝ) (V : ℕ → Layer.Dir E hσ),
      (∀ n z, 0 ≤ (a n).val z + b n) ∧
      (∀ n, Match (interior volume univ hσ (a n)) (V n)) ∧
      Tendsto V atTop (𝓝 (Layer.extension E hσ W)) ∧
      ∀ᵐ x : E, Tendsto (fun n => foot (a n).val x + b n) atTop (𝓝 (w x + δ)) := by
  obtain ⟨L⟩ := approximate hr
  let a := fun n => L.a n - removed L δ n
  let b := fun n => L.d n - debt δ (L.d n) + δ
  choose V hv _ using fun n => core_global (show Core univ (a n).val from (a n).property) hσ
  have eq n z : (a n).val z + b n = (L.a n).val z + L.d n -
      debt δ ((L.a n).val z + L.d n) + δ := by
    change (L.a n).val z - piece δ (L.d n) ((L.a n).val z) + b n = _
    unfold piece b
    ring
  refine ⟨a,b,V,fun n z => by rw [eq]; exact floor_nonneg hδ _,hv,?_,?_⟩
  · have hx : Tendsto (fun n => V n - L.Z n) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine (negative_loss hδ hw L).congr' (Eventually.of_forall fun n => ?_)
      have hm : Match (interior volume univ hσ (a n)) (V n) := hv n
      dsimp only
      rw [← hm.dist (L.grad n)]
      unfold a
      rw [map_sub,sub_right_comm,sub_self,zero_sub,norm_neg]
    simpa only [zero_add,sub_add_cancel] using hx.add L.tend
  filter_upwards [L.point,hw] with x hx hz
  have ht := (hx.sub (((debt_smooth δ).continuous.tendsto _).comp hx)).add_const δ
  rw [debt_zero hδ hz,sub_zero] at ht
  exact ht.congr' (Eventually.of_forall fun n => (eq n (base x)).symm)

end NonLocalLib.Application.E6Cylinder.Trajectories
