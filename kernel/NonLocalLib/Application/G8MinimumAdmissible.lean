module

public import NonLocalLib.Application.G8MinimumTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single prescribed trace makes the weighted gradient coercive
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}

local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
local notation "𝓕" => Lp E 2 m

structure Region (Ω : Set E) : Prop where
  isOpen : IsOpen Ω
  bounded : Bornology.IsBounded Ω
  connected : IsPreconnected Ω
  inward : Inward Ω

namespace Scale
variable (W : Scale μ Ω)

variable [Nontrivial E] [μ.IsAddHaarMeasure] {z : E}

theorem control_value (D : Region Ω) (Z : W.Site z) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : W.graph, W.evaluate Z x = 0 →
      ‖x.val.1‖^2 ≤ K * ‖x.val.2‖^2 := by
  have hz := Z.localWeight
  have hx : z ∈ Ω := hz.interior (mem_ball_self hz.positive)
  have h := cover (μ := μ) D.isOpen D.bounded D.connected D.inward hx hz.positive hz.interior
  obtain ⟨L,hL,H⟩ := anchored hz.interior h
  let c := decayC μ Z.a Z.L * Z.R^(Z.a+2)
  refine ⟨L * (|c| + (W.lower⁻¹)^2),by positivity,?_⟩
  intro x ht
  have hw := W.weighted x.property
  have hm := zero_mass hz hw Z.large ht hz.positive le_rfl
  rw [W.graph_energy] at hm
  rw [sq_real,mul_assoc,add_mul]
  exact (H _ _ hw.toH1).trans (mul_le_mul_of_nonneg_left (add_le_add
    (hm.trans (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg _)))
    (W.grad_norm x.val.2)) hL)

theorem anchored_bound (D : Region Ω) (Z : W.Site z) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : W.graph, W.evaluate Z x = 0 →
      ‖x‖ ≤ C * ‖x.val.2‖ := by
  obtain ⟨K,hK,H⟩ := W.control_value D Z
  refine ⟨Real.sqrt (K+1),by positivity,?_⟩
  intro x hx
  change max ‖x.val.1‖ ‖x.val.2‖ ≤ _
  rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt (K+1) * ‖x.val.2‖ by positivity)]
  rw [mul_pow,Real.sq_sqrt (by positivity),add_mul,one_mul]
  exact max_le (Real.le_sqrt_of_sq_le ((H x hx).trans (le_add_of_nonneg_right (sq_nonneg _))))
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (by positivity)))

end Scale

end NonLocalLib.Application.G8.Balls.Variational
