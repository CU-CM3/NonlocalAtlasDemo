module

public import NonLocalLib.Application.E5ParabolicGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise transfer of local bounds and two-time oscillation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open NonLocalLib.Kernel ImplicitFlow
open E6EulerSpatial E6EulerWeakStep
open E6Continue.Linear E6StepMoment
open E6MildTests E6Conservation E12Energy E5Tests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x y z : E}
    {a b e j s t h k d c p m w l A B C D L M K H α β δ κ θ ε q r R : ℝ}
    {u v f g φ ψ : E → ℝ}
local notation "dim" => finrank ℝ E
local notation "α₁" => exponent E 1
local notation "bond" => jumps μ 1 c
variable {G P T : Energy (jumps μ 1 c)} {D₁ W₀ W₁ : E → ℝ}

variable {U V : ℕ → E → ℝ} {n i l₀ : ℕ} {τ : ℝ}

variable {b' t₀ t₁ α₀ ξ : ℝ}

variable {F G₀ : E → ℝ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem Realized.closed_on (hr : Realized μ u F) {O : Set E} {C : Set ℝ}
    (ho : IsOpen O) (hc : IsClosed C) (hx : x ∈ O)
    (hu : ∀ᵐ x ∂μ, x ∈ O → u x ∈ C) : F x ∈ C := by
  let T := Oᶜ ×ˢ (univ : Set ℝ) ∪ (univ : Set E) ×ˢ C
  have ht : IsClosed T := (ho.isClosed_compl.prod isClosed_univ).union (isClosed_univ.prod hc)
  have he : T ∈ ae (μ.map (fun y => (y,u y))) := by
    apply (mem_ae_map_iff (measurable_id.prodMk hr.meas).aemeasurable ht.measurableSet).mpr
    filter_upwards [hu] with y hy
    by_cases hj : y ∈ O
    · exact .inr ⟨mem_univ _,hy hj⟩
    exact .inl ⟨hj,mem_univ _⟩
  rcases Measure.support_subset_of_isClosed ht he (hr.point x) with h|h
  · exact (h.1 hx).elim
  exact h.2

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem Realized.range (hr : Realized μ u F) (x : E)
    (hu : ∀ᵐ x ∂μ, u x ∈ Icc (0:ℝ) A) : F x ∈ Icc (0:ℝ) A :=
  hr.closed_on isOpen_univ isClosed_Icc (mem_univ x) (hu.mono fun _ hy _ => hy)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem Narrow.points (hn : Narrow μ z R L u v) (hF : Realized μ u F) (hG : Realized μ v G₀)
    (hx : x ∈ ball z R) (hy : y ∈ ball z R) :
    dist (F x) (G₀ y) ≤ L := by
  obtain ⟨S,hS,h⟩ := hn
  apply hF.closed_on isOpen_ball (isClosed_closedBall (x:=G₀ y) (ε:=L)) hx
  filter_upwards [hS] with w hw
  intro hw'
  rw [mem_closedBall,dist_comm]
  apply hG.closed_on isOpen_ball (isClosed_closedBall (x:=u w) (ε:=L)) hy
  filter_upwards [hS] with a ha ha'
  rw [mem_closedBall,dist_comm]
  exact h w hw hw' a ha ha'

#print axioms Narrow.points

end NonLocalLib.Application.E5Parabolic
