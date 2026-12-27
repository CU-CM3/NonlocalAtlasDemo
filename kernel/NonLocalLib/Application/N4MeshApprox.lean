module

public import NonLocalLib.Application.N4MeshCellMass
public import NonLocalLib.Application.N4MeshInterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Near support and pointwise interpolation error
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s p L A B h C R r t ε : ℝ} {u v f g : E → ℝ} {Ω K : Set E} {x y z a : E}


structure Regular (L B : ℝ) (f : E → ℝ) : Prop where
  nn : 0 ≤ L
  lip : ∀ x y, |f x-f y| ≤ L*dist x y
  bdd : ∀ x, |f x| ≤ B

theorem Test.regular (hf : Test Ω f) : ∃ L B, Regular L B f := by
  obtain ⟨L,hL⟩ := hf.smooth.lipschitzWith_of_hasCompactSupport hf.compact (by simp)
  obtain ⟨B,hB⟩ := hf.compact.exists_bound_of_continuous hf.smooth.continuous
  exact ⟨L,B,L.coe_nonneg,fun x y => by simpa [Real.dist_eq] using hL.dist_le_mul x y,
    fun x => by simpa using hB x⟩

theorem Test.out (hf : Test Ω f) (hx : x ∉ Ω) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport (mt (@hf.inside x) hx)

variable [MeasurableSpace E] {μ : Measure E}

structure Approx (μ : Measure E) (L B h : ℝ) (f v : E → ℝ) : Prop where
  meas : Measurable v
  bdd : ∀ x, |v x| ≤ B
  reach : ∀ x, v x ≠ 0 → ∃ y ∈ tsupport f, dist x y ≤ h
  err : ∀ᵐ x ∂μ, |f x-v x| ≤ L*h

omit [NormedSpace ℝ E] in
theorem Approx.support (hv : Approx μ L B h f v) :
    tsupport v ⊆ cthickening h (tsupport f) := by
  apply closure_minimal _ isClosed_cthickening
  intro x hx
  obtain ⟨y,hy,hl⟩ := hv.reach x hx
  exact mem_cthickening_of_dist_le _ y _ _ hy hl

omit [NormedSpace ℝ E] in
theorem Approx.out (hv : Approx μ L B h f v)
    (hi : cthickening h (tsupport f) ⊆ Ω) (hx : x ∉ Ω) : v x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hx (hi (hv.support h)))

end NonLocalLib.Application.N4.Conforming
