module

public import NonLocalLib.Application.F5ScaleAddition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Changes on null sets preserve the variational inequalities
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.FlatScale
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ : ℝ} {E Ω F : Set (Space n)}
    {e x y p q : Space n} {i j k m : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol


theorem energy_eq (s : ℝ) (Ω : Set X) (h : ∀ᵐ z ∂vol, z ∈ E ↔ z ∈ F) :
    perimeter s Ω E = perimeter s Ω F := by
  apply lintegral_congr_ae
  have h₁ : ∀ᵐ z : X × X ∂π₂, z.1 ∈ E ↔ z.1 ∈ F := Measure.quasiMeasurePreserving_fst.ae h
  have h₂ : ∀ᵐ z : X × X ∂π₂, z.2 ∈ E ↔ z.2 ∈ F := Measure.quasiMeasurePreserving_snd.ae h
  filter_upwards [h₁,h₂] with z hx hy
  simp [pairs,indicator,hx,hy]

theorem min_eq (ho : MeasurableSet Ω) (he : MeasurableSet E)
    (hm : Minimal s Ω E) (h : ∀ᵐ z ∂vol, z ∈ E ↔ z ∈ F) : Minimal s Ω F := by
  refine ⟨by rw [← energy_eq s Ω h]; exact hm.1,?_⟩
  intro A ha
  let G := A ∩ Ω ∪ E \ Ω
  have hg : G ∈ admissible Ω E :=
    ⟨(ha.1.inter ho).union (he.diff ho),fun z hz => by simp [G,hz]⟩
  have heq : ∀ᵐ z ∂vol, z ∈ G ↔ z ∈ A := by
    filter_upwards [h] with z hz
    by_cases ht : z ∈ Ω
    · simp [G,ht]
    simp [G,ht,hz,ha.2 z ht]
  change perimeter s Ω F ≤ perimeter s Ω A
  rw [← energy_eq s Ω h,← energy_eq s Ω heq]
  exact hm.2 hg

theorem boundary_eq (h : ∀ᵐ z ∂vol, z ∈ E ↔ z ∈ F) (b : q ∈ edge E) : q ∈ edge F := by
  intro r hr
  have a : vol (E ∩ ball q r) = vol (F ∩ ball q r) := measure_congr (by
    filter_upwards [h] with z hz
    simp [hz])
  have a' : vol (Eᶜ ∩ ball q r) = vol (Fᶜ ∩ ball q r) := measure_congr (by
    filter_upwards [h] with z hz
    simp [hz])
  rw [← a,← a']
  exact b r hr

theorem value_eq (s t : ℝ) (q : X) (h : ∀ᵐ z ∂vol, z ∈ E ↔ z ∈ F) :
    truncated s t E q = truncated s t F q := by
  apply integral_congr_ae
  filter_upwards [h] with z hz
  simp [Curvature.phase,hz]

end NonLocalLib.Application.F5.FlatScale
