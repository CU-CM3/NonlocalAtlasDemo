module

public import NonLocalLib.Application.F5ChartFlat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Changing negligible data before taking a sequence of blow-ups
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Chart
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale Passage
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

open NonLocalLib.Application.F5Stability
variable {u : ℕ → ℝ}

theorem transfer_minimum (he : NullMeasurableSet E vol)
    (hm : ∀ G : Set X, NullMeasurableSet G vol →
      (∀ z ∉ Ω, z ∈ G ↔ z ∈ E) → perimeter s Ω E ≤ perimeter s Ω G)
    (ho : MeasurableSet Ω) (eq : ∀ᵐ z ∂vol, z ∈ E ↔ z ∈ F) :
    IsMinOn (perimeter s Ω) (admissible Ω F) F := by
  intro A ha
  let G := A ∩ Ω ∪ E \ Ω
  have hg : NullMeasurableSet G vol :=
    (ha.1.inter ho).nullMeasurableSet.union (he.diff ho.nullMeasurableSet)
  have hv : ∀ᵐ z ∂vol, z ∈ G ↔ z ∈ A := by
    filter_upwards [eq] with z hz
    by_cases ht : z ∈ Ω
    · simp [G,ht]
    simp [G,ht,hz,ha.2 z ht]
  change perimeter s Ω F ≤ perimeter s Ω A
  rw [← energy_eq s Ω eq,← energy_eq s Ω hv]
  exact hm G hg (fun z hz => by simp [G,hz])

theorem transfer_blowups (hu : Tendsto u atTop atTop)
    (eq : ∀ᵐ z ∂vol, z ∈ E ↔ z ∈ F)
    (h : localL1 (fun j => u j • E) Ω) : localL1 (fun j => u j • F) Ω := by
  intro r hr
  apply (h r hr).congr'
  filter_upwards [hu.eventually (eventually_gt_atTop 0)] with j hj
  apply measure_congr
  filter_upwards [((vol).quasiMeasurePreserving_smul (inv_ne_zero hj.ne')).ae eq] with z hz
  change (u j)⁻¹ • z ∈ E ↔ (u j)⁻¹ • z ∈ F at hz
  simp only [mem_inter_iff,mem_symmDiff,mem_smul_set_iff_inv_smul_mem₀ hj.ne',hz]

end NonLocalLib.Application.F5.Chart
