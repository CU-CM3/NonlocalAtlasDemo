module

public import NonLocalLib.Application.P5TestSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P5 · Form and compactness on the precise test closure

The two coordinates are displacement and weighted projected jump. Identify
the latter pairing with the physical bilinear form before solving for the
displacement.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P5

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.BondMinimum

variable {d : ℕ} {Ω U : Set (V d)} {ρ : ℝ → ℝ}

structure Region (Ω U : Set (V d)) (ρ : ℝ → ℝ) : Prop where
  domain : IsOpen Ω
  bounded : Bornology.IsBounded Ω
  measurable : MeasurableSet U
  compact : IsCompact (closure U)
  inside : closure U ⊆ Ω
  kernel : Measurable ρ
  nonneg : ∀ r, 0 ≤ r → 0 ≤ ρ r
  moment : LocallyIntegrable (fun z : V d => ‖z‖ ^ 2 * ρ ‖z‖) volume
  mass : PositiveMass d ρ

def Singular (d : ℕ) (ρ : ℝ → ℝ) :=
  Tendsto (fun ε : ℝ => ε ^ 2 /
    (∫ z in ball (0:V d) ε, ‖z‖ ^ 2 * ρ ‖z‖)) (𝓝[>] 0) (𝓝 0)

def paired (ρ : ℝ → ℝ) (u v : H Ω) : ℝ :=
  ∫ x, ∫ y, ρ ‖y-x‖ * ⟪u x - u y, projection (x,y)⟫ *
    ⟪v x - v y, projection (x,y)⟫ ∂fieldMeasure Ω ∂fieldMeasure Ω

theorem Region.identify (h : Region Ω U ρ) (u v : admissible Ω U ρ) :
    ⟪strain Ω U ρ u,strain Ω U ρ v⟫ = paired ρ (disp Ω U ρ u) (disp Ω U ρ v) := by
  apply add_left_cancel (a:=⟪disp Ω U ρ u,disp Ω U ρ v⟫)
  exact (energy_inner Ω h.kernel h.nonneg).2.2.1 u.val v.val

theorem Region.squared (h : Region Ω U ρ) (u : admissible Ω U ρ) :
    ‖strain Ω U ρ u‖ ^ 2 = energy ρ (disp Ω U ρ u) := by
  apply add_left_cancel (a:=‖disp Ω U ρ u‖ ^ 2)
  rw [← norm_split]
  exact (hilbertGraph Ω ρ h.nonneg).2.2.2 u.val

theorem Region.coercive (h : Region Ω U ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖ ^ 2 ≤ ‖strain Ω U ρ u‖ ^ 2 := by
  obtain ⟨C,_,hc,_,hb⟩ := fixed_interior h.domain h.bounded h.measurable h.compact h.inside
    h.kernel h.nonneg h.moment h.mass
  refine ⟨(C+1)⁻¹,by positivity,?_⟩
  intro u
  rw [inv_mul_le_iff₀ (by positivity : 0 < C+1),norm_split,h.squared]
  have hi : ‖disp Ω U ρ u‖ ^ 2 ≤ C * energy ρ (disp Ω U ρ u) := (hb _ (stays u)).1
  linarith only [hi]

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem Region.compact_disp (h : Region Ω U ρ) (hr : Singular d ρ) :
    CompactThrough (X:=admissible Ω U ρ) (Z:=H Ω) (disp Ω U ρ) := by
  intro v M hv
  exact compact_embedding h.domain h.bounded h.compact h.inside h.kernel h.nonneg h.moment
    h.mass hr (fun n => (v n).val) (fun n => stays (v n)) hv

end NonLocalLib.Application.P5
