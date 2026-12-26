module

public import NonLocalLib.Application.F5SlabThin
public import NonLocalLib.Application.F5SlabLower
public import NonLocalLib.Application.F5SlabUpper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, sharp area comparison on an arbitrarily thin slab
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

variable {K G I : Set (Space n)}
open NonLocalLib.Application.F5Density (Boundary)

theorem flat_threshold [NeZero n] (hε : 0 < ε) :
    ∃ δ ∈ Ioo (0:ℝ) 1, ∀ {b : OrthonormalBasis (Fin n) ℝ X} {E Ω : Set X}
      {x e : X} {r : ℝ} (m : Approx b Ω E), MeasurableSet E → ‖e‖ = 1 → 0 < r →
      closedBall x r ⊆ Ω → Boundary x E → Flat E x e r δ →
      |m.ratioArea x r - flatCost e| ≤ ε := by
  obtain ⟨L,hL,hb⟩ := slope_bound
  obtain ⟨M,hM,hM'⟩ := roofSlope_bound
  obtain ⟨δ,hd,hh⟩ := thin_choice n hM hL hε
  refine ⟨δ,hd,?_⟩
  intro b E Ω x e r m he hu hr ho hx hf
  obtain ⟨h₁,h₂⟩ := hh x e hu r hr
  have hi := m.upper_flat he hM hM' hu hd.1 hr ho hf
  have hlo : (∫ y, outward x e r y) ≤ m.area (radial x r) + ∫ y, charge x e r δ M y := by
    rcases top_choice hf with h|h
    · exact m.calibration he hM hM' hu hr ho h
        (low_of_mass hf h (h₁.trans_le (m.phase_volume he hL hb hr ho hx)))
    rw [← m.area_reverse he (radial_weight x hr)]
    exact (m.reverse he).calibration he.compl hM hM' hu hr ho h
      (low_of_mass hf.compl h (h₁.trans_le
        ((m.reverse he).phase_volume he.compl hL hb hr ho (complement_boundary hx))))
  have heq := plane_integral x (-e) hr
  rw [flatCost_eq (show ‖-e‖ = 1 by simpa using hu) hu] at heq
  rw [Approx.ratioArea,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,
    le_div_iff₀ (pow_pos hr n),div_le_iff₀ (pow_pos hr n)]
  constructor <;> linarith [plane_integral x e hr,mul_le_mul_of_nonneg_left hi hr.le,
    mul_le_mul_of_nonneg_left hlo hr.le]

#print axioms flat_threshold

end NonLocalLib.Application.F5.ClassicalArea
