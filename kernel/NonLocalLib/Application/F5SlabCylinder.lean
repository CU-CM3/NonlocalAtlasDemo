module

public import NonLocalLib.Application.F5SlabUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, Theorem 6.4 in the interior cylinder, with the original direction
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

theorem interior_gain (n : ℕ) [NeZero n] :
    ∃ ε₀ ∈ Ioc (0:ℝ) (1/1000), ∀ ⦃b : OrthonormalBasis (Fin n) ℝ (Space n)⦄
      ⦃E : Set (Space n)⦄ ⦃e : Space n⦄ ⦃ε : ℝ⦄,
      MeasurableSet E → Minimal b (ball 0 1) E → Representative (ball 0 1) E →
      0 ∈ frontier E → ‖e‖ = 1 → ε ≤ ε₀ → UnitBand E e ε →
      ∀ x ∈ frontier E, ‖x‖ ≤ 51/100 → |⟪e,x⟫| ≤ (1-improvement n)*ε := by
  obtain ⟨d,hd,η,_,hη,hq⟩ := uniform_ratio n
  obtain ⟨s,hs,hw⟩ := mid_limit n
  refine ⟨min (min d s) (1/1000),⟨lt_min (lt_min hd hs) (by norm_num),min_le_right _ _⟩,?_⟩
  intro b E e ε he hm hrep h₀ hu hε hband x hx hn
  obtain ⟨m⟩ := hm.approx he
  have hb := hrep 0 (mem_ball_self one_pos) h₀
  have hε' := le_min_iff.mp (le_min_iff.mp hε).1
  obtain ⟨z,hz,hzx,hz'⟩ := hw m he hb hu hband hε'.2 hn hx
  have hlow (v : Space n) (hv : ‖v‖ = 1) (h : UnitBand E v ε) :
      improvement n * ε ≤ planeHeight v ε x :=
    lower_at_point m he hrep h₀ hv h hx hz hn hzx hz' (hη v hv)
      (hq m he hrep hv h hε'.1 hn hx) (hq m he hrep hv h hε'.1 (by linarith) hz)
  have h₁ := hlow e hu hband
  have h₂ := hlow (-e) (by simpa using hu) hband.neg
  rw [plane_neg] at h₂
  unfold planeHeight at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

-- claim: F5-t6-4@2
/-- The interior-cylinder reading of Theorem 6.4. Both slab widths
are measured from the origin along the same unit vector e. The
horizontal projection is x minus its component parallel to e. All
points in the conclusion are restricted to the minimizing ball. -/
theorem cylinder_narrowing (n : ℕ) [NeZero n] :
    ∃ ε₀ > (0:ℝ), ∃ ν ∈ Ioo (0:ℝ) 1, ∀ ⦃b : OrthonormalBasis (Fin n) ℝ (Space n)⦄
      ⦃E : Set (Space n)⦄ ⦃e : Space n⦄ ⦃ε : ℝ⦄,
      MeasurableSet E → Minimal b (ball 0 1) E → Representative (ball 0 1) E →
      0 ∈ frontier E → ‖e‖ = 1 → ε ≤ ε₀ → UnitBand E e ε →
      ∀ x ∈ frontier E, x ∈ ball 0 1 → ‖x - ⟪e,x⟫ • e‖ ≤ 1/2 →
      |⟪e,x⟫| ≤ (1-ν)*ε := by
  obtain ⟨ε₀,hε₀,h⟩ := interior_gain n
  refine ⟨ε₀,hε₀.1,improvement n,improvement_range n,?_⟩
  intro b E e ε he hm hrep h₀ hu hε hband x hx hi hh
  apply h he hm hrep h₀ hu hε hband x hx
  have hs := norm_le_norm_sub_add x (⟪e,x⟫ • e)
  rw [norm_smul,Real.norm_eq_abs,hu,mul_one] at hs
  linarith [hband x hi hx,hε₀.2]

#print axioms interior_gain
#print axioms cylinder_narrowing

end NonLocalLib.Application.F5.ClassicalArea
