module

public import NonLocalLib.Application.F5ImproveRotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, Theorem 6.3 at an interface point fixed at the origin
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

-- claim: F5-t6-3@2
/-- Classical improvement of flatness at an interface point fixed at
the origin. The constants depend only on dimension. The new direction
is obtained by an orthogonal change of coordinates and can depend on
the minimizer. The proof uses the explicit contraction factor 1/2. -/
theorem slab_improvement (n : ℕ) [NeZero n] :
    ∃ η₀ ∈ Ioo (0:ℝ) 1, ∃ ε₀ > (0:ℝ), ∃ q₀ ∈ Ioo (0:ℝ) 1,
    ∀ ⦃b : OrthonormalBasis (Fin n) ℝ (Space n)⦄ ⦃E : Set (Space n)⦄
      ⦃e : Space n⦄ ⦃ε : ℝ⦄, MeasurableSet E → Minimal b (ball 0 1) E →
      Representative (ball 0 1) E → 0 ∈ frontier E → ‖e‖ = 1 → ε ≤ ε₀ → UnitBand E e ε →
      ∃ v : Space n, ‖v‖ = 1 ∧ (∃ U : Space n ≃ₗᵢ[ℝ] Space n, U e = v) ∧
      ∀ x ∈ frontier E, x ∈ ball 0 η₀ → |⟪v,x⟫| ≤ q₀*η₀*ε := by
  obtain ⟨L,hL,hs⟩ := slope_exists (radial_smooth (0:Space n) (1/4))
    (radial_compact _ (by norm_num))
  let D := errorFactor n L
  have hD : 0 < D := errorFactor_pos n hL
  have hη := shrink_bounds hD
  obtain ⟨d,hd,hh⟩ := two_radii n (show shrinkRadius D ∈ Ioc (0:ℝ) (1/16) from ⟨hη.1,hη.2.1⟩)
  refine ⟨shrinkRadius D,⟨hη.1,by linarith [hη.2.1]⟩,min d (1/(2*D)),
    lt_min hd (by positivity),1/2,⟨by norm_num,by norm_num⟩,?_⟩
  intro b E e ε he hm hrep h₀ hu hε hband
  obtain ⟨m⟩ := hm.approx he
  obtain ⟨hmass,hsmall⟩ := hh m he hrep h₀ hu (le_min_iff.mp hε).1 hband
  have hn := m.normal_size he h₀ hu hband hL hs (le_min_iff.mp hε).2 hmass
  have hp := flat_positive hu
  have hz := unormal ((half_pos hp).trans_le hn)
  refine ⟨unitNormal (m.newNormal e),hz,rotated hu hz,?_⟩
  intro x hx hx'
  have hv : ‖x‖ ≤ shrinkRadius D := by simpa using (mem_ball.mp hx').le
  exact shrink_estimate hD hp (hband.nn h₀) hn hv (m.normal_estimate he hrep h₀ hu hband
    hL hs hmass hsmall hx (hv.trans hη.2.1))

#print axioms slab_improvement

end NonLocalLib.Application.F5.ClassicalArea
