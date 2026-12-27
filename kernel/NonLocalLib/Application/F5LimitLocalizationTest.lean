module

public import NonLocalLib.Application.F5LimitAnchor
public import NonLocalLib.Application.F5LimitProbe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Making a strict upper contact in the ambient space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Passage
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : H →ₗᵢ[ℝ] Space n} {u : Space n → ℝ}

theorem Frame.project (m : Frame e L) (p : H) (z : X) :
    ∃ y : H, L y = shadow e (z-L p) ∧ L (p+y) = shadow e z ∧
      ‖y‖ ≤ ‖z-L p‖ := by
  obtain ⟨y,hy⟩ := m.onto _ (perpendicular m.unit (z-L p))
  refine ⟨y,hy,?_,?_⟩
  · rw [map_add,hy,shadow,shadow,inner_sub_right,m.perp,sub_zero]
    abel
  rw [← L.norm_map y,hy]
  exact shadow_bound m.unit _

theorem Frame.test (m : Frame e L) {p b : H} (hb : 0 < B)
    (hu : ∀ z, u z = u (shadow e z))
    (ha : Planar.Above (u ∘ L) p b B) :
    ∃ r > (0:ℝ), ∀ z ∈ closedBall (L p) r,
      adjusted u (L p) (L b) B z ≤ u (L p) - B*‖z-L p‖^2 := by
  obtain ⟨δ,hδ,hw⟩ := Metric.eventually_nhds_iff.mp ha
  refine ⟨δ/2,by positivity,fun z hz => ?_⟩
  rw [mem_closedBall,dist_eq_norm] at hz
  obtain ⟨y,hy,hy',hn⟩ := m.project p z
  have h := hw (y:=y) (by rw [dist_zero_right]; linarith)
  simp only [Function.comp_apply,hy',← hu z] at h
  have eq : ⟪b,y⟫ = ⟪L b,z-L p⟫ := by
    rw [← L.inner_map_map,hy,shadow,inner_sub_right,real_inner_smul_right,
      real_inner_comm e (L b),m.perp,mul_zero,sub_zero]
  rw [eq] at h
  have hi := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hb.le
  unfold adjusted
  linarith

end NonLocalLib.Application.F5.Passage
