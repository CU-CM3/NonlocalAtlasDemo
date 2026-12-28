module

public import NonLocalLib.Application.H7FifthClock
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The two contour regions and their admissible symbols
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
open NonLocalLib.Application.H7
open NonLocalLib.Application.H9Continue
variable {L M J : ℂ → E} {μ : Measure ℝ}

def fullRegion (θ : ℝ) : Set ℂ :=
  {z | ∃ r φ : ℝ, 0 < r ∧ |φ| ≤ θ ∧ z = point r φ}

def finiteRegion (t R θ : ℝ) : Set ℂ :=
  {z | ∃ r φ : ℝ, OneSided.Path t R θ r φ ∧ z = point r φ}

theorem sector_slit (A : Narrow K d θ) : fullRegion θ ⊆ Complex.slitPlane := by
  rintro _ ⟨r,φ,hr,hp,rfl⟩
  rw [Complex.mem_slitPlane_iff_arg,arg_on_ray hr (hp.trans_lt A.limit)]
  exact ⟨(abs_lt.mp (hp.trans_lt A.limit)).2.ne,
    norm_ne_zero_iff.mp (by rw [point_norm hr.le];exact hr.ne')⟩

theorem sector_inv (A : Narrow K d θ) :
    ContinuousOn (fun z : ℂ => z⁻¹) (fullRegion θ) :=
  continuousOn_id.inv₀ fun _ h => (Complex.mem_slitPlane_iff_arg.mp (sector_slit A h)).2

theorem shift_cont (A : Narrow K d θ) (α : ℝ) :
    ContinuousOn (shift α) (fullRegion θ) :=
  continuousOn_id.cpow_const (fun _ h => sector_slit A h)

theorem shift_range (A : Narrow K d θ) (ha : 0 ≤ α) (ha' : α ≤ 1) :
    MapsTo (shift α) (fullRegion θ) {z | Wedge K z} := by
  rintro _ ⟨r,φ,hr,hp,rfl⟩
  exact A.power ha ha' hr hp

theorem digit_range (A : Narrow K d θ) (s : Sector τ t⁻¹ R θ)
    (p : spectral μ τ t R θ α) : MapsTo (digit μ τ) (finiteRegion t R θ) {z | Wedge K z} := by
  rintro _ ⟨r,φ,h,rfl⟩
  obtain ⟨D,hD,clk⟩ := clock_bound
  obtain ⟨_,u⟩ := A.strip s h
  exact ((p _ _ h).defect u A.slope.le A.small hD clk s.step A.size A.tilt).2.1

theorem digit_region (A : Narrow K d θ) (s : Sector τ t⁻¹ R θ)
    (p : spectral μ τ t R θ α) : ContinuousOn (digit μ τ) (finiteRegion t R θ) := by
  rintro _ ⟨r,φ,h,rfl⟩
  obtain ⟨_,u⟩ := A.strip s h
  exact (digit_cont u A.slope.le A.small (p _ _ h).support (p _ _ h).disc).continuousWithinAt

theorem clock_region (A : Narrow K d θ) (s : Sector τ t⁻¹ R θ) :
    ContinuousOn (fun z => clock z τ) (finiteRegion t R θ) := by
  rintro _ ⟨r,φ,h,rfl⟩
  obtain ⟨_,u⟩ := A.strip s h
  exact (clock_cont u).continuousWithinAt

omit [InnerProductSpace ℂ E] in
theorem region_whole (A : Narrow K d θ) (ht : 0 < t) {F : ℂ → E}
    (h : ContinuousOn F (fullRegion θ)) : onWhole F t⁻¹ θ := by
  constructor
  · intro φ hp
    have hc : Continuous (fun r => point r φ) := by unfold point; fun_prop
    exact h.comp hc.continuousOn fun r hr =>
      ⟨r,φ,(inv_pos.mpr ht).trans hr,ray_angle (pi_div_two_pos.trans A.angle).le hp,rfl⟩
  · exact h.comp (arc_cont _).continuousOn fun φ hp =>
      ⟨_,φ,inv_pos.mpr ht,abs_le.mpr hp,rfl⟩

omit [InnerProductSpace ℂ E] in
theorem region_paths (s : Sector τ t⁻¹ R θ) {F : ℂ → E}
    (h : ContinuousOn F (finiteRegion t R θ)) : onPaths F t⁻¹ R θ := by
  constructor
  · intro φ hp
    have hc : Continuous (fun r => point r φ) := by unfold point; fun_prop
    exact h.comp hc.continuousOn fun r hr => ⟨r,φ,ray_path s hr.1 hr.2 hp,rfl⟩
  · exact h.comp (arc_cont _).continuousOn fun φ hp => ⟨_,φ,arc_path s hp,rfl⟩

#print axioms digit_region
#print axioms shift_cont

end NonLocalLib.Application.H7.Fifth
