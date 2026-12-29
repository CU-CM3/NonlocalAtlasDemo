module
public import NonLocalLib.Application.P19BoundaryCost
public import NonLocalLib.Application.P19ZeroBulk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Exact cost of extending an SBD deformation by zero
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {d k : ℕ} {D U O : Set (Body d)} {w u : Body d → Body d}
variable {q e : Body d} {W f : ℝ → ℝ} {K a β M ε : ℝ} {δ : ℕ → ℝ}
open NonLocalLib.Application.P19.BoundedDeformation NonLocalLib.Application.P19
variable {x u₀ v₀ : SliceField U (Body d)}

theorem Deformation.bulk_inside [NeZero d] (s : Deformation k O w)
    (hd : d = k + 1) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hi : U ⊆ O) (hz : ∀ x ∉ U, w x = 0) :
    ENNReal.ofReal (a * radialMass d W / (d+2:ℝ)) * strainMass (axes d) O s.strain =
    ENNReal.ofReal (a * radialMass d W / (d+2:ℝ)) * strainMass (axes d) U s.strain := by
  have hr := (positive_moment_iff L.meas L.nonneg L.bound).mpr hin
  have ho := omega_pos d
  have ha : 0 ≤ a / omega d := div_nonneg L.initial.le ho.le
  have he : (a / omega d) * (omega d * radialMass d W) / (d+2:ℝ) =
      a * radialMass d W / (d+2:ℝ) := by field_simp
  rw [← he,← bulk_strain (axes d) s.density L.meas L.nonneg L.bound hr ha hq,
    ← bulk_strain (axes d) (s.density.mono_set hi) L.meas L.nonneg L.bound hr ha hq]
  exact lintegral_congr fun ξ => s.zero_bulk hd (dir_unit hq ξ) hU hi hz

theorem split_lefm [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hw : Measurable w) (hM : 0 ≤ M) (hm : ∀ x, ‖w x‖ ≤ M)
    (hz : ∀ x ∉ U, w x = 0) (hs : SBD k O w) :
    lefm k O w a β W = lefm k U w a β W + boundaryCost k U w β W := by
  obtain ⟨s⟩ := hs
  obtain ⟨t,ht⟩ := s.localize hU (subset_closure.trans hi)
  rw [lefm_eq_fracture hd hk hq L hin hO hB hw hM hm s,
    lefm_eq_fracture hd hk hq L hin hU hb hw hM hm t]
  unfold fractureEnergy boundaryCost
  rw [ht,s.bulk_inside hd hq L hin hU (subset_closure.trans hi) hz,
    surface_split k hU hi hz,mul_add,add_assoc]

#print axioms Deformation.bulk_inside
#print axioms split_lefm

end NonLocalLib.Application.P19.IntegralGeometry
