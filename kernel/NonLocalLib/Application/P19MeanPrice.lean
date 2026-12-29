module
public import NonLocalLib.Application.P19ChordPrice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The upper direction in the elastic and surface identification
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
variable {ι : Type*} [Fintype ι]

def Deformation.screenCost (s : Deformation k U w) (a β : ℝ) (e : Body d)
    (z : Screen e) :=
  ENNReal.ofReal a * s.lineSquare e z + ENNReal.ofReal β * encounters e s.carrier z

theorem Deformation.mean_price [NeZero d] (s : Deformation k U w) (hd : d = k+1)
    (hk : 0 < k) (B : OrthonormalBasis ι ℝ (Body d)) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hr : 0 < radialMass d W) :
    (∫⁻ ξ, ∫⁻ z, s.screenCost a β (direction q ξ) z ∂volume
      ∂bondMeasure d (normalization d) W) = fractureEnergy s B a β W := by
  have hn := normalization_nonneg d
  have hb : 0 ≤ β := L.profile.cap.le
  let := weight_finite d hn L.cap L.bound
  have hm : Measurable (fun ξ => ENNReal.ofReal a * s.axialSquare (direction q ξ)) :=
    measurable_const.mul (s.axial_meas q)
  have h (ξ : Body d) : (∫⁻ z, s.screenCost a β (direction q ξ) z) =
      ENNReal.ofReal a * s.axialSquare (direction q ξ) + ENNReal.ofReal β *
        total (direction q ξ) s.carrier := s.mean_budget (dir_unit hq ξ) a β
  simp_rw [h]
  rw [lintegral_add_left hm,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    s.cover.covered.bond_area hd hk hq hn L.meas L.nonneg L.bound,
    ← mul_assoc,← ENNReal.ofReal_mul hb]
  unfold Deformation.axialSquare
  have ho := omega_pos d
  rw [bulk_strain B s.density L.meas L.nonneg L.bound hr hn hq,
    ← mul_assoc,← ENNReal.ofReal_mul L.initial.le,s.area_eq,normalization,
    omega_eq (finrank_euclideanSpace_fin ..),
    show β * ((omega d)⁻¹ * (radialMass d W * (2 * omega k))) =
      2 * omega k / omega d * β * radialMass d W by rw [div_eq_mul_inv]; ring,
    show a * ((omega d)⁻¹ * (omega d * radialMass d W) / (d+2:ℝ)) =
      a * radialMass d W / (d+2:ℝ) by field_simp]
  rfl

/-- The lower integral of the one-dimensional energies is bounded by
the actual bulk and jump terms, on an arbitrary open body. -/
theorem Deformation.price_le [NeZero d] (s : Deformation k U w) (hd : d = k+1)
    (hk : 0 < k) (B : OrthonormalBasis ι ℝ (Body d)) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hr : 0 < radialMass d W) :
    price hq U W a β w ≤ fractureEnergy s B a β W := by
  rw [← s.mean_price hd hk B hq L hr]
  unfold price Projection.insideCost
  refine screen_upper (direction_meas q) (dir_unit hq) ?_
  refine Eventually.of_forall fun ξ => ?_
  filter_upwards [s.chord_upper hd hq L.initial L.profile.cap ξ] with z hz
  exact Eventually.of_forall hz

#print axioms Deformation.mean_price
#print axioms Deformation.price_le

end NonLocalLib.Application.P19.IntegralGeometry
