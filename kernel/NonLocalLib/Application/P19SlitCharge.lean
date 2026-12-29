module
public import NonLocalLib.Application.P19SlitPotential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Jumps across an interior slit carry the full surface density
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
open NonLocalLib.Application.P18P19.BondFlow NonLocalLib.Kernel.Trajectory
variable {x u₀ v₀ : SliceField U (Body d)} {ρ T B C : ℝ} {load dload y : ℝ → SliceField U (Body d)}
variable {l : Radial} {p : Profile} {g : ℕ → Radial} {X V : ℕ → ℝ → SliceField U (Body d)}

theorem slit_surface (k : ℕ) (hU : IsOpen U) (hi : U ⊆ D) :
    surface k (Body d) (jumpSet D w) = surface k (Body d) (jumpSet U w) +
      surface k (Body d) (jumpSet univ w ∩ (D \ U)) := by
  have he : jumpSet D w \ U = jumpSet univ w ∩ (D \ U) := by
    ext y
    exact ⟨fun h => ⟨⟨mem_univ _,h.1.2⟩,h.1.1,h.2⟩,
      fun h => ⟨⟨h.2.1,h.1.2⟩,h.2.2⟩⟩
  rw [jumpSet_inside w hi,inter_comm U,← he]
  exact (measure_inter_add_sdiff _ hU.measurableSet).symm

-- claim: P19-t6-5@2
/-- When the filled body has finite energy, the cost splits into interior
energy, full density for actual jumps across the slit, and half density
for boundary jumps of the zero extension on the outer body. -/
theorem slit_charge [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hi : U ⊆ D) (h : U =ᵐ[volume] D) (hM : 0 ≤ M) (hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M)
    (hf : lefm k D (⇑x) a β W < ∞) :
    bodyLimit k (transportField (Measure.restrict_congr_set h) x) a β W =
      lefm k U (⇑x) a β W +
        ENNReal.ofReal (2 * omega k / omega d * β * radialMass d W) *
          surface k (Body d) (jumpSet univ (zeroOutside x) ∩ (D \ U)) +
        boundaryCost k D (zeroOutside x) β W / 2 := by
  obtain ⟨w,hw⟩ := has_version hU hM hx
  have he : ⇑x =ᵐ[volume.restrict D] w := by
    rw [← Measure.restrict_congr_set h]
    exact hw.2.2.2.symm
  have hj : jumpSet univ (zeroOutside x) = jumpSet univ w :=
    jumpSet_equal isOpen_univ (by simpa only [Measure.restrict_univ] using zero_rep hU hw)
  have hz : jumpSet univ (zeroOutside (transportField (Measure.restrict_congr_set h) x)) =
      jumpSet univ (zeroOutside x) :=
    jumpSet_equal isOpen_univ (by simpa only [Measure.restrict_univ] using (transport_support h x).symm)
  rw [bodyLimit,transport_rep,lefm_congr he,lefm_congr hw.2.2.2.symm]
  rw [lefm_congr he] at hf
  obtain ⟨s⟩ := sbd_of_lefm hf
  obtain ⟨t,ht⟩ := s.localize hU hi
  have hq := (axes d).norm_eq_one 0
  rw [lefm_eq_fracture hd hk hq L hin hD hb hw.1 hM hw.2.2.1 s,
    lefm_eq_fracture hd hk hq L hin hU (hb.subset hi) hw.1 hM hw.2.2.1 t]
  unfold fractureEnergy boundaryCost
  rw [ht,s.bulk_inside hd hq L hin hU hi hw.2.1,slit_surface k hU hi,hz,hj,mul_add]
  simp only [add_assoc]

#print axioms slit_surface
#print axioms slit_charge

end NonLocalLib.Application.P19.IntegralGeometry
