module
public import NonLocalLib.Application.P19ComputedMatches
public import NonLocalLib.Application.P19NonlocalData
public import NonLocalLib.Application.P19SBDLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Conditional reconstruction and the unconditional diffuse strain from nonlocal energies
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Application.BoundedTest
variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {p q : Body d}
  {φ ψ : Body d → ℝ}
open NonLocalLib.Kernel.Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {e ξ : Body d} {r : ℝ}
variable {J A : Set (Body d)} {B : Module.Basis (Fin d) ℝ (Body d)}
variable {h : BD U w}
open NonLocalLib.Kernel.SliceLimit (leftSide rightSide jumps)
variable {k : ℕ}
variable {T : TraceCarrier k U w}

open NonLocalLib.Application.P19Slicing
variable {q : Body d} {K a β M : ℝ} {W f : ℝ → ℝ} {δ : ℕ → ℝ}
  {z : ℕ → Body d → Body d}


theorem sbd_of_landed_jumps (hd : d = k+1) (ho : IsOpen U) (hi : IntegrableOn w U)
    (hs : BasisData U w B) (T : TraceCarrier k U w)
    (hj : Carries U w B T.set) : SBD k U w :=
  sbd_of_traces hd ho hi hs T hj (T.matches hd ho hi hs)

-- claim: P19-t6-4@2
/-- A genuine integrable symmetric strain and a Borel null carrier for the remaining
part. Neither rectifiability of this carrier nor SBD membership is asserted here. -/
theorem nonlocal_strain [NeZero d] (hq : ‖q‖ = 1)
    (hK : 0 ≤ K) (hj : Measurable W) (hJ : ∀ t ∈ Ico (0:ℝ) 1, W t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 β))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hw : Measurable w) (hz : ∀ n, Measurable (z n))
    (hu : MemLp w 2 (volume.restrict U))
    (hv : Tendsto (fun n => eLpNorm (z n - w) 2 (volume.restrict U)) atTop (𝓝 0))
    (hM : 0 ≤ M) (hzM : ∀ n, ∀ᵐ x ∂volume.restrict U, ‖z n x‖ ≤ M)
    (hp : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ W t)
    (hrm : 0 < radialMass d W)
    (hL : liminf (fun n => (longitudinal hq).potential U (normalization d) W f (δ n) (z n)) atTop < ∞) :
    (∀ᵐ x ∂volume.restrict U, ‖w x‖ ≤ M) ∧ ∃ (g : BD U w) (J : Set (Body d))
      (E : Body d → Body d →L[ℝ] Body d),
      MeasurableSet J ∧ J ⊆ U ∧ volume J = 0 ∧
      Integrable E volume ∧ (∀ x p q, ⟪E x p,q⟫ = ⟪E x q,p⟫) ∧
      ∀ p q, g.entry p q = (g.entry p q).restrict J +
          volume.withDensityᵥ (fun x => ⟪E x p,q⟫) := by
  obtain ⟨hbound,hi,B,hs⟩ := nonlocal_sections hq hK hj hJ hc hf ha hr ht hU hb hd hdl hw hz hu hv hM hzM hp hrm hL
  obtain ⟨J,E,h1,h2,h3,_,h4,h5,h6⟩ := basis_strain hU hi hs
  exact ⟨hbound,bd_of_basis hU hi B hs,J,E,h1,h2,h3,h4,h5,h6⟩

theorem nonlocal_lower_of_geometry (hdim : d = k+1) (hk : 0 < k)
    [NeZero d] (hq : ‖q‖ = 1)
    (hK : 0 ≤ K) (hj : Measurable W) (hJ : ∀ t ∈ Ico (0:ℝ) 1, W t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 β))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hw : Measurable w) (hz : ∀ n, Measurable (z n))
    (hu : MemLp w 2 (volume.restrict U))
    (hv : Tendsto (fun n => eLpNorm (z n - w) 2 (volume.restrict U)) atTop (𝓝 0))
    (hM : 0 ≤ M) (hzM : ∀ n, ∀ᵐ x ∂volume.restrict U, ‖z n x‖ ≤ M)
    (hp : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ W t)
    (hrm : 0 < radialMass d W)
    (hL : liminf (fun n => (longitudinal hq).potential U (normalization d) W f (δ n) (z n)) atTop < ∞)
    (T : TraceCarrier k U w)
    (hgeom : ∀ B, BasisData U w B → Carries U w B T.set) :
    (∀ᵐ x ∂volume.restrict U, ‖w x‖ ≤ M) ∧
      ∃ s : Deformation k U w, fractureEnergy s (axes d) a β W ≤
      liminf (fun n => (longitudinal hq).potential U (normalization d) W f (δ n) (z n)) atTop := by
  obtain ⟨hbound,hi,B,hs⟩ := nonlocal_sections hq hK hj hJ hc hf ha hr ht hU hb hd hdl hw hz hu hv hM hzM hp hrm hL
  obtain ⟨s⟩ := sbd_of_landed_jumps hdim hU hi hs T (hgeom B hs)
  exact ⟨hbound,s,sbd_lower s (axes d) hdim hk hq hK hj hJ hc hf ha hr ht hU hb hd hdl hw hz hu hv hM hzM hp⟩

#print axioms sbd_of_landed_jumps
#print axioms nonlocal_strain
#print axioms nonlocal_lower_of_geometry

end NonLocalLib.Application.P19.BoundedDeformation
