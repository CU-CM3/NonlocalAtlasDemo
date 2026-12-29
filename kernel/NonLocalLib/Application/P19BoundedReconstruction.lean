module
public import NonLocalLib.Application.P19SectionTheorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · From bounded sectional data to special deformation and the nonlocal lower bound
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


-- claim: P19-t6-8@1
/-- The reverse implication with an essential bound on the displacement.
Local test distributions, finite measures, absence of a residual singular
part, integrable strain and jump geometry are all conclusions. The unrestricted
L¹ statement in Theorem 6.8 does not include this bound. -/
theorem bounded_sbd (hd : d = k+1) (ho : IsOpen U) (hi : IntegrableOn w U)
    (hs : BasisData U w B) (hM : 0 ≤ M)
    (hb : ∀ᵐ x ∂volume.restrict U, ‖w x‖ ≤ M) : SBD k U w :=
  sbd_of_landing hd ho hi hs (bounded_lifting hd ho hi hs hM hb)

-- claim: P19-t6-4@2
/-- Positive radial moment, finite lower limit, and a bounded approximating
sequence. In particular the limit is not assumed to be a special deformation.
The strain and geometric jump set are constructed in the proof. -/
theorem nonlocal_reconstruction (hdim : d = k+1) (hk : 0 < k)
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
    (hL : liminf (fun n => (longitudinal hq).potential U (normalization d) W f (δ n) (z n)) atTop < ∞) :
    (∀ᵐ x ∂volume.restrict U, ‖w x‖ ≤ M) ∧
      ∃ s : Deformation k U w, fractureEnergy s (axes d) a β W ≤
      liminf (fun n => (longitudinal hq).potential U (normalization d) W f (δ n) (z n)) atTop := by
  obtain ⟨hbound,hi,B,hs⟩ := nonlocal_sections hq hK hj hJ hc hf ha hr ht hU hb hd hdl hw hz hu hv hM hzM hp hrm hL
  obtain ⟨s⟩ := (one_dimensional_restrictions hdim hk hU hi B).1.mp hs
  exact ⟨hbound,s,sbd_lower s (axes d) hdim hk hq hK hj hJ hc hf ha hr ht hU hb hd hdl hw hz hu hv hM hzM hp⟩

#print axioms bounded_sbd
#print axioms nonlocal_reconstruction

end NonLocalLib.Application.P19.BoundedDeformation
