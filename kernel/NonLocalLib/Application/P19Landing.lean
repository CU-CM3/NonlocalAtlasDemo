module
public import NonLocalLib.Kernel.GenuineGeometry
public import NonLocalLib.Application.P19TraceResult
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The remaining geometric implication is localized to jumps on the basis lines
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


theorem exact_carrier (hd : d = k+1) (ho : IsOpen U) (hi : IntegrableOn w U) :
    ∃ T : TraceCarrier k U w, T.set = jumpSet U w := by
  have hd' : Module.finrank ℝ (Body d) = k+1 := by simpa [Body] using hd
  obtain ⟨R,hR⟩ := genuine_geometry hd' ho hi
  exact ⟨⟨jumpSet U w,R.N,fun x => R.pos x - R.neg x,fun _ hx => hx.1,hR,
    (by rfl),R.plus.sub R.minus,fun x hx => ⟨R.pos x,R.neg x,(R.data x hx).2.1,
      (R.data x hx).2.2.1,(R.data x hx).2.2.2,rfl⟩⟩,rfl⟩

-- claim: P19-t6-8@1
/-- Conditional reverse direction. No surface geometry or measure decomposition
is assumed. The additional premise is that true scalar jumps on almost every
basis line are genuine ambient jumps. That lifting step remains to be proved. -/
theorem sbd_of_landing (hd : d = k+1) (ho : IsOpen U) (hi : IntegrableOn w U)
    (hs : BasisData U w B) (hj : Carries U w B (jumpSet U w)) : SBD k U w := by
  obtain ⟨T,he⟩ := exact_carrier hd ho hi
  exact sbd_of_landed_jumps hd ho hi hs T (by rwa [he])

-- claim: P19-t6-4@2
/-- Lower bound conditional on positive radial mass and the jump lifting
implication for the extracted basis. The geometric charts, strain and
integrability of the jump term are constructed rather than assumed. -/
theorem nonlocal_lower_of_landing (hdim : d = k+1) (hk : 0 < k)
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
    (hlift : ∀ B, BasisData U w B → Carries U w B (jumpSet U w)) :
    (∀ᵐ x ∂volume.restrict U, ‖w x‖ ≤ M) ∧
      ∃ s : Deformation k U w, fractureEnergy s (axes d) a β W ≤
      liminf (fun n => (longitudinal hq).potential U (normalization d) W f (δ n) (z n)) atTop := by
  obtain ⟨hbound,hi,B,hs⟩ := nonlocal_sections hq hK hj hJ hc hf ha hr ht hU hb hd hdl hw hz hu hv hM hzM hp hrm hL
  obtain ⟨s⟩ := sbd_of_landing hdim hU hi hs (hlift B hs)
  exact ⟨hbound,s,sbd_lower s (axes d) hdim hk hq hK hj hJ hc hf ha hr ht hU hb hd hdl hw hz hu hv hM hzM hp⟩

#print axioms exact_carrier
#print axioms sbd_of_landing
#print axioms nonlocal_lower_of_landing

end NonLocalLib.Application.P19.BoundedDeformation
