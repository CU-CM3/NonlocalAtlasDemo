module
public import NonLocalLib.Application.P19MeanPrice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Interior traces and energy do not depend on the representative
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

theorem traceAt.compare {x n p : Body d} (ho : IsOpen U) (hx : x ∈ U)
    (hv : w =ᵐ[volume.restrict U] u) (hw : traceAt w x n p) : traceAt u x n p := by
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  apply hw.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with r hr
  have hsub : half x n r ⊆ U := inter_subset_left.trans ((ball_subset_ball (le_of_lt hr)).trans hs)
  have eq : w =ᵐ[volume.restrict (half x n r)] u :=
    hv.filter_mono (ae_mono (Measure.restrict_mono_set _ hsub))
  exact congrArg (· / volume.real (ball x r))
    (integral_congr_ae (eq.mono fun y hy => congrArg (fun v => ‖v - p‖) hy))

theorem jumpSet_equal (ho : IsOpen U) (hv : w =ᵐ[volume.restrict U] u) :
    jumpSet U w = jumpSet U u := by
  have sub {v z : Body d → Body d} (he : v =ᵐ[volume.restrict U] z) :
      jumpSet U v ⊆ jumpSet U z := by
    rintro x ⟨hx,n,p,m,hn,hpm,hp,hm⟩
    exact ⟨hx,n,p,m,hn,hpm,hp.compare ho hx he,hm.compare ho hx he⟩
  exact Subset.antisymm (sub hv) (sub hv.symm)

theorem Deformation.same_energy (s : Deformation k U w) (hv : w =ᵐ[volume.restrict U] u)
    (B : OrthonormalBasis ι ℝ (Body d)) (a β : ℝ) (W : ℝ → ℝ) :
    ∃ t : Deformation k U u, fractureEnergy t B a β W = fractureEnergy s B a β W := by
  have he := jumpSet_equal s.domain hv
  refine ⟨⟨s.domain,s.integrable.congr hv,s.strain,s.density,s.carrier,s.normal,s.jump,
    s.inside,s.cover,he ▸ s.represents,s.measurable,?_,s.finite,?_⟩,?_⟩
  · intro x hx
    obtain ⟨p,m,hpm,hp,hm,hj⟩ := s.traces x hx
    exact ⟨p,m,hpm,hp.compare s.domain (s.inside hx) hv,hm.compare s.domain (s.inside hx) hv,hj⟩
  · intro e he' φ hφ hc ht
    rw [← s.weak e he' φ hφ hc ht]
    congr 1
    apply integral_congr_ae
    filter_upwards [hv] with y hy
    rw [hy]
  · simp only [fractureEnergy,he]

#print axioms traceAt.compare
#print axioms jumpSet_equal
#print axioms Deformation.same_energy

end NonLocalLib.Application.P19.IntegralGeometry
