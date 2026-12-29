module
public import NonLocalLib.Application.P19InitialDerivative
public import NonLocalLib.Application.P19CohesiveWork
public import NonLocalLib.Kernel.HalfLineLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · One-sided constitutive data for vector dynamics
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
open NonLocalLib.Kernel.BondPassage
variable {ξ : Body d} {L : Body d → ℝ} {μ : Measure (Body d)}
    {φ : Body d → Body d} {df : ℝ → ℝ}
variable {z : ℕ → SliceField U (Body d)} {t : ℝ}
open NonLocalLib.Kernel.TimeProbes
variable {Ψ dΨ d₂Ψ : ℝ → SliceField U (Body d)} {Φ : ℝ → Body d → Body d}
  {G : ℝ → Body d → Body d →L[ℝ] Body d} {F : ℝ × Body d → Body d}

theorem material_from_half_line (L : Material W f K a β)
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hp : ∀ r, p.value r = f (r^2)) :
    Material W (extend f) K a β ∧ Law (extend f) (materialSlope f) a β ∧
      ∀ r, p.value r = extend f (r^2) := by
  have H := Law.of_halfLine L.concave hf L.initial L.start L.stop
  refine ⟨⟨L.cap,L.meas,L.bound,L.nonneg,H.concave,?_,?_,L.initial,H.linear,H.tail⟩,H,?_⟩
  · intro t ht
    rw [NonLocalLib.Kernel.SliceLimit.extend,max_eq_right ht.le]
    exact L.positive t ht
  · exact fun t ht => (H.derivative t ht).continuousWithinAt
  · intro r
    rw [hp,NonLocalLib.Kernel.SliceLimit.extend,max_eq_right (sq_nonneg _)]

/-- No condition on the shape of the boundary. The only price to be
finite at time zero is that of the actual zero extension. -/
theorem extension_family [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (ho : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hinit : lefm k O (zeroOutside u₀) a β W < ∞)
    (dim : 2 ≤ d) (hp : ∀ r, p.value r = f (r^2)) (hρ : 0 < ρ) (hT : 0 ≤ T)
    (hload : ContinuousOn load (Icc 0 T))
    (hg : ∀ n, (g n).J = W)
    (hs : ∀ n, NonLocalLib.Application.P18P19.BondFlow.Classical ρ T load
      (Cohesive.gradient dim (g n) hU.measurableSet p) u₀ v₀ (X n) (V n))
    (hM : 0 ≤ M) (hX : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ z ∂volume.restrict U, ‖X n t z‖ ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ∀ t ∈ Icc 0 T, Horizon.PD (g n).ε W f (X n t) ≤ C ∧
      NonLocalLib.Kernel.Trajectory.total ρ (Cohesive.potential dim (g n) p) (X n) (V n) t ≤ C := by
  have hu₀ : ∀ᵐ z ∂volume.restrict U, ‖u₀ z‖ ≤ M := by
    have h := hX 0 0 ⟨le_rfl,hT⟩
    rwa [(hs 0).1] at h
  obtain ⟨C,hC,h⟩ := time_from_extension hd hk L hin hU hb ho hB hi hM hu₀ hinit dim hp hρ hload v₀
  exact ⟨C,hC,fun n => h (g n) (hg n) _ _ (hs n)⟩

#print axioms material_from_half_line
#print axioms extension_family

end NonLocalLib.Application.P19.IntegralGeometry
