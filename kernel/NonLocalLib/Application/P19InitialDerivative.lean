module
public import NonLocalLib.Application.P19ExtensionTime
public import NonLocalLib.Application.P19TestedMotion
public import NonLocalLib.Kernel.PreparedVelocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Strong initial velocity from the extension energy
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

/-- Time zero for (5.1). The right derivative of the limiting displacement
is identified in the L² norm. The fixed initial field supplies the
upper comparison; for moving times we use the lower bound on varying
fields. No convergence of accelerations is imposed. -/
theorem strong_initial [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (H : Law f df a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (ho : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hinit : lefm k O (zeroOutside u₀) a β W < ∞)
    (dim : 2 ≤ d) (hp : ∀ r, p.value r = f (r^2)) (hρ : 0 < ρ) (hT : 0 ≤ T)
    (hload : ContinuousOn load (Icc 0 T))
    (hg : ∀ n, (g n).J = W)
    (hs : ∀ n, NonLocalLib.Application.P18P19.BondFlow.Classical ρ T load
      (Cohesive.gradient dim (g n) hU.measurableSet p) u₀ v₀ (X n) (V n))
    (hdl : Tendsto (fun n => (g n).ε) atTop (𝓝 0))
    (hM : 0 ≤ M) (hX : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ z ∂volume.restrict U, ‖X n t z‖ ≤ M)
    {j : ℕ → ℕ} (hy : TendstoUniformlyOn (X ∘ j) y atTop (Icc 0 T)) :
    HasDerivWithinAt y v₀ (Icc 0 T) 0 := by
  let q := axes d 0
  have hq : ‖q‖ = 1 := (axes d).norm_eq_one _
  have hu₀ : ∀ᵐ z ∂volume.restrict U, ‖u₀ z‖ ≤ M := by
    have h := hX 0 0 ⟨le_rfl,hT⟩
    rwa [(hs 0).1] at h
  obtain ⟨C,hC,h⟩ := time_from_extension hd hk L hin hU hb ho hB hi hM hu₀ hinit dim hp hρ hload v₀
  have he := fun n t ht => (h (g n) (hg n) _ _ (hs n) t ht).2
  have hm := fun n => Cohesive.motion dim hU.measurableSet hρ (hs n)
  have ha := tested_motion L H hU hb hq dim hp hρ hload hg hs hC.le he
  have hE := outer_lefm_limit hd hk hq L hin hU hb ho hB hi (fun n => (g n).radius) hdl hM hu₀
  have heq (n) (v : SliceField U (Body d)) := force_price L hq dim hp (hg n) hU v
  have hr : Tendsto (fun n => Cohesive.potential dim (g n) p u₀) atTop
      (𝓝 (lefm k O (zeroOutside u₀) a β W).toReal) := by
    refine ((ENNReal.tendsto_toReal hinit.ne).comp hE).congr' (.of_forall fun n => ?_)
    have hn : 0 ≤ Cohesive.potential dim (g n) p u₀ := integral_nonneg fun _ => p.nonneg _
    simp only [Function.comp_apply,← heq n,ENNReal.toReal_ofReal hn]
  refine prepared_derivative hT hρ hload hm he (interior_dense hU hb) ha
    (fun n => (hs n).1) (fun n => (hs n).2.1) hr ?_ hy
  intro l v hl hv _
  obtain ⟨w,hw⟩ := has_version hU hM hu₀
  refine below_liminf (v := fun n => Cohesive.potential dim (g (l n)) p (v n)) ?_
    (fun n => integral_nonneg fun _ => p.nonneg _)
  simp_rw [heq]
  rw [zero_lefm hd hk hq L hin hU ho hB hM hw]
  exact outer_lower L hq hU ho hB (fun n => (g (l n)).radius) (hdl.comp hl) hM hw hv

#print axioms strong_initial

end NonLocalLib.Application.P19.IntegralGeometry
