module
public import NonLocalLib.Application.P19TestedMotion
public import NonLocalLib.Application.P19WorkInterior
public import NonLocalLib.Kernel.InitialWorkBound
public import NonLocalLib.Kernel.EnergyLiminf
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · All-time work on arbitrary bounded open domains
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

-- claim: P19-t5-3@2
/-- Revised (5.11), with the price of both bond orientations.
The initial zero extension has finite Griffith energy on a neighbourhood.
No regularity or chord condition on the boundary of U is required.
The same weakly continuous velocity realizes every time, including the endpoints. -/
theorem pointwise_work [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (H : Law f df a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (ho : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hinit : lefm k O (zeroOutside u₀) a β W < ∞)
    (dim : 2 ≤ d) (hp : ∀ r, p.value r = f (r^2)) (hρ : 0 < ρ) (hT : 0 < T)
    (hload : ∀ t ∈ Icc 0 T, HasDerivWithinAt load (dload t) (Icc 0 T) t)
    (hder : ContinuousOn dload (Icc 0 T))
    (hg : ∀ n, (g n).J = W)
    (hs : ∀ n, NonLocalLib.Application.P18P19.BondFlow.Classical ρ T load
      (Cohesive.gradient dim (g n) hU.measurableSet p) u₀ v₀ (X n) (V n))
    (hdl : Tendsto (fun n => (g n).ε) atTop (𝓝 0))
    (hM : 0 ≤ M) (hX : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ z ∂volume.restrict U, ‖X n t z‖ ≤ M)
    (hy : ∀ t ∈ Icc 0 T, Tendsto (fun n => X n t) atTop (𝓝 (y t))) :
    y 0 = u₀ ∧
    charged k u₀ a β W < ∞ ∧ (∀ t ∈ Icc 0 T, charged k (y t) a β W < ∞) ∧
    ∃ z : ℝ → SliceField U (Body d), z 0 = v₀ ∧
      (∀ q : SliceField U (Body d), ContinuousOn (fun r => ⟪z r,q⟫) (Icc 0 T)) ∧
      (∀ ψ dψ : ℝ → SliceField U (Body d), ContinuousOn dψ (Icc 0 T) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (dψ t) (Icc 0 T) t) → ψ 0 = 0 → ψ T = 0 →
        (∫ t in Icc (0 : ℝ) T, ⟪z t,ψ t⟫) = -(∫ t in Icc (0 : ℝ) T, ⟪y t,dψ t⟫)) ∧
      ∀ t ∈ Icc 0 T,
        (∀ c < ‖z t‖^2, ∀ᶠ n in atTop, c < ‖V n t‖^2) ∧
        (charged k (y t) a β W).toReal + ρ / 2 * ‖z t‖ ^ 2 - ⟪load t,y t⟫ ≤
          (charged k u₀ a β W).toReal + ρ / 2 * ‖v₀‖ ^ 2 - ⟪load 0,u₀⟫ -
            ∫ s in (0 : ℝ)..t, ⟪dload s,y s⟫ := by
  let q := axes d 0
  have hq : ‖q‖ = 1 := (axes d).norm_eq_one _
  have h₀ := fun n => (hs n).1
  have hv := fun n => (hs n).2.1
  have hm := fun n => Cohesive.motion dim hU.measurableSet hρ (hs n)
  have hc : ContinuousOn load (Icc 0 T) := fun t h => (hload t h).continuousWithinAt
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hy₀ : y 0 = u₀ := tendsto_nhds_unique (hy 0 h0)
    (tendsto_const_nhds.congr' (.of_forall fun n => (h₀ n).symm))
  have hu₀ : ∀ᵐ z ∂volume.restrict U, ‖u₀ z‖ ≤ M := by
    have h := hX 0 0 h0
    rwa [h₀ 0] at h
  obtain ⟨G,hG⟩ := bounded_trajectories hU hM hy hX
  obtain ⟨w,hw⟩ := has_version hU hM hu₀
  have hs₀ : lefm k O (zeroOutside u₀) a β W = charged k u₀ a β W :=
    split_extension hd hk hq L hin hU hb ho hB hi hM hw hinit
  have hz : charged k u₀ a β W < ∞ := hs₀.symm.trans_lt hinit
  have heq (n) (v : SliceField U (Body d)) := force_price L hq dim hp (hg n) hU v
  have hE := outer_lefm_limit hd hk hq L hin hU hb ho hB hi (fun n => (g n).radius) hdl hM hu₀
  rw [hs₀] at hE
  have hr : Tendsto (fun n => Cohesive.potential dim (g n) p u₀) atTop
      (𝓝 (charged k u₀ a β W).toReal) := by
    refine ((ENNReal.tendsto_toReal hz.ne).comp hE).congr' (.of_forall fun n => ?_)
    have h := (hm n).nonneg 0 h0
    rw [h₀ n] at h
    simp only [Function.comp_apply,← heq n, ENNReal.toReal_ofReal h]
  have hi' := fun (c : ℝ) (h : (charged k u₀ a β W).toReal < c) =>
    hr.eventually (gt_mem_nhds h)
  obtain ⟨C,hC,he⟩ := initialWorkBound hρ hc hm h₀ hv hi'
  have ha := tested_motion L H hU hb hq dim hp hρ hc hg hs hC.le he
  have hl (t) (ht : t ∈ Icc 0 T) :
      charged k (y t) a β W < ∞ ∧
      (∀ c < (charged k (y t) a β W).toReal, ∀ᶠ n in atTop,
        c < Cohesive.potential dim (g n) p (X n t)) := by
    have hle : lefm k O (zeroOutside (y t)) a β W ≤
        liminf (fun n => ENNReal.ofReal (Cohesive.potential dim (g n) p (X n t))) atTop := by
      rw [zero_lefm hd hk hq L hin hU ho hB hM (hG t ht)]
      simp_rw [heq]
      exact outer_lower L hq hU ho hB (fun n => (g n).radius) hdl hM (hG t ht) (hy t ht)
    have hn := fun n => (hm n).nonneg t ht
    have hu (n) : Cohesive.potential dim (g n) p (X n t) ≤ C :=
      (le_add_of_nonneg_right (mul_nonneg (half_pos hρ).le (sq_nonneg _))).trans (he n t ht)
    have hf := (real_energy hn hu hle).1
    have hs' : lefm k O (zeroOutside (y t)) a β W = charged k (y t) a β W :=
      split_extension hd hk hq L hin hU hb ho hB hi hM (hG t ht) hf
    rw [← hs']
    exact ⟨hf,below_liminf hle hn⟩
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (SliceField U (Body d)) := inferInstance
  exact ⟨hy₀,hz,fun t ht => (hl t ht).1,continuousWork hT (interior_dense hU hb) ha hρ
    hload hder hm he h₀ hv hi' hy (fun x => (charged k x a β W).toReal)
    (fun t ht => (hl t ht).2)⟩

#print axioms pointwise_work

end NonLocalLib.Application.P19.IntegralGeometry
