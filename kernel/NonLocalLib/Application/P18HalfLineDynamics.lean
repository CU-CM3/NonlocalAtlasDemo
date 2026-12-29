module
public import NonLocalLib.Application.P18DiskAlong
public import NonLocalLib.Application.P18DiskUniform
public import NonLocalLib.Kernel.HalfLineLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the one-sided material data to the wave balance
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondPassage
open NonLocalLib.Kernel.FractureScale NonLocalLib.Kernel.Trajectory
open NonLocalLib.Application.P18P19.BondFlow
variable {U S : Set (Body 2)} {φ : Body 2 → ℝ} {G : Body 2 → Body 2} {q : Body 2}
variable {f p J : ℝ → ℝ} {a b K C M B ε T ρ t : ℝ} {δ : ℕ → ℝ}
variable {u v g : SliceField U ℝ} {z : ℕ → SliceField U ℝ}
variable {load : ℝ → SliceField U ℝ}
  {u₀ v₀ : SliceField U ℝ} {D : ℕ → Set (Body 2)}
  {X V A R : ℕ → ℝ → SliceField U ℝ}
variable {Y Ψ dΨ d₂Ψ : ℝ → SliceField U ℝ} {Φ : ℝ → Body 2 → ℝ}
  {Γ : ℝ → Body 2 → Body 2}
open NonLocalLib.Kernel.TimeProbes

-- claim: P18-t3-4@1
/-- From the half-line hypotheses (1.2) alone on the material, the physical
equation and any displacement limit as in Theorem 3.1. The gradient is
obtained here; the same one works for (4.40), (4.41) and (3.10).
No microscopic convergence or crack geometry assumption is used. -/
theorem antiplane_dynamics (hcf : ConcaveOn ℝ (Ici 0) f) (hf : ContDiffOn ℝ 1 f (Ici 0))
    (ha : 0 < a) (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a))
    (htop : Tendsto f atTop (𝓝 b))
    (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hv : Convex ℝ U)
    (h₀ : PlanarData U (zeroOutside u₀) a b J)
    (hT' : 0 < T) (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T))
    (hD : ∀ n, U ⊆ D n) (hd : ∀ n, 0 < δ n)
    (hS : ∀ n, MeasurableSet (D n))
    (hm : ∀ n, Evolution ρ T load (D n) J (materialSlope f) (δ n) (X n) (V n) (A n))
    (hi : ∀ n, X n 0 = u₀) (hi' : ∀ n, V n 0 = v₀)
    (ht : Tendsto δ atTop (𝓝 0)) (hrm : 0 < radialMass 2 J)
    (hbound : ∀ t ∈ Icc 0 T, ∃ M : ℝ, 0 ≤ M ∧
      ∀ n, ∀ᵐ y ∂volume.restrict U, ‖X n t y‖ ≤ M)
    {l : ℕ → ℕ} (hl : StrictMono l) (hc : ContinuousOn Y (Icc 0 T))
    (hx : TendstoUniformlyOn (X ∘ l) Y atTop (Icc 0 T)) :
    ∃ (Γ : ℝ → Body 2 → Body 2) (B : ℝ),
      Y 0 = u₀ ∧ (∀ t ∈ Icc 0 T, atTime U (Y t) a b J B ∧ meanGradient U (Y t) (Γ t) ∧
        MemLp (Γ t) 2 (volume.restrict U)) ∧
      (∀ t ∈ Icc 0 T, ∀ φ : Body 2 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ U → ∀ q : Body 2, ‖q‖ = 1 →
        (∃ C : ℝ, ∀ n, ∀ t ∈ Icc 0 T, ∀ L : Body 2 → ℝ, Measurable L → (∀ ξ, 0 < L ξ) →
          |tested U J (materialSlope f) (δ n) (zeroOutside (X n t)) (probe q L (δ n) φ)| ≤ C) ∧
        pairLimit U J (materialSlope f) a (δ ∘ l) (fun n => X (l n) t) (Γ t) φ q (fun _ => 1) ∧
        pairLimit U J (materialSlope f) a (δ ∘ l) (fun n => X (l n) t) (Γ t) φ q radius) ∧
      (∀ F : ℝ × Body 2 → ℝ, ContDiff ℝ 2 F → HasCompactSupport F →
        tsupport F ⊆ Ioo 0 T ×ˢ U →
        weakBalance Y load Γ ρ (2*(Real.pi*a*radialMass 2 J)) T F) := by
  have H := Law.of_halfLine hcf hf ha hr htop
  obtain ⟨Γ,B,hy,hg,he,hw⟩ := disk_along H hj hJ hU hb hv h₀ hT' hρ hload hD hd hS
    hm hi hi' ht hrm hbound hl hc hx
  refine ⟨Γ,B,hy,hg,?_,hw⟩
  intro t h φ hφ hK hs q hq
  obtain ⟨C,hC⟩ := uniform_disk_test H hj hJ hU hb hv h₀ hT' hρ hload hD hd hS
    hm hi hi' hφ hK
  exact ⟨⟨C,fun n t ht => hC n t ht q hq⟩,he t h φ hφ hK hs q hq⟩

#print axioms antiplane_dynamics

end NonLocalLib.Application.P18.ScalarSections
