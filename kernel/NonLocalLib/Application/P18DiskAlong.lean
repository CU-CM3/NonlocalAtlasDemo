module
public import NonLocalLib.Application.P18DiskCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Any displacement subsequence of Theorem 3.1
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

-- claim: P18-t4-4@1
/-- Every uniformly convergent subsequence in (3.1)–(3.2) with positive
radial mass supplies its own approximate gradient, both force limits
and the joint distributional wave balance. There is no convergence
hypothesis on microscopic strains or stresses. -/
theorem disk_along (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hv : Convex ℝ U)
    (h₀ : PlanarData U (zeroOutside u₀) a b J)
    (hT' : 0 < T) (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T))
    (hD : ∀ n, U ⊆ D n) (hd : ∀ n, 0 < δ n)
    (hS : ∀ n, MeasurableSet (D n))
    (hm : ∀ n, Evolution ρ T load (D n) J p (δ n) (X n) (V n) (A n))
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
        pairLimit U J p a (δ ∘ l) (fun n => X (l n) t) (Γ t) φ q (fun _ => 1) ∧
        pairLimit U J p a (δ ∘ l) (fun n => X (l n) t) (Γ t) φ q radius) ∧
      (∀ F : ℝ × Body 2 → ℝ, ContDiff ℝ 2 F → HasCompactSupport F →
        tsupport F ⊆ Ioo 0 T ×ˢ U →
        weakBalance Y load Γ ρ (2*(Real.pi*a*radialMass 2 J)) T F) := by
  obtain ⟨B,hB⟩ := disk_structure H hj hJ hU hb hv h₀ hT' hρ hload hD hd hS hm hi hi' ht hrm hbound hl hx
  have hg (t : ℝ) : ∃ G : Body 2 → Body 2, t ∈ Icc 0 T →
      meanGradient U (Y t) G ∧ MemLp G 2 (volume.restrict U) := by
    by_cases h : t ∈ Icc 0 T
    · obtain ⟨s,_,hs,hs',_⟩ := (hB t h).2
      exact ⟨s.grad,fun _ => ⟨hs,hs'⟩⟩
    exact ⟨0,fun ht => (h ht).elim⟩
  choose Γ hΓ using hg
  have h₀' : Y 0 = u₀ := tendsto_nhds_unique
    (hx.tendsto_at (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT'.le⟩))
    (tendsto_const_nhds.congr' (.of_forall fun n => (hi (l n)).symm))
  refine ⟨Γ,B,h₀',fun t h => ⟨hB t h,hΓ t h⟩,?_,?_⟩
  · intro t h φ hφ hk hs q hq
    exact disk_pairing H hj hJ hU hb hv h₀ hT' hρ hload (fun n => hD (l n))
      (fun n => hd (l n)) (fun n => hS (l n)) (fun n => hm (l n))
      (fun n => hi (l n)) (fun n => hi' (l n)) (ht.comp hl.tendsto_atTop) h
      (hx.tendsto_at h) (fun _ => (hΓ t h).2) (hΓ t h).1 hφ hk hs hq
  intro F hF hk hs
  exact wave_integrals H hj hJ hU hb hv h₀ hT' hρ hload (fun n => hD (l n))
    (fun n => hd (l n)) (fun n => hS (l n)) (fun n => hm (l n))
    (fun n => hi (l n)) (fun n => hi' (l n)) (ht.comp hl.tendsto_atTop)
    (fun _ h => hx.tendsto_at h) (fun t h _ => (hΓ t h).2) (fun t h => (hΓ t h).1)
    hc hF hk hs

#print axioms disk_along

end NonLocalLib.Application.P18.ScalarSections
