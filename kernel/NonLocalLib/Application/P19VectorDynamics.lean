module
public import NonLocalLib.Application.P19NavierInterior
public import NonLocalLib.Application.P19UniformFracture
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · A single limiting strain for all interior balances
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

/-- At every time use an actual finite-energy deformation of that time slice.
The choice is made before specifying any region or test. -/
theorem select_strain [NeZero d]
    (h : ∀ t ∈ Icc 0 T, ∃ s : Deformation k U (⇑(y t)), fractureEnergy s (axes d) a β W < ∞) :
    ∃ G : ℝ → Body d → Body d →L[ℝ] Body d, ∀ t ∈ Icc 0 T, ∃ s : Deformation k U (⇑(y t)),
      fractureEnergy s (axes d) a β W < ∞ ∧ G t = s.strain := by
  classical
  exact ⟨fun t => if ht : t ∈ Icc 0 T then (h t ht).choose.strain else 0,
    fun t ht => ⟨(h t ht).choose,(h t ht).choose_spec,dite_eq_left ht⟩⟩

/-- All interior regions use the same limit and the same strain. -/
def solvesInterior (U : Set (Body d)) (y load : ℝ → SliceField U (Body d))
    (G : ℝ → Body d → Body d →L[ℝ] Body d) (W : ℝ → ℝ) (a ρ T : ℝ) :=
  ∀ D : Set (Body d), IsOpen D → D ⊆ U → ∀ F : ℝ × Body d → Body d,
    ContDiff ℝ 2 F → HasCompactSupport F → tsupport F ⊆ Ioo 0 T ×ˢ D →
    interiorBalance D y load G W a ρ T F

-- claim: P19-t5-4@2
/-- From the initial SBD data and actual cohesive dynamics to a single
distributional balance for every interior test. The initial layer hypothesis
and the normalization of the stress are explicit. No convergence of the
microscopic strain fields, or stability of the process zone, is assumed. -/
theorem vector_dynamics [NeZero d] (hd : d = k+1) (hk : 0 < k)
    (R : Material W f K a β) (H : Law f df a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hl : ThinLayer U B)
    (s : Deformation k U (⇑u₀)) (hfin : fractureEnergy s (axes d) a β W < ∞)
    (dim : 2 ≤ d) (hp : ∀ r, p.value r = f (r^2))
    (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T)) (hT : 0 ≤ T)
    (hJ : ∀ n, (g n).J = W)
    (hm : ∀ n, NonLocalLib.Application.P18P19.BondFlow.Classical ρ T load
      (Cohesive.gradient dim (g n) hU.measurableSet p) u₀ v₀ (X n) (V n))
    (ht : Tendsto (fun n => (g n).ε) atTop (𝓝 0))
    (hM : 0 ≤ M) (hX : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ z ∂volume.restrict U, ‖X n t z‖ ≤ M) :
    ∃ (y : ℝ → SliceField U (Body d)) (j : ℕ → ℕ)
      (G : ℝ → Body d → Body d →L[ℝ] Body d), StrictMono j ∧
      ContinuousOn y (Icc 0 T) ∧ TendstoUniformlyOn (X ∘ j) y atTop (Icc 0 T) ∧
      y 0 = u₀ ∧ (∀ t ∈ Icc 0 T, ∃ s : Deformation k U (⇑(y t)),
        fractureEnergy s (axes d) a β W < ∞ ∧ G t = s.strain) ∧
      solvesInterior U y load G W a ρ T := by
  obtain ⟨C,hC,he⟩ := time_from_layer hd hk R hin hU hb hl s hfin dim hp hρ hload v₀
  obtain ⟨_,_,hn⟩ := uniform_fracture hd hk R hin hU hb hl s hfin dim hp hρ hload hT v₀
  obtain ⟨y,j,hj,hc,hy,h₀,_,hf⟩ := hn g X V M hJ hm ht hM hX
  have hfin' (t : ℝ) (h : t ∈ Icc 0 T) :
      ∃ s : Deformation k U (⇑(y t)), fractureEnergy s (axes d) a β W < ∞ := by
    obtain ⟨s,hs,_⟩ := (hf t h).2
    exact ⟨s,hs⟩
  obtain ⟨G,hg⟩ := select_strain hfin'
  refine ⟨y,j,G,hj,hc,hy,h₀,hg,?_⟩
  intro D hD hsub F hF hK hs
  exact navier_interior hd R H hin hU hb hD hsub dim hp hρ hload hT
    (g := g ∘ j) (X := X ∘ j) (V := V ∘ j) (fun n => hJ (j n)) (fun n => hm (j n))
    (ht.comp hj.tendsto_atTop) hC.le
    (fun n => he (g (j n)) (hJ (j n)) _ _ (hm (j n))) (fun t h => hy.tendsto_at h)
    hg hc hF hK hs

#print axioms select_strain
#print axioms vector_dynamics

end NonLocalLib.Application.P19.IntegralGeometry
