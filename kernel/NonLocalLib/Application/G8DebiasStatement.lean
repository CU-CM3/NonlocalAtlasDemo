module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G8DebiasSmooth
public import NonLocalLib.Application.G8DebiasDensity
public import NonLocalLib.Application.G8DebiasDivergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · The graph consistency estimate on complete kernel balls
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Debias

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {x : Vec d} {v φ f γ : Vec d → ℝ} {h δ K : ℝ}
    {g p : Fin d → ℝ} {Q : Fin d → Fin d → ℝ} {A L R T J U : ℝ}

variable {b B : ℝ} {S : Set (Vec d)} {η : ℝ → ℝ} {n : ℕ} {z : Fin n → Vec d} {i : Fin n}

variable {F D : ℝ}

theorem smooth_bound (H : Patch f S b h) (hh : 0 < h) (hη : Radial η B) (o : Fin d)
    (hx : z i ∈ S) (he : Unbiased (chart H hh hη o) z i K δ)
    (hγ : Weight γ (z i) h A L R) (hf : Density f (z i) h F D)
    (hφ : Smooth φ (z i) h T J U) :
    |graph z η h γ φ (z i) - moment η o * continuum γ f φ (z i)| ≤
      error d K h δ A L (h*R) F D T J U := by
  have hr : z i ∈ ball (z i) (2*h) := mem_ball_self (by positivity)
  have hf0 := H.pos.trans_le (H.lower _ hx _ (mem_ball.mp hr))
  have hg := (hγ.smooth.contDiffAt (isOpen_ball.mem_nhds hr)).differentiableAt (by norm_num)
  have hD : ContDiffAt ℝ 2 (NonLocalLib.Application.G7Taylor.D φ) (z i) :=
    (hφ.smooth.contDiffAt (isOpen_ball.mem_nhds hr)).fderiv_right (by norm_num)
  rw [continuum_eq hg (hf.diff _ hr) (hD.differentiableAt (by norm_num)) hf0]
  exact consistency H hh hη o hx he (weight hh hγ) (density hh hf) (test hh hφ)

-- claim: G8-t4-5@2
/-- An interior form of (65)–(66). Every center in S has a full kernel
ball in the support of the density. The error keeps its true local modulus
of continuity for the gradient. The event is simultaneous over the weights,
the test functions and all derivative bounds. -/
theorem interior_consistency [IsProbabilityMeasure (law f)]
    (H : Patch f S b h) (hh : 0 < h) (hη : Radial η B) (o : Fin d)
    (hδ : 0 < δ) (hd : δ*h ≤ 1) (n : ℕ) :
    let K := size (profile hη o).mass B b
    ∃ E : Set (Fin (n+1) → Vec d), MeasurableSet E ∧
      1 - miss (n+1) d h δ ≤ (G7Sampling.sample (law f) (n+1)).real E ∧
      ∀ z ∈ E, ∀ i, z i ∈ S →
      ∀ (γ φ : Vec d → ℝ) (A L R F D T J U : ℝ),
        Weight γ (z i) h A L R → Density f (z i) h F D → Smooth φ (z i) h T J U →
        |graph z η h γ φ (z i) - moment η o * continuum γ f φ (z i)| ≤
          error d K h δ A L (h*R) F D T J U := by
  intro K
  obtain ⟨E,hm,hp,he⟩ := event H hh hη o hδ hd n
  refine ⟨E,hm,hp,?_⟩
  intro z hz i hx γ φ A L R F D T J U hw hf ht
  exact smooth_bound H hh hη o hx (he z hz i hx) hw hf ht

#print axioms interior_consistency

end NonLocalLib.Application.G8.Debias
