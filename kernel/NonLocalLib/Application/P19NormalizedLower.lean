module
public import NonLocalLib.Application.P19PhysicalLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Lower bound at reciprocal horizons with nondegenerate influence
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


open NonLocalLib.Application.P19
variable {v : ℕ → SliceField U (Body d)} {x : SliceField U (Body d)} {C : ℝ}


/-- Theorem 6.4 with the positive normalization required in (4.2)–(4.3).
The index starts at zero, so the first horizon is one. Both the L² limit
and the lower limit refer to this same sequence. The deformation, its
integrable strain and its entire jump part are obtained in the proof. -/
theorem normalized_lower [NeZero d] (hdim : d = k+1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hv : Tendsto v atTop (𝓝 x)) (hM : 0 ≤ M)
    (hzM : ∀ n, ∀ᵐ y ∂volume.restrict U, ‖v n y‖ ≤ M)
    (hC : ∀ n : ℕ, Horizon.PD (1 / ((n:ℝ)+1)) W f (v n) ≤ C) :
    (∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M) ∧
      ∃ s : Deformation k U (⇑x), fractureEnergy s (axes d) a β W ≤
        liminf (fun n : ℕ => ENNReal.ofReal (Horizon.PD (1 / ((n:ℝ)+1)) W f (v n))) atTop := by
  exact physical_lower (δ := fun n => 1 / ((n:ℝ)+1)) hdim hk L hin hU hb
    (fun _ => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat hv hM hzM hC

-- claim: P19-t6-4@2
/-- Every strongly convergent subsequence yields a special deformation.
The lower limit is taken on the very subsequence realizing the limit point.
In particular the identity subsequence gives the convergent version. -/
theorem subsequence_lower [NeZero d] (hdim : d = k+1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hM : 0 ≤ M) (hzM : ∀ n, ∀ᵐ y ∂volume.restrict U, ‖v n y‖ ≤ M)
    (hC : ∀ n : ℕ, Horizon.PD (1 / ((n:ℝ)+1)) W f (v n) ≤ C)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (hv : Tendsto (v ∘ σ) atTop (𝓝 x)) :
    (∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M) ∧
      ∃ s : Deformation k U (⇑x), fractureEnergy s (axes d) a β W ≤
        liminf (fun n => ENNReal.ofReal (Horizon.PD (1 / ((σ n:ℝ)+1)) W f (v (σ n)))) atTop := by
  exact physical_lower (δ := fun n => 1 / ((σ n:ℝ)+1)) hdim hk L hin hU hb
    (fun _ => by positivity) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop)
    hv hM (fun n => hzM (σ n)) (fun n => hC (σ n))

#print axioms normalized_lower
#print axioms subsequence_lower

end NonLocalLib.Application.P19.BoundedDeformation
