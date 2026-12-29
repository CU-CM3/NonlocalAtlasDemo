module
public import NonLocalLib.Application.P19NormalizedLower
public import NonLocalLib.Kernel.EnergyLiminf
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The finite real energy of every subsequential strong limit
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


theorem pd_nonnegative [NeZero d] (L : Material W f K a β)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hr : 0 < r) (v : SliceField U (Body d)) :
    0 ≤ Horizon.PD r W f v := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  rw [Horizon.pd_formula hU.measurableSet hr L.cohesive (L.influence d)]
  exact div_nonneg (integral_nonneg fun ξ => integral_nonneg fun y =>
    Horizon.fee_nn hr L.cohesive _ ξ y) (mul_nonneg hr.le (Horizon.omega_pos d).le)

-- claim: P19-t6-4@2
/-- Real-valued version of (6.31) on the converging subsequence. A positive
normalizing mass as in (4.3) is explicit. The complete energy is proved
finite before the real comparison. The limit is not assumed to be in SBD. -/
theorem finite_subsequence_lower [NeZero d] (hdim : d = k+1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hM : 0 ≤ M) (hzM : ∀ n, ∀ᵐ y ∂volume.restrict U, ‖v n y‖ ≤ M)
    (hC : ∀ n : ℕ, Horizon.PD (1 / ((n:ℝ)+1)) W f (v n) ≤ C)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (hv : Tendsto (v ∘ σ) atTop (𝓝 x)) :
    (∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M) ∧
      ∃ s : Deformation k U (⇑x), fractureEnergy s (axes d) a β W < ∞ ∧
        (fractureEnergy s (axes d) a β W).toReal ≤
          liminf (fun n => Horizon.PD (1 / ((σ n:ℝ)+1)) W f (v (σ n))) atTop := by
  obtain ⟨hm,s,hs⟩ := subsequence_lower hdim hk L hin hU hb hM hzM hC σ hσ hv
  exact ⟨hm,s,real_energy (fun n => pd_nonnegative L hU hb (by positivity) _)
    (fun n => hC (σ n)) hs⟩

#print axioms pd_nonnegative
#print axioms finite_subsequence_lower

end NonLocalLib.Application.P19.BoundedDeformation
