module

public import NonLocalLib.Kernel.CrackStored
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Antiplane convergence and uniform bounds for almost every slice -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18Translations
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.FractureScale

open scoped ENNReal RealInnerProductSpace

variable {U : Set (Body 2)}
variable {f J : ℝ → ℝ} {a b ε M c K R C : ℝ}


open NonLocalLib.Kernel.Trajectory
variable {ρ T B : ℝ} {load : ℝ → SliceField U ℝ} {q : Body 2}
    {u v A₀ g : ℕ → ℝ → SliceField U ℝ} {δ : ℕ → ℝ}

-- claim: P18-t3-1@1
/-- Theorem 3.1, (3.1) and (4.16)–(4.18). For motions of the
actual antiplane potential, extract one trajectory subsequence and
obtain the sliced lower bound at every time. The amplitude need
only be bounded in the sequence at each fixed time. The zero-mass
case gives identical trajectories and an empty weighted assertion.
An initial potential bound is still an input, and planar SBV
reconstruction and the geometric coefficients are separate. -/
theorem compact_evolution
    (hq : ‖q‖ = 1) (hK : 0 ≤ K) (hj : Measurable J)
    (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ∈ Icc 0 K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T))
    (hm : ∀ n, Motion ρ T load (stored U J f (δ n)) (u n) (v n) (A₀ n) (g n))
    (hu : ∀ n, u n 0 = u 0 0) (hv : ∀ n, v n 0 = v 0 0)
    (h0 : ∀ n, stored U J f (δ n) (u 0 0) ≤ B)
    (hbound : ∀ t ∈ Icc 0 T, ∃ M : ℝ, 0 ≤ M ∧
      ∀ n, ∀ᵐ y ∂volume.restrict U, ‖u n t y‖ ≤ M) :
    ∃ (x : ℝ → SliceField U ℝ) (φ : ℕ → ℕ) (R : ℝ),
    StrictMono φ ∧ ContinuousOn x (Icc 0 T) ∧
    TendstoUniformlyOn (u ∘ φ) x atTop (Icc 0 T) ∧ 0 < R ∧
    ∀ t ∈ Icc 0 T,
    let e := direction q
    let ν := lineMeasure (bondMeasure 2 1 J) e
    (∀ᵐ p ∂ν, FiniteSBV (windowSet U e p) ((transverse 2).sectionAt e (x t) p) ∧
      MemLp ((transverse 2).sectionAt e (x t) p) ∞ (volume.restrict (windowSet U e p))) ∧
    UpperBound ν (fun p => griffith (windowSet U e p) a b ((transverse 2).sectionAt e (x t) p))
      (ENNReal.ofReal R) := by
  let W := fun n => stored U J f (δ n)
  have hb₀ (n : ℕ) : total ρ (W n) (u n) (v n) 0 ≤ B + ρ/2*‖v 0 0‖^2 := by
    rw [total,hu n,hv n]
    exact add_le_add_left (h0 n) _
  obtain ⟨R,hR,hE⟩ := uniform_energy hρ hload hm hb₀
  have hW (n : ℕ) (t : ℝ) (_ : t ∈ Icc (0:ℝ) T) :
      ENNReal.ofReal (W n (u n t)) =
      (transverse 2).potential U 1 J f (δ n) (zeroOutside (u n t)) :=
    actual_energy hb hc hf ha hr ht hJ (hd n) _
  have hs : ∃ (x : ℝ → SliceField U ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ ContinuousOn x (Icc 0 T) ∧
      TendstoUniformlyOn (u ∘ φ) x atTop (Icc 0 T) := by
    rcases lt_or_ge 0 (radialMass 2 J) with hp|hz
    · have hW' (n : ℕ) (t : ℝ) (h : t ∈ Icc (0:ℝ) T) :
          ENNReal.ofReal (W n (u n t)) =
          (transverse 2).potential U 1 J (extend f) (δ n) (zeroOutside (u n t)) := by
        rw [(transverse 2).potential_extend (hd n)]
        exact hW n t h
      exact time_compact hU hb hp hj (fun t h => (hJ t h).1) (extended hc hf ha hr ht)
        hd hdl hρ hm hE hW' hR.le hbound
    · have hflat (n : ℕ) (y : SliceField U ℝ) : W n y = 0 := by
        have hf₀ : f 0 = 0 := by simpa [NonLocalLib.Kernel.SliceLimit.extend] using (extended hc hf ha hr ht).origin
        unfold W stored
        rw [zero_potential hj hJ hz hf₀]
        simp
      have h := same_when_flat hρ hm hflat hu hv
      apply compact_motion hρ hm hE
      intro t ht'
      apply isCompact_singleton.of_isClosed_subset isClosed_closure
      exact closure_minimal (show range (fun n => u n t) ⊆ {u 0 t} from by
        rintro _ ⟨n,rfl⟩; exact h n t ht') isClosed_singleton
  obtain ⟨x,φ,hφ,hx,hux⟩ := hs
  exact ⟨x,φ,R,hφ,hx,hux,hR,limiting_costs hq hK hj (fun t h => (hJ t h).2) hc hf
    ha hr ht hU hb hd hdl hρ hE hW hbound hφ hux⟩

#print axioms compact_evolution
end NonLocalLib.Application.P18Translations
