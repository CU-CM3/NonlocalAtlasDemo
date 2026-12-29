module

public import NonLocalLib.Application.P18Fracture
public import NonLocalLib.Application.P18P19TestBound
public import NonLocalLib.Kernel.ForceTests
public import NonLocalLib.Kernel.ContinuousWork
public import NonLocalLib.Kernel.InitialWorkBound
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open NonLocalLib.Kernel.Trajectory
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal
open NonLocalLib.Application.P18P19.BondFlow

namespace NonLocalLib.Application.P18.Antiplane

variable {D : Set Plane} {ρ T : ℝ} {b db u : ℝ → Field D} {x₀ w₀ : Field D}
    {x w : ℕ → ℝ → Field D} {p : Profile}

-- claim: P18-t3-2@2
/-- Equations (3.7), (4.22) and (4.41). Derive a weakly continuous velocity
and the work inequality at every time for the actual bond operators. The
spatial comparisons at the initial and current states and density of tests
with bounded quadratic strain are inputs. No interchange of a time integral
and a liminf is used. -/
theorem pointwiseWork (hD : MeasurableSet D) (k : ℕ → Radial) (hρ : 0 < ρ) (hT : 0 < T)
    (l : ConcaveLaw p)
    (hb : ∀ t ∈ Icc 0 T, HasDerivWithinAt b (db t) (Icc 0 T) t)
    (hd : ContinuousOn db (Icc 0 T))
    (sol : ∀ n, Classical ρ T b (gradient hD (k n) p) x₀ w₀ (x n) (w n))
    (hs : Dense {q : Field D | ∃ B : ℝ, ∀ n, ‖(bonds (k n)).operator hD D q‖^2 ≤ B})
    (hx : ∀ t ∈ Icc 0 T, Tendsto (fun n => x n t) atTop (𝓝 (u t)))
    (G : Field D → ℝ)
    (hi : ∀ c > G x₀, ∀ᶠ n in atTop, potential (k n) p x₀ < c)
    (hl : ∀ t ∈ Icc 0 T, ∀ c < G (u t), ∀ᶠ n in atTop, c < potential (k n) p (x n t)) :
    ∃ z : ℝ → Field D, z 0 = w₀ ∧
      (∀ q : Field D, ContinuousOn (fun r => ⟪z r,q⟫) (Icc 0 T)) ∧
      (∀ ψ dψ : ℝ → Field D, ContinuousOn dψ (Icc 0 T) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (dψ t) (Icc 0 T) t) → ψ 0 = 0 → ψ T = 0 →
        (∫ t in Icc (0 : ℝ) T, ⟪z t,ψ t⟫) = -(∫ t in Icc (0 : ℝ) T, ⟪u t,dψ t⟫)) ∧
      ∀ t ∈ Icc 0 T,
        (∀ c < ‖z t‖^2, ∀ᶠ n in atTop, c < ‖w n t‖^2) ∧
        G (u t) + ρ / 2 * ‖z t‖ ^ 2 - ⟪b t,u t⟫ ≤
          G x₀ + ρ / 2 * ‖w₀‖ ^ 2 - ⟪b 0,x₀⟫ - ∫ s in (0 : ℝ)..t, ⟪db s,u s⟫ := by
  have hc : ContinuousOn b (Icc 0 T) := fun t ht => (hb t ht).continuousWithinAt
  have hm := fun n => motion hD hρ (sol n)
  have h₀ : ∀ n, x n 0 = x₀ := fun n => (sol n).1
  have hv : ∀ n, w n 0 = w₀ := fun n => (sol n).2.1
  obtain ⟨C,_,he⟩ := initialWorkBound hρ hc hm h₀ hv hi
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (Field D) := inferInstance
  apply continuousWork hT hs _ hρ hb hd hm he h₀ hv hi hx G hl
  apply testedAcceleration hρ hc hm
  rintro q ⟨B,hB⟩
  refine ⟨C + p.M * B,fun n s h => ?_⟩
  have H := he n s h
  have bound : potential (k n) p (x n s) ≤ C :=
    (le_add_of_nonneg_right (mul_nonneg (half_pos hρ).le (sq_nonneg _))).trans H
  have e := l.force ((bonds (k n)).operator hD D) (x n s) q
  rw [(bonds (k n)).energy hD D] at e
  exact e.trans (add_le_add bound (mul_le_mul_of_nonneg_left (hB n) p.pos))

#print axioms pointwiseWork
end NonLocalLib.Application.P18.Antiplane
