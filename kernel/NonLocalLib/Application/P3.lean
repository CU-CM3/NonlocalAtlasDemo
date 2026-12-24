module

public import NonLocalLib.Kernel.WaveConvergence
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# P3 · Transporting a wave equation and estimating its local limit

Du and Zhou, ESAIM: M2AN 45 (2011), p. 232. The bounded-generator
case uses the full vector L² space. The comparison acceleration may
come from an unbounded local operator on a regular reference trajectory.
-/

@[expose] public section

open NonLocalLib.Kernel.SecondOrder MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

noncomputable section

namespace NonLocalLib.Application.P3

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Field (d : ℕ) := Lp (V d) 2 (volume : Measure (V d))

variable {d : ℕ} {x y : Field d} {b z w g : ℝ → Field d} {T : ℝ}

-- claim: P3-t2-24@2
/-- Theorem 2.24, p. 232. For a bounded generator and bounded commuting
map P, construct the unique integrated evolution and prove that applying
P gives the unique evolution for the transformed displacement, velocity
and load. This verifies the commuting step on vector L² under time
integrability. The unbounded energy-space generator, fractional inverse
and negative-order solution spaces are not constructed. -/
theorem commute (A P : Field d →L[ℝ] Field d) (x y : Field d)
    (hc : ∀ v, P (A v) = A (P v)) (hT : 0 ≤ T)
    (hb : IntervalIntegrable b volume 0 T) (hp : IntervalIntegrable (P ∘ b) volume 0 T) :
    ∃ u v : ℝ → Field d, Mild A b x y T u v ∧
      (∀ z w, Mild A b x y T z w → EqOn z u (Icc 0 T) ∧ EqOn w v (Icc 0 T)) ∧
      Mild A (P ∘ b) (P x) (P y) T (P ∘ u) (P ∘ v) ∧
      ContinuousOn (P ∘ v) (Icc 0 T) ∧
      ∀ z w, Mild A (P ∘ b) (P x) (P y) T z w →
        EqOn z (P ∘ u) (Icc 0 T) ∧ EqOn w (P ∘ v) (Icc 0 T) := by
  obtain ⟨u, v, h, _, hu, _⟩ := solve_mild A x y hT hb
  have ht := h.intertwine hb P hc
  exact ⟨u, v, h, hu, ht, ht.continuous_velocity hT hp,
    fun _ _ h' => h'.unique ht hT hp⟩

#print axioms commute

-- claim: P3-t2-25@1
/-- Theorem 2.25, p. 232. For a family of bounded symmetric dissipative
generators and a classical reference with identical data, vanishing
L²-in-time force mismatch implies convergence of integrated displacement,
velocity and varying graph energy. No uniform generator norm is assumed.
This conditional argument uses stronger reference regularity. Recovering
mismatch convergence from (2.32), identifying the energy norm and
passing to all data in (2.42) remain open. -/
theorem vanishingMismatch {ι : Type*} {l : Filter ι} {A : ι → Field d →L[ℝ] Field d}
    {u v : ι → ℝ → Field d} (h : ∀ i, System (A i) 0 b x y T (u i) (v i))
    (r : Reference g b x y T z w) (hT : 0 ≤ T)
    (hsym : ∀ i a c, ⟪A i a,c⟫ = ⟪a,A i c⟫)
    (hdiss : ∀ i a, ⟪A i a,a⟫ ≤ 0)
    (hr : Tendsto (fun i => squaredLoad (mismatch (A i) z g) T) l (𝓝 0)) :
    Tendsto (fun i => ∫ s in (0 : ℝ)..T, discrepancy (A i) (u i) (v i) z w s) l (𝓝 0) :=
  converge h r hT hsym hdiss hr

#print axioms vanishingMismatch

end NonLocalLib.Application.P3
