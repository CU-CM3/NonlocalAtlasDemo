module

public import NonLocalLib.Application.N11SpectralEndpoints
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — scope of the spectral estimates in Theorem 5

All bounds are spectral. Constants are chosen before the mesh. A single
graded family in dimension two excludes both reverse bounds in general.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Slicing Triangulation

/-- Uniform spectral inclusions and upper bounds with positive extremal
eigenvalues, for the stiffness assembled from the interior and surface
integrals and for the matrix obtained by dividing each row by its diagonal. -/
def UniformOrders (d : ℕ) [NeZero d] (s C : ℝ) : Prop :=
  ∃ c > (0:ℝ), ∃ B > (0:ℝ), ∃ K > (0:ℝ),
    ∀ (ι σ : Type) [Fintype ι] [Nonempty ι] [Fintype σ] [LinearOrder σ]
      (hmin h : ℝ) (φ : ι → Space d → ℝ) (m : Triangulation φ (2*s) C hmin h)
      (W : ∀ i, Walls (m.T i) σ) (em : Walls.Matching W),
      let N := (Fintype.card ι:ℝ)
      let A := m.paperMatrix em.interfaces
      let D := m.rowScaled em.interfaces
      Attains A ∧ Attains D ∧
      spectrum ℝ A ⊆ Icc (c*N^(-(2*s/d))*hmin^((d:ℝ)-2*s)) (B*h^((d:ℝ)-2*s)) ∧
      spectrum ℝ D ⊆ Icc (c*N^(-(2*s/d))) B ∧
      spectralRatio A ≤ K*(h/hmin)^((d:ℝ)-2*s)*N^(2*s/d) ∧
      spectralRatio D ≤ K*N^(2*s/d)

theorem uniform_orders {d : ℕ} [NeZero d] {s C : ℝ}
    (hp : 0 < s) (hs : 2*s < d) (hl : s < 1) (hC : 1 ≤ C) : UniformOrders d s C := by
  obtain ⟨c,hc,B,hB,H⟩ := uniform_intervals hp hs hl hC
  obtain ⟨K,hK,G⟩ := uniform_ratio_upper hp hs hl hC
  refine ⟨c,hc,B,hB,K,hK,?_⟩
  intro ι σ _ _ _ _ hmin h φ m W em
  obtain ⟨ha,hb⟩ := H ι σ hmin h φ m W em
  rw [← m.row_spectrum em.interfaces hp hs hl] at hb
  obtain ⟨he,_,hf⟩ := m.paper_endpoints em.interfaces hp hs hl
  exact ⟨he,hf,ha,hb,G ι σ hmin h φ m W em⟩

-- claim: N11-t5@2
/-- Theorem 5, pp. 6–7 and 14, arXiv v1, with (25) and (26) stated
as upper estimates. For every 0 < s < 1/2 a sequence on a fixed planar
triangle disproves simultaneous or individual uniform reverse estimates.
The endpoint assertion covers every level and depth of that construction. -/
theorem spectral_estimates :
    (∀ (d : ℕ) [NeZero d] (s C : ℝ),
      0 < s → 2*s < d → s < 1 → 1 ≤ C → UniformOrders d s C) ∧
    (∀ (s : ℝ), 0 < s → ∀ ht : 2*s < 1, Refined.GradedFailure s ht ∧
      ∀ (m : ℕ) (hm : 1 ≤ m) (n : ℕ),
        Attains (Refined.matrix s hm n) ∧ Attains (Refined.preconditioned s hm n)) :=
  ⟨fun _ _ _ _ hp hs hl hC => uniform_orders hp hs hl hC,
    fun _ hp ht => ⟨Refined.refined_obstruction hp ht,
      fun _ hm n => Refined.graded_endpoints hp ht hm n⟩⟩

#print axioms uniform_orders
#print axioms spectral_estimates

end NonLocalLib.Application.N11.Critical
