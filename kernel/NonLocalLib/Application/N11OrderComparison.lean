module

public import NonLocalLib.Application.N11EvenExample
public import NonLocalLib.Application.N11Normalized
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — spectral estimates, sharpness, and the role of grading

The two plane examples use the same domain, nodal convention and
physical stiffness. The statement separates the universal bounds
from an additional sufficient condition for two-sided orders.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.Corner NonLocalLib.Kernel.Corner.Grid
open Triangulation Refined

def GlobalOrders (d : ℕ) [NeZero d] (s C R Q V : ℝ) : Prop :=
    ∃ a > (0:ℝ), ∃ B > (0:ℝ),
      ∀ (ι σ : Type) [Fintype ι] [Nonempty ι] [Fintype σ] [LinearOrder σ]
        (hmin h : ℝ) (φ : ι → Space d → ℝ) (m : Triangulation φ (2*s) C hmin h)
        (W : ∀ i, Walls (m.T i) σ) (em : Walls.Matching W),
        h ≤ Q*hmin → volume.real m.body ≤ V → (h ≤ R → ∃ z, Reproduces φ z R) →
        let N := (Fintype.card ι:ℝ)^(2*s/d)
        let H := (h/hmin)^((d:ℝ)-2*s)
        spectralRatio (m.paperMatrix em.interfaces) ∈ Icc (a*H*N) (B*H*N) ∧
        spectralRatio (m.rowScaled em.interfaces) ∈ Icc (a*N) (B*N)

def EvenOrders (s : ℝ) (ht : 2*s < 1) : Prop :=
    Tendsto (fun k => largest (k+1)) atTop (𝓝 0) ∧
    Tendsto (fun k => Fintype.card (Label (k+1) 0)) atTop atTop ∧
    (∀ k, let M := triangulation (valid k) 0 ht
      M.body = tile .tip 1 ∧ ∀ i, diam (M.T i) = largest (k+1)) ∧
    ∃ L > (0:ℝ), ∃ U > (0:ℝ), ∀ k,
      let N := (Fintype.card (Label (k+1) 0):ℝ)^s
      spectralRatio (matrix s (valid k) 0) ∈ Icc (L*N) (U*N) ∧
      spectralRatio (preconditioned s (valid k) 0) ∈ Icc (L*N) (U*N)

-- claim: N11-t5@2
/-- Theorem 5 and the scope of (25) and (26) in arXiv v1.
The first clause gives uniform upper estimates. The second gives
sufficient extra hypotheses for matching orders. The last compares
two sequences using the same physical matrix formula for every depth. -/
theorem order_comparison :
    (∀ (d : ℕ) [NeZero d] (s C : ℝ),
      0 < s → 2*s < d → s < 1 → 1 ≤ C → UniformOrders d s C) ∧
    (∀ (d : ℕ) [NeZero d] (s C R Q V : ℝ), 0 < s → 2*s < d → s < 1 →
      1 ≤ C → 0 < R → 0 < Q → 0 < V → GlobalOrders d s C R Q V) ∧
    (∀ (s : ℝ), 0 < s → ∀ ht : 2*s < 1, GradedFailure s ht ∧ VanishingOrders s ∧
      EvenOrders s ht ∧
      ∀ (m : ℕ) (hm : 1 ≤ m) (n : ℕ),
        Attains (matrix s hm n) ∧ Attains (preconditioned s hm n) ∧
        (∀ x ∈ tile .tip 1, ∑ v : Label m n, functionAt hm v x = 1) ∧
        (∀ (v : Coeff (Label m n)) (i : Label m n),
          let E := physicalEntry ht (functionAt (n:=n) hm)
          (matrix s hm n v i = ∑ j, E i j * v j) ∧
          (preconditioned s hm n v i = (∑ j, E i j * v j) / E i i))) := by
  obtain ⟨hu,hg⟩ := spectral_estimates
  refine ⟨hu,fun _ _ _ _ _ _ _ hp hs hl hC hr hq hv => two_sided hp hs hl hC hr hq hv,?_⟩
  intro s hp ht
  obtain ⟨hf,ha⟩ := hg s hp ht
  refine ⟨hf,vanishing hp ht hf,even_orders hp ht,fun m hm n => ?_⟩
  exact ⟨(ha m hm n).1,(ha m hm n).2,
    fun _ hx => Grid.partition n ((expand_mem hm).mpr hx),entries hp ht hm n⟩

#print axioms order_comparison

end NonLocalLib.Application.N11.Critical
