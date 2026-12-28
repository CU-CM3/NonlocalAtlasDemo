module

public import NonLocalLib.Application.I6MixedFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · The Dirichlet Hessian identity

The sum of the squared L² norms of all Hessian entries equals the squared L² norm of the Laplacian. The proof includes mixed entries and uses the constant-coefficient case of the boundary calculation.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open Metric NonLocalLib.Kernel BoxFlux
open H7Continue Reference
open scoped NNReal ContDiff

variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
local notation "dx" => NonLocalLib.Kernel.BoxFlux.deriv

theorem sum_base (T : Board d h C N ι σ) {α : Type*} [Fintype α]
    {f : α → Plane d → ℝ} (hf : ∀ i, Continuous (f i)) :
    (∫ x, ∑ i, f i x ∂baseVol T) = ∑ i, ∫ x, f i x ∂baseVol T :=
  integral_finsetSum _ (fun i _ => onBase T (hf i))

def traceD (f : Plane d → ℝ) (x : Plane d) := ∑ i, dx i (dx i f) x

namespace Axes.Test
variable {E : Axes d} {f : Plane d → ℝ} (p : E.Test f) (hx : E.region T)

include p

theorem second (i j : Fin d) : Continuous (dx i (dx j f)) :=
  (smooth (smooth p.regular j) i).continuous

theorem trace_cont : Continuous (traceD f) :=
  continuous_finsetSum _ (fun i _ => p.second i i)

include hx in
theorem diagonal (i j : Fin d) :
    (∫ x, dx i (dx i f) x * dx j (dx j f) x ∂baseVol T) = mass T (dx i (dx j f))^2 := by
  have h₀ : LipschitzWith 0 (fun _ : Plane d => (1:ℝ)) := LipschitzWith.of_dist_le_mul fun _ _ => by simp
  have hh := p.minor_bound hx h₀ i j j
  have h₁ : Integrable (fun x => dx i (dx i f) x * dx j (dx j f) x) (baseVol T) :=
    onBase T ((p.second i i).mul (p.second j j))
  have h₂ : Integrable (fun x => dx i (dx j f) x * dx i (dx j f) x) (baseVol T) :=
    onBase T ((p.second i j).mul (p.second i j))
  simp only [one_mul,NNReal.coe_zero,zero_mul,commute p.regular j i,integral_sub h₁ h₂,
    abs_nonpos_iff,sub_eq_zero] at hh
  rw [hh,mass_sq]
  simp only [pow_two]

include hx in
theorem identity :
    mass T (traceD f)^2 = ∑ i, ∑ j, mass T (dx i (dx j f))^2 := by
  rw [mass_sq]
  simp_rw [pow_two (traceD f _),traceD,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ => p.diagonal hx i j
    exact fun j _ => onBase T ((p.second i i).mul (p.second j j))
  exact fun i _ => onBase T (continuous_finsetSum _ fun j _ =>
    (p.second i i).mul (p.second j j))

include hx in
theorem entry (i j : Fin d) : mass T (dx i (dx j f)) ≤ mass T (traceD f) := by
  apply le_of_sq_le_sq _ (mass_nn T _)
  rw [p.identity hx]
  apply le_trans (Finset.single_le_sum (f := fun k => mass T (dx i (dx k f))^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  exact Finset.single_le_sum (f := fun r => ∑ k, mass T (dx r (dx k f))^2) (fun k _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

#print axioms entry

end Axes.Test

end NonLocalLib.Application.I6.Graded.Fifth
