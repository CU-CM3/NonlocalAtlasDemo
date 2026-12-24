module

public import NonLocalLib.Kernel.GraphGradient
public import NonLocalLib.Kernel.TVProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# G2 · Nonlocal ROF on a weighted pixel graph

Gilboa and Osher, CAM 07-23, equations (4.1), (5.1)–(5.3) and Theorem
5.1, PDF pp. 8 and 10–11. The denominator in (5.3) uses the Euclidean
magnitude of a row (as on p. 10), giving isotropic total variation.
The iterates start at zero. Columns at missing edges have weight zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G2
open NonLocalLib.Kernel NonLocalLib.Kernel.GraphGradient NonLocalLib.Kernel.DualProduct Filter Topology
open scoped RealInnerProductSpace

variable {I : Type*} [Fintype I] (w : I → I → ℝ) (f : Image I) (a τ : ℝ)

def root (i j : I) := Real.sqrt (w i j)

def iter : ℕ → EdgeField I
  | 0 => 0
  | n + 1 => update (GraphGradient.div (root w)) (grad (root w))
      ((2*a) • f) τ (iter n)

theorem row (n : ℕ) (i : I) :
    let p := iter w f a τ n
    let g := grad (root w) (GraphGradient.div (root w) p - (2*a) • f)
    iter w f a τ (n+1) i = (1 + τ * ‖g i‖)⁻¹ • (p i + τ • g i) := by
  rw [iter]
  rfl

def imageAt (n : ℕ) :=
  f - (2*a)⁻¹ • GraphGradient.div (root w) (iter w f a τ n)

def cost (u : Image I) :=
  (∑ i, ‖grad (root w) u i‖) + a * ‖u - f‖^2

-- claim: G2-t5-1@2
/-- Theorem 5.1. For a finite symmetric nonnegative weight matrix,
positive fidelity and 0 < τ with τ ‖div‖² ≤ 1, the recovered images
converge in norm to the unique global minimizer of the isotropic graph
ROF functional. This includes the upper endpoint. The proof requires
no convergence of an entire sequence of auxiliary dual fields. -/
theorem projection (hw : ∀ i j, 0 ≤ w i j) (symm : ∀ i j, w j i = w i j)
    (ha : 0 < a) (ht : 0 < τ) (hs : τ * ‖GraphGradient.div (root w)‖^2 ≤ 1) :
    (∀ i j, (root w i j)^2 = w i j) ∧
      ∃ u, Tendsto (imageAt w f a τ) atTop (𝓝 u) ∧
        (∀ v, cost w f a u + a * ‖v - u‖^2 ≤ cost w f a v) ∧
        (∀ v, cost w f a v ≤ cost w f a u → v = u) := by
  refine ⟨fun i j => Real.sq_sqrt (hw i j), ?_⟩
  have hr : ∀ i j, root w j i = root w i j :=
    fun i j => congrArg Real.sqrt (symm i j)
  obtain ⟨u, lim, opt⟩ := minimize (GraphGradient.div (root w)) (grad (root w)) f
    (adjoint _ hr) ha ht hs (iter w f a τ) (by rw [iter]) (fun n => by rw [iter])
  refine ⟨u, lim, opt, fun v hv => ?_⟩
  have h : cost w f a u + a * ‖v - u‖^2 ≤ cost w f a v := opt v
  by_contra hn
  have hz : 0 < a * ‖v - u‖^2 :=
    mul_pos ha (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2)
  linarith only [hv,h,hz]

#print axioms projection

end NonLocalLib.Application.G2
