module

public import NonLocalLib.Kernel.Variational
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P4 · Variation of a strain energy and isotropic contraction

Related models for the two abstract-level results. The first isolates
the quadratic energy argument. The second concerns the differential
operator itself and makes no assertion on convergence of solutions.
-/

@[expose] public section

open Filter Topology NonLocalLib.Kernel
open scoped RealInnerProductSpace

noncomputable section

namespace NonLocalLib.Application.P4Elastic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def potential (A : V →L[ℝ] V →L[ℝ] ℝ) (f : StrongDual ℝ V) (u : V) : ℝ :=
  A u u / 2 - f u

-- claim: P4-result-1@1
/-- Model for linear strain and dilation maps S and D. Given a bounded
elastic form with this representation and coercivity on constrained
fields, derive its first variation. Prove existence and uniqueness of
the equilibrium and strict minimality of the potential. No constitutive
hypotheses are inferred from the abstract. -/
theorem equilibrium [CompleteSpace V]
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : V →L[ℝ] X) (D : V →L[ℝ] Y) (η σ : ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ)
    (form : ∀ u v, A u v = η * ⟪S u, S v⟫ + σ * ⟪D u, D v⟫)
    (coercive : IsCoercive A) (f : StrongDual ℝ V) :
    (∀ u v : V, HasDerivAt (fun t : ℝ => potential A f (u + t • v)) (A u v - f v) 0) ∧
    ∃! u : V, (∀ v, A u v = f v) ∧
      ∀ w, w ≠ u → potential A f u < potential A f w := by
  have symm (u v : V) : A v u = A u v := by
    rw [form, form, real_inner_comm (S v), real_inner_comm (D v)]
  have expand (u v : V) (t : ℝ) :
      potential A f (u + t • v) =
        potential A f u + t * (A u v - f v) + t ^ 2 * (A v v / 2) := by
    simp [potential, symm u v]
    ring
  constructor
  · intro u v
    simp_rw [expand]
    have h := (((hasDerivAt_id' (0 : ℝ)).mul_const (A u v - f v)).const_add
      (potential A f u)).add (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (A v v / 2))
    simpa [Pi.add_def] using h
  obtain ⟨u, hu, unique⟩ := Variational.existsUnique A coercive f
  refine ⟨u, ⟨hu, ?_⟩, fun w hw => unique w hw.1⟩
  intro w hw
  obtain ⟨c, hc, lower⟩ := coercive
  have hpos : 0 < A (w - u) (w - u) :=
    lt_of_lt_of_le (by have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hw); positivity)
      (lower (w - u))
  have h := expand u (w - u) 1
  rw [one_smul, add_sub_cancel, hu] at h
  linarith

#print axioms equilibrium

/-- Contraction of the isotropic fourth moment against a vector Hessian.
The Hessian indices are component, derivative, derivative. -/
def radialTerm {d : ℕ} (μ : ℝ) (H : Fin d → Fin d → Fin d → ℝ) (i : Fin d) :=
  ∑ j, ∑ k, ∑ l, μ * ((if i = j then if k = l then 1 else 0 else 0) +
    (if i = k then if j = l then 1 else 0 else 0) +
    (if i = l then if j = k then 1 else 0 else 0)) * H j k l

-- claim: P4-result-2@1
/-- Homogeneous local operator model. Assume the leading projected
strain has the isotropic fourth-moment expansion above, with vanishing
remainder, and the dilation contribution tends to (λ−μ) grad div. Use
commutation of mixed derivatives to recover the Lamé coefficients in
the Navier equation. The expansion and remainder control are inputs. -/
theorem navier {d : ℕ} (μ lam : ℝ) (H : Fin d → Fin d → Fin d → ℝ)
    (symm : ∀ j k l, H j k l = H j l k)
    (S D : ℝ → Fin d → ℝ) (i : Fin d)
    (hs : Tendsto (fun δ => S δ i - radialTerm μ H i) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hd : Tendsto (fun δ => D δ i) (𝓝[>] (0 : ℝ))
      (𝓝 ((lam - μ) * ∑ j, H j i j))) :
    Tendsto (fun δ => S δ i + D δ i) (𝓝[>] (0 : ℝ))
      (𝓝 (μ * (∑ j, H i j j) + (lam + μ) * ∑ j, H j i j)) := by
  have eq : radialTerm μ H i = μ * (∑ j, H i j j) + 2 * μ * ∑ j, H j i j := by
    unfold radialTerm
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    simp [ite_mul, mul_ite, ← Finset.mul_sum, show ∀ j, H j j i = H j i j from fun j => symm j j i]
    ring
  have h := (hs.add_const (radialTerm μ H i)).add hd
  simp only [sub_add_cancel, zero_add] at h
  rw [eq] at h
  convert h using 2
  ring

#print axioms navier

end NonLocalLib.Application.P4Elastic
