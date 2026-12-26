module

public import NonLocalLib.Application.I6Coefficients
public import NonLocalLib.Application.I6Pairs
public import NonLocalLib.Kernel.ExtensionFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cylindrical weak equations in fractional control

E is the weighted Sobolev space with lateral Dirichlet values from
Section 2.3. Its graph norm, weighted Poincaré estimate and continuous
trace are the background (2.4)–(2.7). The cylinder measure ρ includes
the weight y^(1-2s). The coefficient fields represent the block matrix
diag(A,1) and multiplication by c. Build the normalized integral form,
prove coercivity and solve both weak equations.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6

open NonLocalLib.Kernel.Variational NonLocalLib.Kernel.Optimality
open NonLocalLib.Kernel.Extension MeasureTheory Set
open scoped RealInnerProductSpace

variable {Z G E X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Measure Z} {ν : Measure X} {s : ℝ}

structure Cylinder (ρ : Measure Z) (ν : Measure X) (E G : Type*)
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  value : E →L[ℝ] Lp ℝ 2 ρ
  grad : E →L[ℝ] Lp G 2 ρ
  trace : E →L[ℝ] Lp ℝ 2 ν
  graph : ∀ u, ‖u‖ ^ 2 = ‖value u‖ ^ 2 + ‖grad u‖ ^ 2
  poincare : ∃ P : ℝ, 0 ≤ P ∧ ∀ u, ‖value u‖ ^ 2 ≤ P * ‖grad u‖ ^ 2
  k : ℝ
  positive : 0 < k
  matrix : Field ρ G k
  potential : Field ρ ℝ 0

theorem weak_system {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [CompleteSpace E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (coerc : IsCoercive B)
    (symm : ∀ v w, B v w = B w v) (J : E →L[ℝ] H)
    {K : Set H} (ne : K.Nonempty) (closed : IsClosed K) (cv : Convex ℝ K)
    (t : H) {μ : ℝ} (pos : 0 < μ) :
    System (fun q u => ∀ v, B u v = ⟪q, J v⟫) J K t μ := by
  let U := (solve B coerc).comp (pivotLoad J)
  have eq (q : H) (v : E) : B (U q) v = ⟪q, J v⟫ := pivotSolution_apply J B coerc q v
  have iffU (q : H) (u : E) : (∀ v, B u v = ⟪q, J v⟫) ↔ u = U q :=
    ⟨fun h => eq_solve B coerc (pivotLoad J q) h, fun h => h.symm ▸ eq q⟩
  have self : (J.comp U).IsSymmetric := by
    intro x y
    change ⟪J (U x), y⟫ = ⟪x, J (U y)⟫
    rw [real_inner_comm y, ← eq, ← eq, symm]
  exact pair_system _ J U iffU self ne closed cv t pos

namespace Cylinder

variable (D : Cylinder ρ ν E G)

def form (s : ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  (constant s)⁻¹ •
    ((innerSL ℝ).bilinearComp (D.matrix.act.comp D.grad) D.grad +
      (innerSL ℝ).bilinearComp (D.potential.act.comp D.value) D.value)

theorem form_apply (s : ℝ) (u v : E) :
    D.form s u v = (constant s)⁻¹ *
      (⟪D.matrix.act (D.grad u), D.grad v⟫ + ⟪D.potential.act (D.value u), D.value v⟫) := rfl

def bilinear (T : Set Z) (s : ℝ) (u v : E) : ℝ :=
  (constant s)⁻¹ * ((∫ x in T, ⟪D.matrix.op x (D.grad u x), D.grad v x⟫ ∂ρ) +
    ∫ x in T, ⟪D.potential.op x (D.value u x), D.value v x⟫ ∂ρ)

theorem form_integral (s : ℝ) (u v : E) :
    D.form s u v = D.bilinear univ s u v := by
  rw [form_apply, Field.integral_form, Field.integral_form, bilinear, setIntegral_univ,
    setIntegral_univ]

theorem symmetric (s : ℝ) (u v : E) : D.form s u v = D.form s v u := by
  rw [form_apply, form_apply, D.matrix.swap (D.grad u), D.potential.swap (D.value u)]

theorem coercive (hs : s ∈ Ioo (0:ℝ) 1) : IsCoercive (D.form s) := by
  have dc := constant_pos hs
  obtain ⟨P, hp, bound⟩ := D.poincare
  have pk := D.positive
  refine ⟨((constant s)⁻¹ * D.k) / (P + 1), by positivity, fun u => ?_⟩
  have lower := D.matrix.elliptic (D.grad u)
  have extra := D.potential.elliptic (D.value u)
  rw [zero_mul] at extra
  have pn : ‖u‖ ^ 2 ≤ (P + 1) * ‖D.grad u‖ ^ 2 := by
    rw [D.graph, add_mul, one_mul]
    exact add_le_add (bound u) le_rfl
  rw [form_apply, mul_assoc, ← sq]
  calc
    _ ≤ (constant s)⁻¹ * D.k / (P + 1) * ((P + 1) * ‖D.grad u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left pn (by positivity)
    _ = (constant s)⁻¹ * (D.k * ‖D.grad u‖ ^ 2) := by
      rw [← mul_assoc, div_mul_cancel₀ _ (by positivity : P + 1 ≠ 0), mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (lower.trans (le_add_of_nonneg_right extra))
      (by positivity)

variable [CompleteSpace E]

-- claim: I6-t3-11@1
/-- Theorem 3.11 (p. 9). Use the weighted Hilbert space data of
(2.4)–(2.7) and the pointwise matrix and potential bounds. Derive
coercivity of (2.10) and solve (3.6) and (3.7) with the actual L² box.
The result gives a unique optimal pair and both directions of (3.8).
The Hilbert space, Poincaré and trace theorems in Section 2 are inputs. -/
theorem extended_system (hs : s ∈ Ioo (0 : ℝ) 1)
    {lo hi : Lp ℝ 2 ν} (hab : ∀ᵐ x ∂ν, lo x ≤ hi x) (t : Lp ℝ 2 ν)
    {μ : ℝ} (pos : 0 < μ) :
    System (fun q u => ∀ v, D.bilinear univ s u v = ⟪q, D.trace v⟫)
      D.trace (boxOf ν lo hi) t μ := by
  simp_rw [← D.form_integral]
  exact weak_system _ (D.coercive hs) (D.symmetric s) D.trace
    (boxOf_nonempty hab) (boxOf_closed ν lo hi) (boxOf_convex ν lo hi) t pos

#print axioms extended_system

end Cylinder

end NonLocalLib.Application.I6
