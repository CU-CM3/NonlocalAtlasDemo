module

public import NonLocalLib.Kernel.Variational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B2 · Lifted constraints and interface balance

Variational models for the 2019 abstract. The exact localization laws
are not available in that abstract. In particular these statements
take the requisite coercivity and trace maps as hypotheses.
-/

@[expose] public section

open NonLocalLib.Kernel

noncomputable section

namespace NonLocalLib.Application.B2Variational

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- claim: B2-result-1@1
/-- Dirichlet model with prescribed lift g and homogeneous space V.
Coercivity is required only on V. Derive unique solvability on g+V
and a bound for the homogeneous remainder in terms of the shifted
load. Showing that a specified variable horizon satisfies the lower
bound remains a separate analytical question. -/
theorem lifted (A : H →L[ℝ] H →L[ℝ] ℝ) (V : Submodule ℝ H) [CompleteSpace V]
    (f : StrongDual ℝ H) (g : H) {c : ℝ} (hc : 0 < c)
    (coercive : ∀ v ∈ V, c * ‖v‖ ^ 2 ≤ A v v) :
    (∃! u, u - g ∈ V ∧ ∀ v ∈ V, A u v = f v) ∧
      ∀ u, u - g ∈ V → (∀ v ∈ V, A u v = f v) → ‖u - g‖ ≤ ‖f - A g‖ / c := by
  let B := A.bilinearComp V.subtypeL V.subtypeL
  have hB : IsCoercive B := by
    refine ⟨c, hc, fun v => ?_⟩
    rw [mul_assoc, ← sq]
    exact coercive _ v.property
  let rhs := (f - A g).comp V.subtypeL
  obtain ⟨w, hw, unique⟩ := Variational.existsUnique B hB rhs
  have htest (u v : H) (eq : A u v = f v) : A (u - g) v = (f - A g) v := by
    simp [eq]
  constructor
  · refine ⟨(w : H) + g, ⟨by simp, ?_⟩, ?_⟩
    · intro v hv
      have he : A w v = f v - A g v := hw ⟨v, hv⟩
      simp [he]
    · rintro u ⟨hu, h⟩
      have ht : (⟨u - g, hu⟩ : V) = w :=
        unique _ (fun v => htest u v (h v v.property))
      exact sub_eq_iff_eq_add.mp (congrArg Subtype.val ht)
  · intro u hu h
    apply Variational.norm_le_div_of_energy _ hc (norm_nonneg _)
    apply (coercive _ hu).trans
    rw [htest _ _ (h _ hu)]
    exact (le_abs_self _).trans ((f - A g).le_opNorm _)

#print axioms lifted

-- claim: B2-result-1@1
/-- Neumann model with a constant mode e and normalized mean m. For a
form annihilating e on both sides and coercive on mean-zero fields,
show that a load admits a unique mean-zero solution against all tests
exactly when its total action on constants vanishes. Recover all solutions
by adding multiples of e. Volume and boundary
loads are combined in f. Their trace bounds are not proved here. -/
theorem neumann [CompleteSpace H] (A : H →L[ℝ] H →L[ℝ] ℝ)
    (m f : StrongDual ℝ H) (e : H) (he : m e = 1)
    (constants : ∀ v, A v e = 0 ∧ A e v = 0)
    {c : ℝ} (hc : 0 < c) (coercive : ∀ v, m v = 0 → c * ‖v‖ ^ 2 ≤ A v v) :
    (∃! u, m u = 0 ∧ (∀ v, A u v = f v) ∧
      ∀ w, (∀ v, A w v = f v) ↔ ∃ r : ℝ, w = u + r • e) ↔ f e = 0 := by
  constructor
  · rintro ⟨u, ⟨_, hu, _⟩, _⟩
    exact (hu e).symm.trans (constants u).1
  intro hf
  let V := m.ker
  let : CompleteSpace V := m.isClosed_ker.completeSpace_coe
  obtain ⟨u, ⟨hu, h⟩, unique⟩ := (lifted A V f 0 hc coercive).1
  rw [sub_zero] at hu
  have allTests : ∀ v, A u v = f v := by
    intro v
    have hv : v - m v • e ∈ V := by
      change m (v - m v • e) = 0
      simp [he]
    simpa [(constants u).1, hf] using h _ hv
  have normUnique (v : H) (hv : m v = 0) (hv' : ∀ w, A v w = f w) : v = u :=
    unique _ ⟨by rw [sub_zero]; exact hv, fun w _ => hv' w⟩
  refine ⟨u, ⟨hu, allTests, ?_⟩, fun v hv => normUnique v hv.1 hv.2.1⟩
  intro w
  constructor
  · intro hw
    refine ⟨m w, sub_eq_iff_eq_add.mp (normUnique _ (by simp [he]) ?_)⟩
    intro v
    simp [hw, (constants v).2]
  · rintro ⟨r, rfl⟩ v
    simp [allTests, (constants v).2]

#print axioms neumann

-- claim: B2-result-3@1
/-- Transmission model. Let F and G be local and nonlocal weak
residuals on opposite sides of an interface. If the local trace has a
bounded right inverse, joint balance on all matching tests is equivalent
to a unique common flux acting with opposite signs. The existence of
such traces for heterogeneous localization is an extra assumption. -/
theorem transmission {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : X →L[ℝ] Z) (U : Y →L[ℝ] Z) (S : Z →L[ℝ] X)
    (lift : ∀ z, T (S z) = z) (F : StrongDual ℝ X) (G : StrongDual ℝ Y) :
    (∀ x y, T x = U y → F x + G y = 0) ↔
      ∃! q : StrongDual ℝ Z, (∀ x, F x = q (T x)) ∧ (∀ y, G y = -q (U y)) := by
  constructor
  · intro matchTest
    refine ⟨F.comp S, ⟨?_, ?_⟩, ?_⟩
    · intro x
      have h := matchTest (x - S (T x)) 0 (by simp [lift])
      simpa [sub_eq_zero] using h
    · intro y
      have h := matchTest (S (U y)) y (lift _)
      change G y = -F (S (U y))
      linarith
    · rintro q ⟨h, _⟩
      ext z
      simpa [lift] using (h (S z)).symm
  · rintro ⟨q, ⟨hx, hy⟩, _⟩ x y heq
    rw [hx, hy, heq, add_neg_cancel]

#print axioms transmission

end NonLocalLib.Application.B2Variational
