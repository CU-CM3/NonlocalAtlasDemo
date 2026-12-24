module

public import NonLocalLib.Kernel.HalfTaylor
public import NonLocalLib.Kernel.HalfSupremum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tao, Tian and Du, pp. 289–291, equations (24)–(26)

Write k for ρδ on the positive half line. MixedEquation integrates
2 k(|y−x|) (v(x)−v(y)) and the reflected correction in y. The local
comparison function u solves −u''=f and u'(0)=0 on its classical
extension, with u=0 on the right collar. ClassicalData bounds the
derivative of f and its Lipschitz constant on [0,2] by A.

The proof uses the quadratic barrier but estimates the corrected
one-sided defect directly. It never uses the expansion of Lemma 3.8.
-/

public section
open MeasureTheory Set NonLocalLib.Kernel.HalfRow
open scoped NNReal

namespace NonLocalLib.Application.N3

variable {A : ℝ} {u du f g : ℝ → ℝ}

-- claim: N3-t3-10@1
/-- Uniform second-order bound for the mixed problem, for every
finite-mass radial kernel with the specified second moment. Requires a
bounded pointwise solution on (0,1), the equation there with integrable
rows, the zero collar and the stated smooth extension of the local
data. Neither endpoint continuity of the nonlocal solution nor the
equation at zero is used. Existence and passage from a weak solution
to these representatives are separate. -/
theorem mixedUniform (hA : 0 ≤ A) (r : ClassicalData A u du f g)
    (zero : ∀ y ∈ Icc (1:ℝ) 2, u y = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioc (0:ℝ) 1, ∀ k : ℝ → ℝ≥0, Radial k δ →
      IntegrableOn (fun s => (k s : ℝ)) (Ioi 0) →
      ∀ v : ℝ → ℝ, MixedEquation δ k v f (Ioo 0 1) →
      (∃ B : ℝ, ∀ y ∈ Ioo 0 1, |v y| ≤ B) →
      (∀ y ∈ Icc 1 (1+δ), v y = 0) →
      sSup ((fun x => |v x - u x|) '' Ioo (0:ℝ) 1) ≤ C*δ^2 := by
  refine ⟨8*(6*(2*A)+1),by positivity,?_⟩
  rintro δ hd k p mass v eq ⟨B,hB⟩ exterior
  let _ := p.finite_increments mass
  have hu : ContinuousOn u (Icc 0 2) :=
    fun z hz => (r.du z hz).continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩ := isCompact_Icc.bddAbove_image hu.abs
  have bounded : ∃ M, ∀ y ∈ Ioo 0 1, |v y - u y| ≤ M := by
    refine ⟨B+D,?_⟩
    intro y hy
    exact (abs_sub _ _).trans (add_le_add (hB y hy)
      (hD ⟨y,⟨hy.1.le,by linarith [hy.2]⟩,rfl⟩))
  have collar (y : ℝ) (hy : y ∈ Icc 1 (1+δ)) : v y = u y := by
    rw [exterior y hy,zero y ⟨hy.1,by linarith [hd.2, hy.2]⟩]
  have rate := open_error p.horizon p.avoid hd.1 hd.2 (by positivity : 0 ≤ 2*A)
    (r.regular hA hd.2) (eq.to_increments p Ioo_subset_Ico_self) bounded collar
  apply csSup_le ((Set.nonempty_Ioo.mpr (by norm_num : (0:ℝ)<1)).image _)
  rintro _ ⟨x,hx,rfl⟩
  exact rate x hx

#print axioms mixedUniform

-- claim: N3-t3-10@1
/-- A complementary bound allowing infinite interaction mass. The
second moment and the two physical rows must be integrable. This
version assumes a continuous error on the closed body including
the interface and requires the equation at zero. -/
theorem mixedExtended (hA : 0 ≤ A) (r : ClassicalData A u du f g)
    {δ : ℝ} (hd : δ ∈ Ioc (0:ℝ) 1) {k : ℝ → ℝ≥0} (p : Radial k δ)
    {v : ℝ → ℝ} (eq : MixedEquation δ k v f)
    (cont : ContinuousOn (fun x => v x-u x) (Icc 0 (1+δ)))
    (collar : ∀ y ∈ Icc 1 (1+δ), v y = u y) :
    ∀ x ∈ Icc 0 1, |v x-u x| ≤ (8*(6*(2*A)+1))*δ^2 :=
  uniform_error p.horizon hd.1 hd.2 (by positivity) (r.regular hA hd.2)
    (eq.to_increments p (Set.Subset.refl _)) cont collar

#print axioms mixedExtended

end NonLocalLib.Application.N3
