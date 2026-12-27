module

public import NonLocalLib.Application.C7InteriorExchange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · Uniform L² control of the truncated isotropic operator

Testing with the integral of the second differences yields a square on the left.
The same bound works for every integrable weight below the radial one.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7.Interior
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open C7Weighted C7Tripods C7Tails

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open C7Fubini

variable {s r a b : ℝ} {k : E → ℝ} {u v : Fields E E} {Ω Λ : Set E}

variable {g : E → ℝ}

variable {η : E → ℝ} {A : ℝ}


theorem Weight.diff_int (G : Weight s g) (f : Fields E V) :
    Integrable (fun h => g h * ‖diff h f‖^2) := by
  refine (G.int.mul_const ((2*‖f‖)^2)).mono_nonneg
    (G.meas.mul ((diff_cont f).norm.pow 2).measurable).aestronglyMeasurable
    (Eventually.of_forall (fun h => mul_nonneg (G.nn h) (sq_nonneg _))) ?_
  exact Eventually.of_forall (fun h => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (diff_bound _ _) 2) (G.nn _))

theorem Weight.control (G : Weight s g) (f : Fields E E) (hi : Integrable (bulk s f)) :
    ⟪f,op g f⟫ ≤ ∫ h, bulk s f h := by
  rw [G.pos_pair]
  exact integral_mono (G.diff_int f) hi (fun h =>
    mul_le_mul_of_nonneg_right (G.upper h) (sq_nonneg _))

theorem Law.double [Nontrivial E] (K : Law s b k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Fields E E), Admits k u →
      ∀ g : E → ℝ, Weight s g → ‖op g u‖^2 ≤ C * (form k u (op g u) + ⟪u,op g u⟫) := by
  obtain ⟨C,hC,H⟩ := K.korn
  refine ⟨C,hC,fun u hu g G => ?_⟩
  obtain ⟨hi,he⟩ := G.exchange K hu
  rw [G.op_sq,← he,G.pos_pair,← integral_add hi (G.diff_int u),← integral_const_mul]
  refine integral_mono_of_nonneg ?_ ((hi.add (G.diff_int u)).const_mul C) ?_
  · filter_upwards with h
    rw [G.pos_pair]
    exact mul_nonneg (G.nn _) (integral_nonneg fun z => mul_nonneg (G.nn _) (sq_nonneg _))
  filter_upwards with h
  obtain ⟨hm,hb⟩ := H _ (hu.diff K h)
  exact (mul_le_mul_of_nonneg_left ((G.control _ hm).trans hb) (G.nn h)).trans_eq (by ring)

theorem Cut.uniform [Nontrivial E] (h : Cut η A) (K : Law s b k) (hΩ : Bornology.IsBounded Ω)
    (hs : tsupport η ⊆ Ω) : ∃ C : ℝ, 0 < C ∧ ∀ f u : Fields E E, Solves Ω k f u →
      ∀ g : E → ℝ, Weight s g → ‖op g (h.mul u)‖ ≤ C * ‖f‖ := by
  obtain ⟨D,hD,H⟩ := K.double
  obtain ⟨P,hP,F⟩ := K.a_priori hΩ
  obtain ⟨L,hL,L0⟩ := h.localize K hΩ hs
  have hA := h.pos
  refine ⟨D * (L+A*P),by positivity,fun f u hu g G => ?_⟩
  let v := h.mul u
  have hv : Admits k v := h.admits K hu.2.1
  have hp : ‖v‖ ≤ A * (P*‖f‖) :=
    (h.mul_norm _).trans (mul_le_mul_of_nonneg_left (F f u hu).1 hA.le)
  have hl : form k v (op g v) ≤ L * ‖f‖ * ‖op g v‖ :=
    (le_abs_self _).trans (L0 f u hu _ (G.admits K hv))
  have hi := (real_inner_le_norm v (op g v)).trans
    (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  have ht := (H v hv g G).trans (mul_le_mul_of_nonneg_left (add_le_add hl hi) hD.le)
  change ‖op g v‖ ≤ _
  rcases (norm_nonneg (op g v)).eq_or_lt with he|he
  · rw [← he]; positivity
  apply le_of_mul_le_mul_right _ he
  linarith only [ht]

#print axioms Cut.uniform

end NonLocalLib.Application.C7.Interior
