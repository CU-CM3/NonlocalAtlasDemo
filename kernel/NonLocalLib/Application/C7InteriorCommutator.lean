module

public import NonLocalLib.Application.C7InteriorVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · A global weak equation estimate with only the test norm on the right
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

variable {η : E → ℝ} {A : ℝ}


variable [Nontrivial E]

theorem Cut.error (h : Cut η A) (K : Law s b k) (hu : Admits k u) (hv : Admits k v)
    {L : ℝ} (hL : 0 < L) :
    |form k (h.mul u) v - form k u (h.mul v)| ≤
      A * (form k u u / L + (∫ z, moment k z) * (L+‖u‖)) * ‖v‖ := by
  have i := form_integrable K (h.admits K hu) hv
  have j := form_integrable K hu (h.admits K hv)
  let G (z : E) := A * (cost k u z / L + moment k z * (L+‖u‖)) * ‖v‖
  have hg : Integrable G :=
    (((Integrable.div_const hu L).add (K.moment_int.mul_const _)).const_mul A).mul_const _
  have he : (∫ z, G z) = A * (form k u u / L + (∫ z, moment k z) * (L+‖u‖)) * ‖v‖ := by
    unfold G
    rw [integral_mul_const,integral_const_mul,integral_add (Integrable.div_const hu L)
      (K.moment_int.mul_const _),integral_mul_const,integral_div,form_diag]
  rw [← he,form,form,← integral_sub i j,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (i.sub j).norm hg ?_)
  intro z
  dsimp only
  rw [← mul_sub,norm_mul,Real.norm_of_nonneg (K.nn z), Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (h.bond_error z u v) (K.nn z)).trans ?_
  unfold G cost moment
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
  have hq := mul_nonneg (mul_nonneg h.pos.le (K.nn z))
    (sq_nonneg (L * scale z - ‖bond z u‖))
  field_simp
  linarith only [hq]

theorem Cut.localize (h : Cut η A) (K : Law s b k) (hΩ : Bornology.IsBounded Ω)
    (hs : tsupport η ⊆ Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ f u : Fields E E, Solves Ω k f u →
      ∀ v : Fields E E, Admits k v → |form k (h.mul u) v| ≤ C * ‖f‖ * ‖v‖ := by
  obtain ⟨P,hP,H⟩ := K.a_priori hΩ
  let J := ∫ z, moment k z
  have hJ : 0 ≤ J := integral_nonneg K.moment_nn
  have hA := h.pos
  refine ⟨A * (2*P+J*(1+P)) + 2*A,by positivity,fun f u hu v hv => ?_⟩
  obtain ⟨hp,hq⟩ := H f u hu
  rcases (norm_nonneg f).eq_or_lt with he|hf
  · rw [← he,mul_zero] at hp
    have hz := norm_eq_zero.mp (le_antisymm hp (norm_nonneg _))
    have hm := h.mul_norm u
    rw [show ‖u‖ = 0 by rw [hz,norm_zero],mul_zero] at hm
    have hc : h.mul u = 0 := norm_eq_zero.mp (le_antisymm hm (norm_nonneg _))
    simp [hc,form,← he]
  have hx : form k u u / ‖f‖ ≤ 2*P*‖f‖ := (div_le_iff₀ hf).mpr (by linarith only [hq])
  have err := (h.error K hu.2.1 hv hf).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hx
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hp) hJ)) hA.le) (norm_nonneg v))
  have rhs : |form k u (h.mul v)| ≤ 2*(‖f‖*(A*‖v‖)) := by
    rw [hu.2.2 _ (h.mul_supported hs v) (h.admits K hv),abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (h.mul_norm _) (norm_nonneg _))) (by norm_num)
  rw [abs_le] at err rhs ⊢
  constructor <;> linarith only [err.1,err.2,rhs.1,rhs.2]

#print axioms Cut.localize

end NonLocalLib.Application.C7.Interior
