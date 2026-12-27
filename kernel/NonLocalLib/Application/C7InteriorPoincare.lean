module

public import NonLocalLib.Application.C7InteriorZone
public import NonLocalLib.Application.C7InteriorAnchor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · Nonlocal Poincaré inequality from a cone of short bonds

The factor two in Solves is the 1/2 in Definition 2.1 moved to the right of (2.6).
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


theorem Law.poincare [Nontrivial E] (K : Law s b k) (hΩ : Bornology.IsBounded Ω) :
    ∃ P : ℝ, 0 < P ∧ ∀ u : Fields E E, Supported Ω u → Admits k u →
      ‖u‖^2 ≤ P * form k u u := by
  obtain ⟨w,ρ,t,q,hρ,ht,hq,H⟩ := K.zone
  obtain ⟨c,hc,Hc⟩ := directions_field w hρ
  obtain ⟨R,hR⟩ := hΩ.subset_ball 0
  obtain ⟨n,hn,Hn⟩ := steps (E := E) R ht
  refine ⟨(n:ℝ)^2/(q*c),by positivity,fun u hu hi => ?_⟩
  have ha : ∀ z ∈ ball w ρ, q * ‖ax z u‖^2 ≤ (n:ℝ)^2 * cost k u z := by
    intro z hz
    obtain ⟨hz₁,hz₂⟩ := H z hz
    have h := (supported_shift hu hR z _ (Hn z hz₁)).trans (nstep (ax z u) z n)
    rw [← bond_apply] at h
    have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow] at h'
    exact (mul_le_mul hz₂ h' (sq_nonneg _) (K.nn z)).trans_eq (by unfold cost; ring)
  have hb := integral_mono_ae (μ := volume.restrict (ball w ρ))
    ((Hc u).1.const_mul q) ((Integrable.integrableOn hi).const_mul ((n:ℝ)^2))
    ((ae_restrict_mem measurableSet_ball).mono fun z hz => ha z hz)
  rw [integral_const_mul,integral_const_mul] at hb
  have hd := setIntegral_le_integral (s := ball w ρ) hi (Eventually.of_forall (cost_nn K.nn u))
  have he := ((mul_le_mul_of_nonneg_left (Hc u).2 hq.le).trans hb).trans
    (mul_le_mul_of_nonneg_left hd (sq_nonneg (n:ℝ)))
  rw [form_diag,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

def Solves (Ω : Set E) (k : E → ℝ) (f u : Fields E E) : Prop :=
  Supported Ω u ∧ Admits k u ∧ ∀ w : Fields E E, Supported Ω w → Admits k w →
    form k u w = 2 * ⟪f,w⟫

theorem Law.a_priori [Nontrivial E] (K : Law s b k) (hΩ : Bornology.IsBounded Ω) :
    ∃ P : ℝ, 0 < P ∧ ∀ f u : Fields E E, Solves Ω k f u →
      ‖u‖ ≤ P * ‖f‖ ∧ form k u u ≤ 2*P * ‖f‖^2 := by
  obtain ⟨P,hP,H⟩ := K.poincare hΩ
  refine ⟨2*P,by positivity,fun f u hu => ?_⟩
  have hf : form k u u ≤ 2*(‖f‖*‖u‖) := by
    rw [hu.2.2 u hu.1 hu.2.1]
    exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by norm_num)
  have ha : ‖u‖ ≤ 2*P*‖f‖ := by
    rcases (norm_nonneg u).eq_or_lt with he|he
    · rw [← he]; positivity
    apply le_of_mul_le_mul_right _ he
    linarith only [(H u hu.1 hu.2.1).trans (mul_le_mul_of_nonneg_left hf hP.le)]
  refine ⟨ha,hf.trans ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left ha (norm_nonneg f)]

#print axioms Law.a_priori

end NonLocalLib.Application.C7.Interior
