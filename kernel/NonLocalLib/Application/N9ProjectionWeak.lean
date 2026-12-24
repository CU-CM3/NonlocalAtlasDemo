module

public import NonLocalLib.Application.N9ProjectionTest
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# N9 · Weak divergence on the periodic cell

Du and Tian, arXiv:1805.08261v2 (2019), Corollary 8 on pp. 11–12.
https://arxiv.org/pdf/1805.08261v2

Test the velocity by actual L² gradients. The local tests use physical
coordinate derivatives. The nonlocal gradient uses the integral Fourier
symbol (3.9), with existence and uniqueness proved for every smooth test.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N9.LocalLimit
open MeasureTheory Set Real Filter Topology UnitAddTorus
open scoped ComplexConjugate

local instance weakHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

variable {B : ℝ → ℝ} {φ : Test d} {G : TestField d} {g u : VectorSignal d}
    {β δ : ℝ} {ω w : ℝ → ℝ}

def Admissible (B : ℝ → ℝ) : Prop := ∀ r : ℝ, 1 ≤ r → 0 < B r ∧ B r ≤ r

theorem gradient_test_exists (hb : Admissible B) (h : Derivative φ G) :
    ∃! g : VectorSignal d, GradientTest B φ g := by
  let a (j : Fin d) (k : Freq d) :=
    Complex.I * B (radius k) * direction k j * mFourierCoeff φ k
  have hx (j : Fin d) (k : Freq d) : ‖a j k‖ ≤ ‖coeff (testField G j) k‖ := by
    rw [h.classical k j]
    by_cases hk : k = 0
    · simp [a,hk,direction]
    obtain ⟨hp,hb'⟩ := hb _ (radius_lower hk)
    simp only [a,id,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp,abs_of_pos (hp.trans_le hb')]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb' (norm_nonneg _)) (abs_nonneg _)) (norm_nonneg _)
  have hs (j : Fin d) : Summable (fun k => ‖a j k‖ ^ 2) :=
    (coeff_square (testField G j)).of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun k => pow_le_pow_left₀ (norm_nonneg _) (hx j k) 2)
  choose g hg using fun j => signal_exists (a j) (hs j)
  exact ⟨g,fun k j => hg j k, fun v hv => funext fun j =>
    coeff_ext fun k => (hv k j).trans (hg j k).symm⟩

def pairing (g u : VectorSignal d) : ℂ :=
  ∑ j, ∫ x, conj (g j x) * u j x

lemma pairing_fourier (hg : GradientTest B φ g) (u : VectorSignal d) :
    HasSum (fun k => -Complex.I * B (radius k) * conj (mFourierCoeff φ k) *
      dot k (vectorCoeff u k)) (pairing g u) := by
  have hh (j : Fin d) : HasSum (fun k => conj (coeff (g j) k) * coeff (u j) k)
      (∫ x, conj (g j x) * u j x) := hasSum_prod_mFourierCoeff (g j) (u j)
  apply HasSum.congr_fun (hasSum_sum fun j _ => hh j)
  intro k
  simp only [dot,vectorCoeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hg k j]
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
  ring

def Transverse (u : VectorSignal d) : Prop :=
  ∀ k ≠ 0, dot k (vectorCoeff u k) = 0

lemma annihilates (hu : Transverse u) (hg : GradientTest B φ g) :
    pairing g u = 0 := by
  rw [← (pairing_fourier hg u).tsum_eq]
  have hz : (∑' _k : Freq d, (0 : ℂ)) = 0 := by simp
  rw [← hz]
  apply tsum_congr
  intro k
  by_cases hk : k = 0
  · simp [hk,dot,direction]
  · rw [hu k hk,mul_zero]

lemma detect (hb : Admissible B) {k : Freq d} (hk : k ≠ 0)
    (hg : GradientTest B (mFourier k) g) (hu : pairing g u = 0) :
    dot k (vectorCoeff u k) = 0 := by
  rw [← (pairing_fourier hg u).tsum_eq,tsum_eq_single k] at hu
  · rw [monomial_coeff,ite_eq_left rfl,map_one,mul_one] at hu
    exact (mul_eq_zero.mp hu).resolve_left (mul_ne_zero
      (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr
      (hb _ (radius_lower hk)).1.ne'))
  · intro l hl
    simp [monomial_coeff,hl]

/-- Distributional ordinary divergence, via the physical integrals
against all smooth periodic scalar tests and their classical derivatives. -/
def OrdinaryFree (u : VectorSignal d) : Prop :=
  ∀ (φ : Test d) (G : TestField d), Smooth φ → Derivative φ G → pairing (testField G) u = 0

/-- Distributional divergence for multiplier B, via the corresponding
L² test gradients. -/
def NonlocalFree (B : ℝ → ℝ) (u : VectorSignal d) : Prop :=
  ∀ (φ : Test d), Smooth φ → ∀ g : VectorSignal d, GradientTest B φ g → pairing g u = 0

lemma ordinary_transverse : OrdinaryFree u ↔ Transverse u := by
  constructor
  · intro hu k hk
    have hm := monomial_derivative k
    exact detect (B := id) (fun r hr => ⟨zero_lt_one.trans_le hr,le_refl r⟩)
      hk hm.classical (hu _ _ (monomial_smooth k) hm)
  · intro hu φ G _ hG
    exact annihilates hu hG.classical

lemma nonlocal_transverse (hb : Admissible B) : NonlocalFree B u ↔ Transverse u := by
  constructor
  · intro hu k hk
    obtain ⟨g,hg,_⟩ := gradient_test_exists hb (monomial_derivative k)
    exact detect hb hk hg (hu _ (monomial_smooth k) g hg)
  · intro hu φ _ g hg
    exact annihilates hu hg

lemma admissible_gradient (H : Data d ω w β) (hδ : 0 < δ) :
    Admissible (gradient d w δ) := by
  obtain ⟨K,_,h⟩ := H.uniform
  intro r hr
  exact ⟨(h δ r hδ hr).gradient,
    (H.gradient_envelope hδ (zero_lt_one.trans_le hr)).2⟩

-- claim: N9-result-2@1
/-- Corollary 8. For every periodic L² velocity, ordinary and nonlocal
divergence vanish together in distributions. The gradient (3.9) is
positive on every nonzero frequency, and every smooth test has a
unique L² nonlocal gradient. The velocity need not have mean zero. -/
theorem divergenceEquivalence (H : Data d ω w β) (hδ : 0 < δ) :
    (∀ k : Freq d, k ≠ 0 → 0 < gradient d w δ (radius k)) ∧
    (∀ φ : Test d, Smooth φ → ∃! g : VectorSignal d, GradientTest (gradient d w δ) φ g) ∧
    ∀ u : VectorSignal d, NonlocalFree (gradient d w δ) u ↔ OrdinaryFree u := by
  have hb := admissible_gradient H hδ
  refine ⟨fun k hk => (hb _ (radius_lower hk)).1,?_, fun _ =>
    (nonlocal_transverse hb).trans ordinary_transverse.symm⟩
  intro φ hφ
  obtain ⟨G,hG⟩ := hφ.has_derivative
  exact gradient_test_exists hb hG

#print axioms pairing_fourier
#print axioms ordinary_transverse
#print axioms nonlocal_transverse
#print axioms divergenceEquivalence

end NonLocalLib.Application.N9.LocalLimit
