module

public import NonLocalLib.Application.N3EnergyPrimitive
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · The weak derivative and the local space S₀

Tao, Tian and Du (2017), pp. 286–287. The distributional
derivative supplied by compactness gives a representative
that is a constant plus the primitive of an L² function. This
is the exact Sobolev convention of the local weak problem.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Energy
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel
open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Neumann NonLocalLib.Kernel.Isotropic
open scoped Classical ContDiff RealInnerProductSpace

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J
local notation "X" => Lp ℝ 2 (volume : Measure ℝ)
local notation "Y" => Lp ℝ 2 μ


variable {g d : X} {q : ℝ → ℝ}

theorem integrable_pair {f v : ℝ → ℝ} (h : MemLp f 2 μ) (i : MemLp v 2 μ) :
    Integrable (fun x => f x * v x) μ := h.integrable_mul i

def WeakDerivative (g d : X) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ J →
    (∫ x, d x * φ x) = -(∫ x, g x * fderiv ℝ φ x 1)

theorem WeakDerivative.against (h : WeakDerivative g d) (hq : Probe q)
    (z : (∫ x in J, q x) = 0) :
    (∫ x in J, q x * (g x - primitive d x)) = 0 := by
  obtain ⟨hp, hd⟩ := hq.antiderivative z
  have e := h _ hp.smooth hp.compact hp.inside
  simp_rw [hd] at e
  have e₁ : (∫ x in J, d x * primitive q x) = ∫ x, d x * primitive q x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx => by rw [hp.zero hx, mul_zero])
  have e₂ : (∫ x in J, g x * q x) = ∫ x, g x * q x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx => by rw [hq.zero hx, mul_zero])
  rw [← e₁, ← e₂] at e
  have hi := continuous_sq hq.smooth.continuous
  have hg : MemLp (fun x => g x) 2 μ := (Lp.memLp g).mono_measure Measure.restrict_le_self
  have ht : MemLp (fun x => d x) 2 μ := (Lp.memLp d).mono_measure Measure.restrict_le_self
  have id' := ht.integrable (by norm_num)
  have hj := continuous_sq (primitive_cont id')
  simp_rw [mul_sub]
  rw [integral_sub (integrable_pair hi hg) (integrable_pair hi hj),
    primitive_test (hi.integrable (by norm_num)) z id']
  simp_rw [flux, neg_mul, mul_comm (primitive q _) _, mul_comm (q _) (g _)]
  rw [integral_neg, e, neg_neg, sub_self]

/-- A test annihilator for all smooth compactly supported
functions of integral zero is a constant on the interval. -/
theorem constant_of_tests {f : ℝ → ℝ} (hf : MemLp f 2 μ)
    (h : ∀ q, Probe q → (∫ x in J, q x) = 0 → (∫ x in J, q x * f x) = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂μ, f x = c := by
  obtain ⟨b,hb,eb⟩ := bump
  let c := ∫ x in J, b x * f x
  have hb' := continuous_sq hb.smooth.continuous
  have hc : MemLp (fun _ : ℝ => c) 2 μ := memLp_const _
  refine ⟨c, ?_⟩
  have hh : ∀ᵐ x ∂volume, x ∈ J → f x - c = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (IntegrableOn.locallyIntegrableOn (show IntegrableOn (fun x => f x - c) J volume from
        (hf.sub hc).integrable (by norm_num)))
    intro q hq hqc hqs
    have p : Probe q := ⟨hq,hqc,hqs⟩
    have hq' := continuous_sq hq.continuous
    let a := ∫ x in J, q x
    have hz : (∫ x in J, q x - a*b x) = 0 := by
      rw [integral_sub (hq'.integrable (by norm_num)) ((hb'.integrable (by norm_num)).const_mul _),
        integral_const_mul, eb, mul_one, show (∫ x in J, q x) = a from rfl, sub_self]
    have e := h _ (p.sub_scaled hb a) hz
    simp_rw [sub_mul, mul_assoc] at e
    rw [integral_sub (integrable_pair hq' hf) ((integrable_pair hb' hf).const_mul _),
      integral_const_mul] at e
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := J) (fun x hx => by rw [p.zero hx, zero_smul])]
    change (∫ x in J, q x * (f x - c)) = 0
    simp_rw [mul_sub]
    rw [integral_sub (integrable_pair hq' hf) (integrable_pair hq' hc), integral_mul_const]
    exact e
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mpr hh] with x hx
  exact sub_eq_zero.mp hx

theorem WeakDerivative.sobolev (h : WeakDerivative g d) : Sobolev g d := by
  have hg : MemLp (fun x => g x) 2 μ := (Lp.memLp g).mono_measure Measure.restrict_le_self
  have hd : MemLp (fun x => d x) 2 μ := (Lp.memLp d).mono_measure Measure.restrict_le_self
  obtain ⟨c,hc⟩ := constant_of_tests (hg.sub
    (continuous_sq (primitive_cont (hd.integrable (by norm_num))))) (fun _ hq => h.against hq)
  refine ⟨hd,c,?_⟩
  filter_upwards [hc] with x hx
  exact (sub_eq_iff_eq_add.mp hx)

theorem first_sobolev (h : FirstOrder J g) : ∃ d : X, Sobolev g d := by
  obtain ⟨d,hd⟩ := h 1 (by norm_num)
  exact ⟨d,WeakDerivative.sobolev hd⟩

#print axioms first_sobolev

end NonLocalLib.Application.N3.Energy
