module

public import NonLocalLib.Kernel.KernelPerturbation
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed nonlocal forms on the actual L² space

The row conditions give integrability for every pair of L² states.
All identities are invariant under changes on sets of measure zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.KernelPerturbation
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {k : X → X → ℝ} {A G : ℝ}
local notation "V" => Lp ℝ 2 μ

def crossEntry (k : X → X → ℝ) (u v : V) (p : X × X) :=
  k p.1 p.2 * (u p.1-u p.2) * (v p.1-v p.2)

def pairIntegral (k : X → X → ℝ) (u v : V) :=
  ∫ p, crossEntry k u v p ∂μ.prod μ

theorem selfEntry (k : X → X → ℝ) (u : V) :
    pairIntegral k u u = energy μ k u := by
  simp only [pairIntegral,energy,crossEntry,mul_assoc,sq]

theorem pairSymm (k : X → X → ℝ) (u v : V) :
    pairIntegral k u v = pairIntegral k v u := by
  unfold pairIntegral
  apply integral_congr_ae
  apply ae_of_all
  intro p
  unfold crossEntry
  ring

theorem bothEnds {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ p : X × X ∂μ.prod μ, P p.1 ∧ P p.2 :=
  (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)

variable [SFinite μ]

theorem Rows.crossEntry_integrable (r : Rows μ k A G) (u v : V) :
    Integrable (crossEntry k u v) (μ.prod μ) := by
  have a (w : V) := (r.energy_estimate (Lp.stronglyMeasurable w).measurable
    (Lp.memLp w).integrable_sq).1
  apply ((((a (u+v)).sub (a u)).sub (a v)).div_const 2).congr
  filter_upwards [bothEnds (Lp.coeFn_add u v)] with p hp
  simp only [Pi.sub_apply,crossEntry,hp.1,hp.2,Pi.add_apply]
  ring

theorem Rows.add_first (r : Rows μ k A G) (u v w : V) :
    pairIntegral k (u+v) w = pairIntegral k u w + pairIntegral k v w := by
  unfold pairIntegral
  rw [← integral_add (r.crossEntry_integrable u w) (r.crossEntry_integrable v w)]
  apply integral_congr_ae
  filter_upwards [bothEnds (Lp.coeFn_add u v)] with p hp
  simp only [crossEntry,hp.1,hp.2,Pi.add_apply]
  ring

omit [SFinite μ] in
theorem scalar_first (k : X → X → ℝ) (a : ℝ) (u v : V) :
    pairIntegral k (a • u) v = a • pairIntegral k u v := by
  unfold pairIntegral
  rw [smul_eq_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [bothEnds (Lp.coeFn_smul a u)] with p hp
  simp only [crossEntry,hp.1,hp.2,Pi.smul_apply,smul_eq_mul]
  ring

def Rows.bilin (r : Rows μ k A G) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (pairIntegral k) r.add_first (scalar_first k)
    (fun u v w => by rw [pairSymm,r.add_first,pairSymm k v,pairSymm k w])
    (fun a u v => by rw [pairSymm,scalar_first,pairSymm k v])

theorem Rows.bilin_apply (r : Rows μ k A G) (u v : V) :
    r.bilin u v = pairIntegral k u v := rfl

theorem Rows.diagonal (r : Rows μ k A G) (u : V) :
    |r.bilin u u| ≤ 2*(A+G)*‖u‖^2 := by
  rw [r.bilin_apply,selfEntry]
  have s : (∫ x, u x ^ 2 ∂μ) = ‖u‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [Real.inner_apply,sq]
  rw [← s]
  exact (r.energy_estimate (Lp.stronglyMeasurable u).measurable (Lp.memLp u).integrable_sq).2

theorem Rows.bilin_bound (r : Rows μ k A G) (u v : V) :
    ‖r.bilin u v‖ ≤ 2*(A+G) * ‖u‖ * ‖v‖ := by
  have aux (x y : V) :
      2 * |r.bilin x y| ≤ 2*(A+G) * (‖x‖^2 + ‖y‖^2) := by
    have s : r.bilin y x = r.bilin x y := pairSymm k y x
    have p := abs_le.mp (r.diagonal (x+y))
    have q := abs_le.mp (r.diagonal (x-y))
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, s] at p q
    have e : ‖x+y‖^2 + ‖x-y‖^2 = 2*(‖x‖^2+‖y‖^2) := by
      rw [norm_add_sq_real, norm_sub_sq_real]
      ring
    have z := congrArg (fun a => 2*(A+G)*a) e
    cases le_total (r.bilin x y) 0 with
    | inl b => rw [abs_of_nonpos b]; linarith only [p.1,q.2,z]
    | inr b => rw [abs_of_nonneg b]; linarith only [q.1,p.2,z]
  by_cases a : u = 0
  · simp [a]
  by_cases b : v = 0
  · simp [b]
  have e := aux (‖v‖ • u) (‖u‖ • v)
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,norm_smul,Real.norm_eq_abs,
    abs_mul,abs_norm] at e
  rw [Real.norm_eq_abs]
  apply le_of_mul_le_mul_left _ (show 0 < ‖u‖*‖v‖ by positivity)
  linarith only [e]

def Rows.continuousForm (r : Rows μ k A G) : V →L[ℝ] V →L[ℝ] ℝ :=
  r.bilin.mkContinuous₂ (2*(A+G)) r.bilin_bound

theorem Rows.continuousForm_apply (r : Rows μ k A G) (u v : V) :
    r.continuousForm u v = pairIntegral k u v := rfl

theorem Rows.continuousForm_self (r : Rows μ k A G) (u : V) :
    r.continuousForm u u = energy μ k u := selfEntry k u

end NonLocalLib.Kernel.KernelPerturbation
