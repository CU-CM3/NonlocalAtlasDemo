module

public import NonLocalLib.Application.E7TailPath
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Distributional tests and estimates on bounded windows
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

variable {φ ψ : E → E → ℝ}

open E6Continue.Spectral

/-- Separated space-time tests in the divergence-form equation, with the
initial trace in the scalar time identity. -/
def DistributionLaw (U : ℝ → E → ℝ) (F : ℝ → E → E) (T : ℝ) :=
  ∀ f V, Probe f V → Moment T (fun t => ∫ x, f x * U t x)
    (fun t => -(∫ x, ⟪V x,F t x⟫))

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

variable {φ ψ : E → E → ℝ}

omit [Nontrivial E] in
theorem DistributionLaw.probe (h : DistributionLaw U Zw T) (n : ℕ) (x : E) :
    Moment T (fun t => blend n U t x) (fun t => rhythm n Zw t x) := by
  have hv := h _ _ ((tip_probe n).backward x)
  simp only [inner_neg_left,integral_neg,neg_neg] at hv
  exact hv

#print axioms DistributionLaw.probe

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

variable {φ ψ : E → E → ℝ}

def gap0 (f u : E → ℝ) := ∫ x, |f x-u x|

omit [Nontrivial E] in
theorem wash_distance (hf : Integrable f) (hu : Integrable u) (n : ℕ) (x : E) :
    wash n f x ≤ wash n u x + wash n (fun z => |f z-u z|) x := by
  have h₁ := wash_section n hu.locallyIntegrable x
  have h₂ := wash_section n (hf.sub hu).abs.locallyIntegrable x
  unfold wash
  erw [← integral_add h₁ h₂]
  refine integral_mono (wash_section n hf.locallyIntegrable x) (h₁.add h₂) ?_
  intro z
  simp only [Pi.sub_apply,← smul_add]
  exact smul_le_smul_of_nonneg_left (by linarith only [le_abs_self (f z-u z)])
    ((bump E n).nonneg_normed _)

omit [Nontrivial E] in
theorem trace_error (h : Raw L M (U 0)) (hu : Raw d B u)
    (hA : 0 < A) (ha : 0 < a) (he : ‖e‖ ≤ a)
    (h₀ : ∀ᵐ z ∂volume, u z ≤ A*exp (-a*‖z‖))
    (hη : 0 < η) (C : ℝ) (n : ℕ) :
    (∫ x, stock (rising A a n) η C e (blend n U) 0 x) ≤ L^2 * gap0 (U 0) u := by
  let g := fun z => |U 0 z-u z|
  have hi : Integrable g := (h.int.sub hu.int).abs
  have hb := rising_pos hA a n
  have hc : 0 ≤ᵐ[volume] g := Eventually.of_forall fun _ => abs_nonneg _
  have hw := h.average n
  have h₁ : Raw L M (blend n U 0) :=
    ⟨hw.cont.measurable,Eventually.of_forall hw.bounds,hw.int,hw.mass⟩
  have hs := h₁.stock_finite (U:=blend n U) hb hη C e
  have hm : (∫ x, stock (rising A a n) η C e (blend n U) 0 x) ≤
      ∫ x, L^2 * wash n g x := by
    apply integral_mono hs ((wash_integrable n hi).const_mul _)
    intro x
    let v := max (wash n (U 0) x - cap (rising A a n) η e x) 0
    have ht := wash_initial hu hA ha he h₀ hη n x
    have h₂ := wash_distance h.int hu.int n x
    have hv : v ≤ wash n g x := max_le (by
      change wash n (U 0) x - _ ≤ wash n (fun z => |U 0 z-u z|) x
      linarith only [h₂,ht]) (wash_nonneg hc n x)
    have hp : 0 ≤ cap (rising A a n) η e x := add_nonneg (plane_pos hb _ _).le hη.le
    have hh := (hw.bounds x).2
    have hl : v ≤ L := max_le ((sub_le_self _ hp).trans hh) hw.nn.1
    rw [stock,escalator_eq,mul_zero,mul_zero,exp_zero,one_mul,one_mul]
    change v^3 ≤ L^2 * wash n g x
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (le_max_right _ _) hl 2) hv (le_max_right _ _) (sq_nonneg _)
  rw [integral_const_mul,wash_integral n hi] at hm
  exact hm

#print axioms wash_distance
#print axioms trace_error

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

variable {φ ψ : E → E → ℝ}

theorem eliminate_cube (hη : 0 < η) (u v : ℝ) :
    u ≤ (v+η) + (1/η^2) * max (u-v) 0 ^ 3 := by
  have hx : 0 ≤ max (u-v) 0 := le_max_right _ _
  have hc : 0 ≤ (1/η^2) * max (u-v) 0 ^ 3 := by positivity
  rcases le_total (u-v) η with hh|hh
  · linarith
  have hp := hη.trans_le hh
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη.le hh 2) hp.le
  rw [max_eq_left hp.le]
  field_simp
  linarith only [h,mul_pos hη (sq_pos_of_pos hη)]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem point_envelope (hA : 0 < A) (hη : 0 < η) (hc : 0 < C) (ht : t ≤ T)
    (U : ℝ → E → ℝ) (e x : E) :
    U t x ≤ (exp (C*T)*cap A η e x + η) +
      (exp (3*C*T)/η^2) * stock A η C e U t x := by
  have hp : 0 ≤ cap A η e x := add_nonneg (plane_pos hA _ _).le hη.le
  have hh : escalator A η C e t x ≤ exp (C*T)*cap A η e x := by
    rw [escalator_eq]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hc.le)) hp
  apply (eliminate_cube hη (U t x) (escalator A η C e t x)).trans
  apply add_le_add (add_le_add_left hh _)
  rw [stock,← mul_assoc,div_mul_eq_mul_div (exp (3*C*T)),← exp_add]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    (pow_nonneg (le_max_right _ _) _)
  exact Real.one_le_exp_iff.mpr (by linarith only [mul_le_mul_of_nonneg_left ht hc.le])

theorem pay_cube (hη : 0 < η) (hg : g ≤ η^3) (he : F ≤ L^2*g) (C T : ℝ) :
    exp (3*C*T)/η^2 * F ≤ exp (3*C*T)*L^2*η := by
  apply (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hg (sq_nonneg L)))
    (by positivity : 0 ≤ exp (3*C*T)/η^2)).trans_eq
  field_simp

#print axioms eliminate_cube
#print axioms point_envelope
#print axioms pay_cube

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

variable {φ ψ : E → E → ℝ}

variable {R l : ℝ} {S : Set E}

def window (A η C L T : ℝ) (e : E) (S : Set E) :=
  (exp (C*T)*((∫ x in S, plane A e x)+ volume.real S * η) + volume.real S * η) +
    exp (3*C*T)*L^2*η

omit [Nontrivial E] in
theorem plane_window (hS : S ⊆ closedBall (0:E) R) (A : ℝ) (e : E) :
    IntegrableOn (plane A e) S := by
  have hc : Continuous (plane A e) := by unfold plane; fun_prop
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hS

omit [Nontrivial E] in
theorem compare_window (h : Raw L M (U t)) (hA : 0 < A) (hη : 0 < η) (hc : 0 < C)
    (ht : t ≤ T) (hS : S ⊆ closedBall (0:E) R)
    (hp : (∫ x, stock A η C e U t x) ≤ L^2*g) (hg : g ≤ η^3) :
    (∫ x in S, U t x) ≤ window A η C L T e S := by
  have hs : volume S < ⊤ := (measure_mono hS).trans_lt measure_closedBall_lt_top
  have hi := plane_window hS A e
  have hh : IntegrableOn (fun _ : E => η) S := integrableOn_const hs.ne
  have hj : IntegrableOn (cap A η e) S := hi.add hh
  have h₁ : IntegrableOn (fun x => exp (C*T)*cap A η e x + η) S :=
    (hj.const_mul _).add hh
  have hw := h.stock_finite (U:=U) hA hη C e
  have h₂ := hw.integrableOn (s:=S) |>.const_mul (exp (3*C*T)/η^2)
  have h₃ : (∫ x in S, stock A η C e U t x) ≤ L^2*g :=
    (setIntegral_le_integral hw (Eventually.of_forall (stock_nn _ _ _ _ _ _))).trans hp
  apply (integral_mono h.int.integrableOn (h₁.add h₂)
    (point_envelope hA hη hc ht U e)).trans
  change ∫ x in S, (exp (C*T)*cap A η e x + η) +
      (exp (3*C*T)/η^2) * stock A η C e U t x ≤ _
  rw [integral_add h₁ h₂,integral_add (hj.const_mul _) hh,integral_const_mul,
    integral_const_mul,show (∫ x in S, cap A η e x) = _ from integral_add hi hh,
    setIntegral_const,smul_eq_mul]
  exact add_le_add le_rfl (pay_cube hη hg h₃ C T)

#print axioms plane_window
#print axioms compare_window

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

variable {φ ψ : E → E → ℝ}

variable {R l : ℝ} {S : Set E}

omit [Nontrivial E] in
theorem box_finite (hu : Measurable (Function.uncurry U))
    (hm : ∀ t ∈ Icc 0 T, Raw L M (U t)) (hl : 0 < l) (S : Set E) :
    IntegrableOn (fun t => ∫ x in S, U t x) (Icc l T) := by
  have hf : Measurable (fun t => ∫ x in S, U t x) :=
    hu.stronglyMeasurable.integral_prod_right.measurable
  apply (integrableOn_const (measure_Icc_lt_top (a:=l) (b:=T) (μ:=volume)).ne
    (C:=M)).mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
  have hw := hm t ⟨hl.le.trans ht.1,ht.2⟩
  have hn : 0 ≤ᵐ[volume] U t := hw.bounds.mono fun _ hz => hz.1
  rw [Real.norm_of_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae hn))]
  exact (setIntegral_le_integral hw.int hn).trans hw.mass

#print axioms box_finite

end NonLocalLib.Application.E7Fifth.Viscous
