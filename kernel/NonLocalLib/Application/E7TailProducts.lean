module

public import NonLocalLib.Application.E7TailAverages
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Initial values and product bounds on cylinders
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

variable {G V Z J : E → E} {f p : E → ℝ}
variable {Gw Zw Jw : ℝ → E → E}

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] {f₀ : ℝ → E → Y}

def blend (n : ℕ) (f₀ : ℝ → E → Y) (t : ℝ) := wash n (f₀ t)
def flowFlux (U : ℝ → E → ℝ) (Zw : ℝ → E → E) (t : ℝ) := carried (U t) (Zw t)

omit [Nontrivial E] in
theorem blend_meas (hm : Measurable (Function.uncurry f₀)) (n : ℕ) :
    Measurable (Function.uncurry (blend n f₀)) := by
  have hp : Measurable (moll n : E → ℝ) := (bump E n).continuous_normed.measurable
  have hh : Measurable (fun p : (ℝ × E) × E => moll n (p.1.2-p.2) • f₀ p.1.1 p.2) :=
    (hp.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)).smul
    (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

omit [Nontrivial E] in
theorem product_meas (hu : Measurable (Function.uncurry U))
    (hz : Measurable (Function.uncurry Zw)) (n : ℕ) :
    Measurable (defect (blend n U) (blend n Zw) (blend n (flowFlux U Zw))) :=
  ((blend_meas (f₀:=flowFlux U Zw) (hu.smul hz) n).sub
    ((blend_meas hu n).smul (blend_meas hz n))).norm.pow_const 2

#print axioms blend_meas
#print axioms product_meas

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

def total (Zw : ℝ → E → E) (t : ℝ) := ∫ x, ‖Zw t x‖ ^ 2

/-- Unaveraged density and velocity on one time strip. -/
structure Data (L M T : ℝ) (U : ℝ → E → ℝ) (Zw : ℝ → E → E) : Prop where
  meas : Measurable (Function.uncurry U)
  speed : Measurable (Function.uncurry Zw)
  raw : ∀ t ∈ Icc 0 T, Raw L M (U t)
  square : ∀ᵐ t ∂during T, MemLp (Zw t) 2 volume
  budget : Integrable (total Zw) (during T)

def costError (U : ℝ → E → ℝ) (Zw : ℝ → E → E) (n : ℕ) (p : ℝ × E) :=
  mismatch n (U p.1) (Zw p.1) p.2

omit [Nontrivial E] in
theorem Data.payment (h : Data L M T U Zw) (n : ℕ) :
    ∀ᵐ t ∂during T, (∫ x, costError U Zw n (t,x)) ≤ 4*L^2*total Zw t := by
  filter_upwards [h.square,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t hz ht
  have hu := h.raw t (Ioc_subset_Icc_self ht)
  have hf := reserve_int hz L
  have he := integral_mono (hu.mismatch_int hz n)
    (wash_integrable n hf) (hu.mismatch_le hz n)
  rw [wash_integral n hf] at he
  simp only [reserve,integral_const_mul] at he
  exact he

omit [Nontrivial E] in
theorem Data.finite (h : Data L M T U Zw) (n : ℕ) :
    Integrable (costError U Zw n) (strip T E) := by
  have hm : Measurable (costError U Zw n) := product_meas h.meas h.speed n
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [h.square,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t hz ht
    exact (h.raw _ (Ioc_subset_Icc_self ht)).mismatch_int hz n
  apply (h.budget.const_mul (4*L^2)).mono'
    hm.norm.aestronglyMeasurable.integral_prod_right'
  filter_upwards [h.payment n] with t ht
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hn : ∀ x, 0 ≤ costError U Zw n (t,x) := fun _ => sq_nonneg _
  simp_rw [Real.norm_of_nonneg (hn _)]
  exact ht

#print axioms Data.payment
#print axioms Data.finite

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

def rising (A a : ℝ) (n : ℕ) := A * exp (a*scale n)

theorem rising_zero (A a : ℝ) : Tendsto (rising A a) atTop (𝓝 A) := by
  unfold rising
  simpa only [Function.comp_apply,mul_zero,exp_zero,mul_one] using ((Real.continuous_exp.continuousAt.tendsto.comp (scale_zero.const_mul a)).const_mul A)

theorem rising_pos (hA : 0 < A) (a : ℝ) (n : ℕ) : 0 < rising A a n := by
  unfold rising; positivity

omit [Nontrivial E] in
theorem wash_initial (h : Raw L M u) (hA : 0 < A) (ha : 0 < a)
    (he : ‖e‖ ≤ a) (h₀ : ∀ᵐ z ∂volume, u z ≤ A*exp (-a*‖z‖))
    (hη : 0 < η) (n : ℕ) (x : E) :
    wash n u x ≤ cap (rising A a n) η e x := by
  apply wash_le h.int
  filter_upwards [h₀] with z hz hd
  apply hz.trans
  unfold cap
  apply le_add_of_le_of_nonneg _ hη.le
  rw [plane,rising,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hA.le
  rw [exp_le_exp]
  have hh := (neg_le_abs _).trans (plane_dir he x)
  have hr := mul_le_mul_of_nonneg_left ((norm_sub_norm_le x z).trans hd.le) ha.le
  linarith only [hh,hr]

#print axioms rising_zero
#print axioms rising_pos
#print axioms wash_initial

end NonLocalLib.Application.E7Fifth.Viscous
