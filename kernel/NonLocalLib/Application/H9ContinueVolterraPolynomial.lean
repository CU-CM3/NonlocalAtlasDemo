module

public import NonLocalLib.Application.H9ContinueVolterraFractional
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import NonLocalLib.Application.H9ContinueWeakScheme
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!
# H9 · Time primitives of every Taylor monomial
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology MeasureTheory
open NonLocalLib.Kernel.SectorIntegral

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r t q a C : ℝ} {z d : ℂ} {cfl : Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

variable {M : Submodule ℂ (E × E)} {p T y s : ℝ}

theorem gamma_integrable (ha : 0 < α) (ht : 0 < t) :
    IntegrableOn (gammaWeight α) (Ioo 0 t) := by
  have hi : IntegrableOn (fun s : ℝ => s^(α-1)) (Ioo 0 t) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr (by linarith)
  have h' : IntegrableOn (fun s : ℝ => (↑(s^(α-1)):ℂ) / (Real.Gamma α:ℂ)) (Ioo 0 t) :=
    (hi.ofReal (𝕜 := ℂ)).div_const _
  apply h'.congr_fun _ measurableSet_Ioo
  intro s hs
  exact (gamma_pos _ hs.1).symm

theorem gamma_integral (ha : 0 < α) (ht : 0 < t) :
    (∫ s in Ioo 0 t, gammaWeight α s) = gammaWeight (1+α) t := by
  have he : (∫ s in Ioo 0 t, gammaWeight α s) =
      ∫ s in Ioo 0 t, (↑(s^(α-1)):ℂ) / (Real.Gamma α:ℂ) :=
    setIntegral_congr_fun measurableSet_Ioo (fun _ hs => gamma_pos _ hs.1)
  rw [he,integral_div,integral_complex_ofReal,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.le,
    integral_rpow (.inl (by linarith : -1 < α-1)),sub_add_cancel,
    Real.zero_rpow ha.ne',sub_zero,ofReal_div,div_div,add_comm (1:ℝ) α,
    gamma_pos _ ht,Real.Gamma_add_one ha.ne',add_sub_cancel_right,ofReal_mul]

theorem divided_gamma (i : ℕ) (ht : 0 < t) :
    gammaWeight ((i:ℝ)+1) t = divided i t := by
  rw [gamma_pos _ ht,add_sub_cancel_right,Real.rpow_natCast,Real.Gamma_nat_eq_factorial,
    ofReal_pow,ofReal_natCast,divided]

theorem scalar_mul (p α : ℝ) (hz : z ≠ 0) :
    scalarMode α z * scalarMode p z = scalarMode (p+α) z := by
  rw [scalarMode,scalarMode,scalarMode,← cpow_add _ _ hz,← ofReal_add,neg_add_rev]

theorem frac_divided (h : Stable k α cfl β θ) (i : ℕ) (ht : 0 < t) :
    fracI α (divided i) t = gammaWeight ((i:ℝ)+1+α) t := by
  by_cases hi : i = 0
  · subst i
    simp only [fracI,divided,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,
      smul_eq_mul,mul_one,Nat.cast_zero,zero_add,gamma_integral h.pos ht]
  have hp : 1 < (i:ℝ)+1 := lt_add_of_pos_left _ (by exact_mod_cast Nat.pos_of_ne_zero hi)
  have hq : 1 < (i:ℝ)+1+α := hp.trans (lt_add_of_pos_right _ h.pos)
  have hx : fracI α (divided i) t =
      fracI α (fun u => bromwich 1 u (scalarMode ((i:ℝ)+1))) t := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    dsimp only
    rw [scalar_inverse h hp zero_lt_one,divided_gamma _ (sub_pos.mpr hs.2)]
  rw [hx,(scalar_decay h hp).frac_bromwich h.pos zero_lt_one,← scalar_inverse h hq zero_lt_one t]
  unfold bromwich exponential
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  have hn : line 1 y ≠ 0 := slitPlane_ne_zero (Or.inl (by simp [line]))
  simp only [smul_eq_mul,scalar_mul _ _ hn]

#print axioms frac_divided

end NonLocalLib.Application.H9Continue
