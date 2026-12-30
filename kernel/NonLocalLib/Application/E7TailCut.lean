module

public import NonLocalLib.Application.E7TailRadial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Odd truncations of the velocity kernel
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ : ℝ}

theorem invpower_step (ha : 0 < α) (hx : 0 < a) (hxy : a ≤ b) :
    (a^(-α)-b^(-α))*a ≤ α * a^(-α) * (b-a) := by
  rcases hxy.eq_or_lt with rfl | ht
  · simp
  have hd (x : ℝ) (h : 0 < x) : HasDerivAt (fun z => z^(-α))
      ((-α)*x^(-α-1)) x := Real.hasDerivAt_rpow_const (Or.inl h.ne')
  obtain ⟨x,hx',he⟩ := exists_hasDerivAt_eq_slope (fun z => z^(-α)) (fun z => (-α)*z^(-α-1)) ht
    (fun z hz => (hd z (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => hd z (hx.trans hz.1))
  have he' := (eq_div_iff (sub_pos.mpr ht).ne').mp he
  have hl := Real.rpow_le_rpow_of_nonpos hx hx'.1.le (show -α-1 ≤ 0 by linarith)
  calc
    _ = α*x^(-α-1)*a*(b-a) := by linarith only [congrArg (fun q => q*a) he']
    _ ≤ α*a^(-α-1)*a*(b-a) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hl ha.le) hx.le) (sub_nonneg.mpr ht.le)
    _ = _ := by rw [mul_assoc α,Real.rpow_sub_one hx.ne']; field_simp

#print axioms invpower_step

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

variable {ρ₀ : E → ℝ} {ρseq Useq : ℕ → E → ℝ} {Zseq : ℕ → E → E}

variable {Wseq : ℕ → ℝ → E → ℝ} {Vseq : ℕ → ℝ → E → E}
    {radii : ℕ → ℝ} {I : Set ℝ}

variable {h₀ : E} {j m₀ : ℕ}

def capped (α r : ℝ) (e y : E) := ⟪e,y⟫ * (max r ‖y‖)^(-α)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem capped_step (ha : 0 < α) (hr : 0 < r) (he : ‖e‖ ≤ 1)
    (hy : ‖y‖ ≤ ‖x‖) :
    |capped α r e y - capped α r e x| ≤
      (α+1)*(max r ‖y‖)^(-α)*‖y-x‖ := by
  let a := max r ‖y‖
  let b := max r ‖x‖
  have h₁ : 0 < a := hr.trans_le (le_max_left ..)
  have h₂ : a ≤ b := max_le_max le_rfl hy
  have h₃ : b-a ≤ ‖y-x‖ := by
    rw [sub_le_iff_le_add]
    apply max_le
    · exact (le_max_left _ _).trans (le_add_of_nonneg_left (norm_nonneg _))
    exact (norm_le_norm_sub_add x y).trans
      (add_le_add (le_of_eq (norm_sub_rev ..)) (le_max_right ..))
  have h₄ := Real.rpow_le_rpow_of_nonpos h₁ h₂ (neg_nonpos.mpr ha.le)
  have h₅ (z : E) : |⟪e,z⟫| ≤ ‖z‖ :=
    (abs_real_inner_le_norm ..).trans (mul_le_of_le_one_left (norm_nonneg _) he)
  have hp : 0 ≤ a^(-α) := Real.rpow_nonneg h₁.le _
  have hq : 0 ≤ b^(-α) := Real.rpow_nonneg (h₁.le.trans h₂) _
  have hc := mul_le_mul_of_nonneg_left h₃ (mul_nonneg ha.le hp)
  calc
    _ = |(a^(-α)-b^(-α))*⟪e,y⟫ + b^(-α)*⟪e,y-x⟫| := by
      rw [inner_sub_right]; unfold capped a b; ring_nf
    _ ≤ _ := by
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h₄),abs_of_nonneg hq]
      apply (add_le_add
        (mul_le_mul_of_nonneg_left ((h₅ y).trans (le_max_right r _)) (sub_nonneg.mpr h₄))
        (mul_le_mul h₄ (h₅ _) (abs_nonneg _) hp)).trans
      change (a^(-α)-b^(-α))*a + a^(-α)*‖y-x‖ ≤ (α+1)*a^(-α)*‖y-x‖
      linarith only [invpower_step ha h₁ h₂,hc]

#print axioms capped_step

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

variable {ρ₀ : E → ℝ} {ρseq Useq : ℕ → E → ℝ} {Zseq : ℕ → E → E}

variable {Wseq : ℕ → ℝ → E → ℝ} {Vseq : ℕ → ℝ → E → E}
    {radii : ℕ → ℝ} {I : Set ℝ}

variable {h₀ : E} {j m₀ : ℕ}

def factor (α : ℝ) := (α+1)*2^α

def cushion (α r : ℝ) (y : E) := radial α y * min ‖y‖ r

theorem factor_ge (ha : 1 ≤ α) : 1 ≤ factor α := by
  exact one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow (by norm_num) (by linarith))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
omit [InnerProductSpace ℝ E] in
theorem cap_compare (ha : 1 ≤ α) (hy : y ≠ 0) (hr : 0 < r)
    (h₁ : r ≤ a) (h₂ : ‖y‖ ≤ 2*a) :
    a^(-α) * r ≤ 2^α * cushion α r y := by
  have hp := norm_pos_iff.mpr hy
  have hq : 0 < a := hr.trans_le h₁
  unfold cushion radial
  rcases le_total r ‖y‖ with h | h
  · rw [min_eq_right h,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hr.le
    have h' := Real.rpow_le_rpow_of_nonpos (half_pos hp) (by linarith : ‖y‖/2 ≤ a)
      (show -α ≤ 0 by linarith)
    rw [Real.div_rpow hp.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul] at h'
    exact h'.trans_eq (mul_comm ..)
  · rw [min_eq_left h]
    have hu := Real.rpow_le_rpow_of_nonpos hp (h.trans h₁) (show -α+1 ≤ 0 by linarith)
    rw [Real.rpow_add_one hq.ne',Real.rpow_add_one hp.ne'] at hu
    exact ((mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg hq.le _)).trans hu).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) (by linarith)))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem capped_limit (ha : 1 ≤ α) (hr : 0 < r) (hr' : r ≤ R) (he : ‖e‖ ≤ 1)
    (hy : y ≠ 0) (hh : ‖h₀‖ ≤ r) :
    |capped α R e (y-h₀)-capped α R e y| ≤ factor α * cushion α r y := by
  have hα : 0 < α := by linarith
  have hm : ‖y-h₀-y‖ ≤ r := by simpa [sub_right_comm] using hh
  have hl : ‖y‖ ≤ ‖y-h₀‖+r := by
    simpa using (norm_add_le (y-h₀) h₀).trans (add_le_add le_rfl hh)
  have hf (a : ℝ) (h₁ : r ≤ a) (h₂ : ‖y‖ ≤ 2*a) (d : ℝ) (hd : d ≤ r) :
      (α+1)*a^(-α)*d ≤ factor α * cushion α r y := by
    have hp : 0 < a := hr.trans_le h₁
    rw [factor,mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hd (by positivity)).trans (cap_compare ha hy hr h₁ h₂))
      (by positivity)
  rcases le_total ‖y-h₀‖ ‖y‖ with h | h
  · apply (capped_step hα (hr.trans_le hr') he h).trans
    exact hf _ (hr'.trans (le_max_left ..))
      (by linarith [le_max_left R ‖y-h₀‖,le_max_right R ‖y-h₀‖]) _ hm
  · rw [abs_sub_comm]
    apply (capped_step hα (hr.trans_le hr') he h).trans
    exact hf _ (hr'.trans (le_max_left ..))
      (by linarith [le_max_right R ‖y‖,norm_nonneg y]) _ (by rwa [norm_sub_rev])

#print axioms factor_ge
#print axioms cap_compare
#print axioms capped_limit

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

variable {ρ₀ : E → ℝ} {ρseq Useq : ℕ → E → ℝ} {Zseq : ℕ → E → E}

variable {Wseq : ℕ → ℝ → E → ℝ} {Vseq : ℕ → ℝ → E → E}
    {radii : ℕ → ℝ} {I : Set ℝ}

variable {h₀ : E} {j m₀ : ℕ}

def lengthCost (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (α r : ℝ) := r^(-α) * r^2 * r^(finrank ℝ E)

def rent (α r : ℝ) (y : E) := radial α y * (min ‖y‖ r)^2

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem rent_change (hr : 0 < r) (α : ℝ) (y : E) :
    rent α r (r • y) = (r^(-α)*r^2) * gain 2 α y := by
  rw [rent,gain,radial,radial,norm_smul,Real.norm_of_nonneg hr.le,
    Real.mul_rpow hr.le (norm_nonneg _),Real.rpow_two]
  have h : min (r*‖y‖) r = r * min ‖y‖ 1 := by rw [mul_min_of_nonneg _ _ hr.le,mul_one]
  rw [h]
  ring

omit [Nontrivial E] in
theorem rent_scale (hr : 0 < r) (hi : Integrable (gain 2 α : E → ℝ)) :
    Integrable (rent α r : E → ℝ) ∧
    (∫ y : E, rent α r y) = lengthCost E α r * ∫ y : E, gain 2 α y := by
  have h (y : E) : rent α r y = (r^(-α)*r^2)*gain 2 α (r⁻¹ • y) := by
    simpa only [smul_inv_smul₀ hr.ne'] using rent_change hr α (r⁻¹ • y)
  rw [funext h]
  refine ⟨(hi.comp_smul (inv_ne_zero hr.ne')).const_mul _,?_⟩
  rw [integral_const_mul,Measure.integral_comp_smul,smul_eq_mul,inv_pow,inv_inv,
    abs_of_pos (by positivity),lengthCost]
  ring

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem lengthCost_pos (hr : 0 < r) (α : ℝ) : 0 < lengthCost E α r := by unfold lengthCost; positivity

#print axioms rent_change
#print axioms rent_scale
#print axioms lengthCost_pos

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

variable {ρ₀ : E → ℝ} {ρseq Useq : ℕ → E → ℝ} {Zseq : ℕ → E → E}

variable {Wseq : ℕ → ℝ → E → ℝ} {Vseq : ℕ → ℝ → E → E}
    {radii : ℕ → ℝ} {I : Set ℝ}

variable {h₀ : E} {j m₀ : ℕ}

omit [Nontrivial E] in
theorem two_roots (hf : Integrable f) (hp : Integrable p)
    (hn : ∀ y, 0 ≤ f y) (hq : ∀ y, 0 ≤ p y) :
    Integrable (fun y => √(f y)*√(p y)) ∧
    (∫ y, √(f y)*√(p y)) ≤ √(∫ y, f y)*√(∫ y, p y) := by
  have hl (g : E → ℝ) (hi : Integrable g) (hg : ∀ y, 0 ≤ g y) :
      MemLp (fun y => √(g y)) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hi.aemeasurable.sqrt.aestronglyMeasurable]
    simpa only [Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hg _)] using hi
  have h₁ := hl _ hf hn
  have h₂ := hl _ hp hq
  refine ⟨h₁.integrable_mul h₂,?_⟩
  have he := integral_mul_le_Lp_mul_Lq_of_nonneg
    (show Real.HolderConjugate 2 2 from by constructor <;> norm_num)
    (f:=fun y => √(f y)) (g:=fun y => √(p y))
    (Eventually.of_forall fun _ => sqrt_nonneg _) (Eventually.of_forall fun _ => sqrt_nonneg _)
    (μ:=volume) (by simpa using h₁) (by simpa using h₂)
  simpa only [Real.rpow_two,Real.sq_sqrt (hn _),Real.sq_sqrt (hq _),← Real.sqrt_eq_rpow] using he

omit [Nontrivial E] in
theorem integral_rail {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {v : E → Y}
    (hf : Integrable f) (hp : Integrable p)
    (hn : ∀ y, 0 ≤ f y) (hq : ∀ y, 0 ≤ p y) (hM : 0 ≤ M)
    (h : ∀ᵐ y ∂volume, ‖v y‖ ≤ M * (√(f y)*√(p y))) :
    ‖∫ y, v y‖ ≤ M*(√(∫ y, f y)*√(∫ y, p y)) := by
  obtain ⟨hi,hb⟩ := two_roots hf hp hn hq
  by_cases hv : Integrable v
  · apply (norm_integral_le_integral_norm _).trans
    apply (integral_mono_ae hv.norm (hi.const_mul M) h).trans
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb hM
  · rw [integral_undef hv,norm_zero]
    positivity

#print axioms two_roots
#print axioms integral_rail

end NonLocalLib.Application.E7Fifth.Viscous
