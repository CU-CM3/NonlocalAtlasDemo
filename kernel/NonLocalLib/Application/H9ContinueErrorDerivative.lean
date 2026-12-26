module

public import NonLocalLib.Application.H9ContinueErrorTail
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# H9 · Weighted integrability and Taylor's formula with no smoothness at the last derivative
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {A : E →L[ℂ] E} {a : ℝ}

open NonLocalLib.Application.H9Generating

variable {F G : ℂ → E} {u v : ℕ → E} {P : ℂ → E →L[ℂ] E}
  {B : ℕ → E →L[ℂ] E} {f : ℂ → ℂ} {w : ℕ → ℂ} {t : ℝ}

open MeasureTheory

variable {D : ℝ → E} {T ξ q : ℝ}

/-- Y₀ through Yₖ₋₁ are continuous to both endpoints. The last
derivative may be singular. Its norm is only required to be
integrable with the weight in the respective theorem. -/
structure TimeDerivatives (Y : ℕ → ℝ → E) (k : ℕ) (T : ℝ) : Prop where
  cont : ∀ j < k, ContinuousOn (Y j) (Icc 0 T)
  deriv : ∀ j < k, ∀ s ∈ Ioo 0 T, HasDerivAt (Y j) (Y (j+1) s) s

def divided (j : ℕ) (t : ℝ) := (t:ℂ)^j / (j.factorial:ℂ)

theorem divided_cont (j : ℕ) : Continuous (divided j) := by unfold divided; fun_prop

theorem divided_deriv (j : ℕ) (t s : ℝ) :
    HasDerivAt (fun r => divided (j+1) (t-r)) (-divided j (t-s)) s := by
  have hd := ((((hasDerivAt_id' s).const_sub t).ofReal_comp).pow (j+1)).div_const
    (((j+1).factorial:ℕ):ℂ)
  have h : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  convert hd using 1
  · rfl
  simp only [divided,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.add_sub_cancel,ofReal_neg,ofReal_one]
  field_simp

theorem taylor_integral (D : ℝ → E) (j : ℕ) (t : ℝ) :
    taylorTail D (j+1) t = ∫ s in Ioo 0 t, divided j (t-s) • D s := by
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  simp only [positivePower,ite_eq_left (sub_nonneg.mpr hs.2.le),Nat.add_sub_cancel,divided]

variable [CompleteSpace E] {Y : ℕ → ℝ → E}

theorem TimeDerivatives.last (h : TimeDerivatives Y k T) (hk : 1 ≤ k) (ht : 0 < T)
    (hq : q ≤ 0) (hw : IntegrableOn (weighted T q (Y k)) (Ioo 0 T)) :
    IntegrableOn (Y k) (Ioo 0 T) := by
  apply regular_weight ht hq _ hw
  apply (aestronglyMeasurable_deriv (Y (k-1)) _).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  simpa only [Nat.sub_add_cancel hk] using (h.deriv (k-1) (by omega) s hs).deriv

omit [CompleteSpace E] in
theorem TimeDerivatives.integrable (h : TimeDerivatives Y k T)
    (hD : IntegrableOn (Y k) (Ioo 0 T)) (ht : t ≤ T) (hj : j ≤ k) :
    IntegrableOn (Y j) (Ioo 0 t) := by
  apply IntegrableOn.mono_set _ (Ioo_subset_Ioo le_rfl ht)
  rcases hj.eq_or_lt with rfl|hj
  · exact hD
  · exact (h.cont _ hj).integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem derivative_integral {v : ℝ → E} (ht : 0 ≤ t) (hc : ContinuousOn v (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt v (D s) s) (hi : IntegrableOn D (Ioo 0 t)) :
    (∫ s in Ioo 0 t, D s) = v t-v 0 := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ht]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc hd
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht,integrableOn_Ioc_iff_integrableOn_Ioo]
  exact hi

theorem TimeDerivatives.parts (h : TimeDerivatives Y k T)
    (hD : IntegrableOn (Y k) (Ioo 0 T)) (ht : t ∈ Icc 0 T) (hj : j+1 < k) :
    taylorTail (Y (j+1)) (j+1) t =
      divided (j+1) t • Y (j+1) 0 + taylorTail (Y (j+2)) (j+2) t := by
  have hc : ContinuousOn (Y (j+1)) (Icc 0 t) :=
    (h.cont _ hj).mono (Icc_subset_Icc le_rfl ht.2)
  let p := fun l s => divided l (t-s) • Y (l+1) s
  have hp (l : ℕ) (hl : l < k) : IntegrableOn (p l) (Ioo 0 t) :=
    weight_prod ((divided_cont l).comp (continuous_const.sub continuous_id))
      (h.integrable hD ht.2 hl)
  let f := fun s => divided (j+1) (t-s) • Y (j+1) s
  have hf : ContinuousOn f (Icc 0 t) :=
    ((divided_cont _).comp (continuous_const.sub continuous_id)).continuousOn.smul hc
  have he : ∀ s ∈ Ioo 0 t, HasDerivAt f (p (j+1) s - p j s) s := by
    intro s hs
    have hh := (divided_deriv j t s).smul
      (h.deriv _ hj _ (Ioo_subset_Ioo le_rfl ht.2 hs))
    rw [neg_smul,← sub_eq_add_neg] at hh
    exact hh
  have hi := hp j (by omega)
  have hi' := hp (j+1) hj
  have hh := derivative_integral ht.1 hf he (Integrable.sub hi' hi)
  rw [integral_sub hi' hi,show f t = 0 by simp [f,divided],
    show f 0 = divided (j+1) t • Y (j+1) 0 by simp [f]] at hh
  rw [taylor_integral,taylor_integral]
  change (∫ s in Ioo 0 t, p j s) = _ + ∫ s in Ioo 0 t, p (j+1) s
  rw [sub_eq_iff_eq_add'.mp hh]
  abel

#print axioms TimeDerivatives.parts

end NonLocalLib.Application.H9Continue
