module

public import NonLocalLib.Application.E7GateTime
public import NonLocalLib.Application.E7TailEstimate
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Removing smoothing and the positive margin
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {W H : ℝ → E → ℝ} {Gw Zw Jw : ℝ → E → E} {S : Set E}
def offsetAt (A ρ : ℝ) (n : ℕ) := A + ρ*scale n

theorem offset_limit (A ρ : ℝ) : Tendsto (offsetAt A ρ) atTop (𝓝 A) := by
  unfold offsetAt
  simpa using (scale_zero.const_mul ρ).const_add A

theorem quad_mono (hL : 0 ≤ L) (ht : t ≤ s) : quad L t ≤ quad L s := by
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (ramp_nonneg _) (max_le_max ht le_rfl) _) hL

omit [Nontrivial E] in
theorem front_initial (h : Raw L M u) (hL : 0 < L) (he : ‖e‖ ≤ ρ)
    (h₀ : ∀ᵐ z ∂volume, u z ≤ wall L A e z) (n : ℕ) (x : E) :
    wash n u x ≤ wall L (offsetAt A ρ n) e x := by
  apply wash_le h.int
  filter_upwards [h₀] with z hz hd
  apply hz.trans
  apply quad_mono hL.le
  have hr := mul_le_mul_of_nonneg_left hd.le ((norm_nonneg _).trans he)
  have hh := (neg_le_abs _).trans (plane_dir he (x-z))
  rw [inner_sub_right] at hh
  unfold level offsetAt
  linarith only [hh,hr]

omit [Nontrivial E] in
theorem surplus_initial (h : Raw L M (U 0)) (hL : 0 < L) (he : ‖e‖ ≤ ρ)
    (h₀ : ∀ᵐ z ∂volume, U 0 z ≤ wall L A e z) (hη : 0 < η) (C : ℝ) (n : ℕ) :
    (∫ x, surplus L (offsetAt A ρ n) η C e (blend n U) 0 x) = 0 := by
  have hzero (x : E) : surplus L (offsetAt A ρ n) η C e (blend n U) 0 x = 0 := by
    have hh := front_initial h hL he h₀ n x
    have hb := le_add_of_le_of_nonneg hh hη.le
    simp only [surplus,blend,surface,growing,mul_zero,add_zero,exp_zero,one_mul,
      max_eq_right (sub_nonpos.mpr hb),zero_pow (by decide : 3 ≠ (0:ℕ))]
  simp_rw [hzero]
  exact integral_zero _ _

omit [Nontrivial E] in
theorem gauge_zero (hs : 0 < s) (T : ℝ) (U : ℝ → E → ℝ) :
    Tendsto (gauge s T U) atTop (𝓝 0) := by
  have hl : Tendsto (fun n => lengthCost E (order E s) (scale n)) atTop (𝓝 0) := by
    simp_rw [fun n => length_eq (E:=E) (scale_pos n) s]
    have hp : 0 < 2*s := by positivity
    simpa [Real.zero_rpow hp.ne'] using scale_zero.rpow_const (p:=2*s) (Or.inr hp.le)
  have hu := hl.sqrt
  rw [Real.sqrt_zero] at hu
  apply squeeze_zero (fun n => (gauge_range hs T U n).1.le) _ hu
  intro n
  have h₁ := lengthCost_pos (E:=E) (scale_pos n) (order E s)
  have h₂ : 0 ≤ shrinking s T U n := integral_nonneg fun _ => shortTotal_nn ..
  rw [gauge,balanceWeight, div_le_iff₀ (by positivity)]
  exact (Real.mul_self_sqrt h₁.le).symm.le.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right h₂)) (by positivity))

#print axioms offset_limit
#print axioms quad_mono
#print axioms front_initial
#print axioms surplus_initial
#print axioms gauge_zero

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {W H : ℝ → E → ℝ} {Gw Zw Jw : ℝ → E → E} {S : Set E}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem surplus_limit {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 w))
    (L A ρ η C t : ℝ) (e x : E) :
    Tendsto (fun n => exp (-3*C*t) * max (z n - surface L (offsetAt A ρ n) η C e t x) 0 ^ 3)
      atTop (𝓝 (exp (-3*C*t) * max (w - surface L A η C e t x) 0 ^ 3)) := by
  have hh : Continuous (fun b => surface L b η C e t x) := by
    unfold surface wall quad ramp level
    fun_prop
  have hv := (hh.tendsto A).comp (offset_limit A ρ)
  exact tendsto_const_nhds.mul (((hz.sub hv).max tendsto_const_nhds).pow 3)

theorem front_limit (h : Motion s D L M T U Zw) (ht : 0 ≤ T)
    (hL : 0 < L) (hη : 0 < η) (hs : subcritical E s) (hD : 0 < D)
    (he : ‖e‖ ≤ ρ)
    (hC : Budget E s (transportFactor E s D) (divergenceFactor E s D) L M ρ C)
    (h₀ : ∀ᵐ z ∂volume, U 0 z ≤ wall L A e z) :
    ∀ᵐ t ∂during T, ∀ᵐ x ∂volume, U t x ≤ surface L A η C e t x := by
  obtain ⟨B,hB⟩ := (tip_probe (E:=E) 0).localG.exists_bound_of_continuous
    (tip_probe 0).grad
  have htrace := ae_all_iff.mpr fun n => (h.path n).by_time ht
  filter_upwards [htrace,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t heq htime
  have ht' := Ioc_subset_Icc_self htime
  have htU := h.data.raw t ht'
  let w := fun n => surplus L (offsetAt A ρ n) η C e (blend n U) t
  have hi (n : ℕ) : Integrable (w n) :=
    front_stock_int (h.path n) ht' hL _ hη C e
  have hf : Measurable (surplus L A η C e U t) := by
    have := htU.meas
    unfold surplus surface wall quad ramp level; fun_prop
  have hw : ∀ᵐ x ∂volume, Tendsto (fun n => w n x) atTop
      (𝓝 (surplus L A η C e U t x)) := by
    filter_upwards [wash_ae htU.int.locallyIntegrable] with x hx
    exact surplus_limit hx L A ρ η C t e x
  let budget := fun n => 2*residual s D L T B U n + gauge s T U n*(24*L^2*ρ^2*M*t)
  have hb (n : ℕ) : (∫ x, w n x) ≤ budget n := by
    have h₁ := front_control (h.average hs n (gauge s T U n)) ht'
      (gauge_range hs.1.1 T U n).1 hL (offsetAt A ρ n) hη he hC (heq n)
    have h₂ := surplus_initial (h.data.raw 0 ⟨le_rfl,ht⟩) hL he h₀ hη C n
    rw [h₂,sub_zero] at h₁
    exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left
      (h.paid hs hD hB ht' n) (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  have hzero : Tendsto budget atTop (𝓝 0) := by
    unfold budget
    simpa using ((h.residual_zero hs B).const_mul 2).add
      ((gauge_zero hs.1.1 T U).mul_const (24*L^2*ρ^2*M*t))
  have hn := surplus_nn L A η C e U t
  obtain ⟨h₁,h₂⟩ := Entropy.pass_budget hi (fun _ => surplus_nn _ _ _ _ _ _ _) hf hn hw hb hzero
  have hz := (integral_eq_zero_iff_of_nonneg hn h₁).mp
    (le_antisymm h₂ (integral_nonneg hn))
  filter_upwards [hz] with x hx
  by_contra! hh
  have hpos : 0 < surplus L A η C e U t x :=
    mul_pos (exp_pos _) (pow_pos ((sub_pos.mpr hh).trans_le (le_max_left _ _)) _)
  exact hpos.ne' hx

#print axioms surplus_limit
#print axioms front_limit

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {Zw : ℝ → E → E} {S : Set E}

theorem limit_on_strip (h : Motion s D L M T U Zw) (ht : 0 ≤ T)
    (hL : 0 < L) (hs : subcritical E s) (hD : 0 < D)
    (he : ‖e‖ ≤ ρ)
    (hC : Budget E s (transportFactor E s D) (divergenceFactor E s D) L M ρ C)
    (h₀ : ∀ᵐ z ∂volume, U 0 z ≤ wall L A e z) :
    ∀ᵐ t ∂during T, ∀ᵐ x ∂volume, U t x ≤ wall L (A+C*t) e x := by
  have hh := ae_all_iff.mpr fun n => front_limit h ht hL (scale_pos n) hs hD he hC h₀
  filter_upwards [hh] with t ht'
  filter_upwards [ae_all_iff.mpr ht'] with x hx
  have ht₀ : Tendsto (fun n => surface L A (scale n) C e t x)
      atTop (𝓝 (wall L (A+C*t) e x)) := by
    unfold surface growing
    simpa using (scale_zero.const_mul (exp (C*t))).const_add (wall L (A+C*t) e x)
  exact ge_of_tendsto' ht₀ hx

omit [Nontrivial E] in
theorem wall_window (hS : S ⊆ closedBall (0:E) R) (L A : ℝ) (e : E) :
    IntegrableOn (wall L A e) S := by
  have hc : Continuous (wall L A e) := by unfold wall quad ramp level; fun_prop
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hS

theorem front_window (h : Motion s D L M T U Zw) (hl : 0 < l) (ht : l < T)
    (hL : 0 < L) (hs : subcritical E s) (hD : 0 < D) (he : ‖e‖ ≤ ρ)
    (hC : Budget E s (transportFactor E s D) (divergenceFactor E s D) L M ρ C)
    (h₀ : ∀ᵐ z ∂volume, U 0 z ≤ wall L A e z) (hS : S ⊆ closedBall (0:E) R) :
    box U l T S ≤ (T-l)*(∫ x in S, wall L (A+C*T) e x) := by
  have hi := box_finite h.data.meas h.data.raw hl S
  have hh := limit_on_strip h (hl.trans ht).le hL hs hD he hC h₀
  have hv : volume.restrict (Icc l T) ≤ during T :=
    Measure.restrict_mono_set _ (fun _ hx => ⟨hl.trans_le hx.1,hx.2⟩)
  have hw : ∀ᵐ t ∂volume.restrict (Icc l T),
      (∫ x in S, U t x) ≤ ∫ x in S, wall L (A+C*T) e x := by
    filter_upwards [ae_mono hv hh,ae_restrict_mem (μ:=volume) measurableSet_Icc] with t hx ht'
    apply integral_mono_ae (h.data.raw _ ⟨hl.le.trans ht'.1,ht'.2⟩).int.integrableOn
      (wall_window hS _ _ _)
    filter_upwards [ae_restrict_of_ae hx] with x hz
    refine hz.trans (quad_mono hL.le ?_)
    unfold level
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht'.2 hC.pos.le)) le_rfl
  apply (integral_mono_ae hi (integrableOn_const (measure_Icc_lt_top (μ:=volume)).ne) hw).trans_eq
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr ht.le),smul_eq_mul]

#print axioms limit_on_strip
#print axioms wall_window
#print axioms front_window

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
