module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Finite extinction from a sublinear dissipation inequality

The power is applied to a nonnegative scalar energy. Differentiating that
power at zero is not justified. First prove positivity on the entire interval
under the contradictory assumption of a positive terminal value.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Extinction
open Real Set MeasureTheory

variable {J d : ℝ → ℝ} {T C q : ℝ}

/-- A nonnegative continuous quantity with derivative at most −C J^q
vanishes at any positive terminal time above the explicit threshold.
The derivative estimate is only needed on the open interval. -/
theorem terminal (hT : 0 < T) (hC : 0 < C) (hq : q < 1)
    (hc : ContinuousOn J (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ J t)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt J (d t) t)
    (diss : ∀ t ∈ Ioo 0 T, d t + C * J t ^ q ≤ 0)
    (late : J 0 ^ (1-q) ≤ (1-q) * C * T) : J T = 0 := by
  have hT0 := hn T (right_mem_Icc.mpr hT.le)
  by_contra ne
  have hlast : 0 < J T := lt_of_le_of_ne hT0 (Ne.symm ne)
  have pos : ∀ x ∈ Ioo 0 T, 0 < J x := by
    intro x hx
    have sub : Icc x T ⊆ Icc 0 T := Icc_subset_Icc hx.1.le le_rfl
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope J d hx.2 (hc.mono sub)
      (fun t ht => hd _ ⟨hx.1.trans ht.1,ht.2⟩)
    have hz' : z ∈ Ioo 0 T := ⟨hx.1.trans hz.1, hz.2⟩
    have hp := mul_nonneg hC.le (Real.rpow_nonneg (hn z (Ioo_subset_Icc_self hz')) q)
    have hdz : d z ≤ 0 := by linarith [diss z hz']
    rw [he, div_le_iff₀ (sub_pos.mpr hx.2)] at hdz
    linarith
  have hq' : 0 < 1 - q := sub_pos.mpr hq
  let v := fun t => J t ^ (1-q)
  let w := fun t => (1-q) * J t ^ ((1-q)-1) * d t
  have hv : ContinuousOn v (Icc 0 T) :=
    (Real.continuous_rpow_const hq'.le).comp_continuousOn hc
  have hw : ∀ t ∈ Ioo 0 T, HasDerivAt v (w t) t :=
    fun t ht => by
      dsimp only [v, w]
      rw [mul_comm _ (d t), ← mul_assoc]
      exact (hd t ht).rpow_const (p := 1 - q) (Or.inl (pos t ht).ne')
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope v w hT hv hw
  have hp := pos t ht
  have hpq : 0 < J t ^ q := Real.rpow_pos_of_pos hp _
  have hwle : w t ≤ -((1-q) * C) := by
    dsimp only [w]
    rw [show 1 - q - 1 = -q by ring, Real.rpow_neg hp.le]
    have k := mul_le_mul_of_nonneg_left (diss t ht)
      (show 0 ≤ (1-q) * (J t ^ q)⁻¹ from mul_nonneg hq'.le (inv_nonneg.mpr hpq.le))
    rw [mul_zero, mul_add] at k
    have e : (1-q) * (J t ^ q)⁻¹ * (C * J t ^ q) = (1-q)*C := by
      field_simp
    linarith
  rw [h, sub_zero, div_le_iff₀ hT] at hwle
  have htpos : 0 < J T ^ (1-q) := Real.rpow_pos_of_pos hlast _
  dsimp only [v] at hwle
  linarith

/-- Identify extinction from the integral of a power. Explicit integrability
prevents totalized integrals of nonintegrable functions from counting as zero. -/
theorem zero_of_moment {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} {p : ℝ}
    (hi : Integrable (fun x => |u x| ^ p) μ)
    (hz : (∫ x, |u x| ^ p ∂μ) = 0) : u =ᵐ[μ] 0 := by
  have h := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg (u x)) p) hi).mp hz
  filter_upwards [h] with x hx
  change |u x| ^ p = 0 at hx
  change u x = 0
  by_contra ne
  exact (Real.rpow_pos_of_pos (abs_pos.mpr ne) p).ne' hx

end NonLocalLib.Kernel.Extinction
