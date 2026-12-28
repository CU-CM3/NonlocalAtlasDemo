module

public import NonLocalLib.Application.H5PathJumpKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Conditioning at positive and zero age

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1709 and 1718–1719.
DOI 10.1214/13-AOP905.
The crossing identity keeps the tail mass in both compensator
integrals. Division therefore works even on a null tail.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {c t s r a v : ℝ} {x : X}
    {z : X × ℝ} {u w : ℝ≥0}

variable {P Q : Measure (Path X)} {A : Action (Phase X)} {L : Family X}
    {I : Finset ℝ≥0} {D : ℝ≥0 → Set (X × ℝ)}

variable {f : Payoff X} {C : ℝ}

variable {T : Path X → ℝ} {B : Set (Path X)}
    {p : Path X} {d : ℝ}

open Classical
variable {Z : Indicator X} {g : Probe X} {K : JumpLaw X} {du : Measure ℝ≥0}

def inferMark (K : JumpLaw X) (t : ℝ) (g : Probe X) (z : X × ℝ) :=
  if z.2 < t then mean K t g z else g (z,0)

omit [ProperSpace X] [BorelSpace X] in
theorem Marks.meas_infer (h : Marks K) (t : ℝ) (hg : Measurable g) :
    Measurable (inferMark K t g) :=
  Measurable.ite (measurableSet_lt measurable_snd measurable_const) (h.meas_mean _ hg)
    (hg.comp (measurable_id.prodMk measurable_const))

omit [ProperSpace X] [BorelSpace X] in
theorem Marks.restore (h : Marks K) (hz : z.2 < t) (g : Probe X) :
    sumAt K t (fun w => inferMark K t g w.1) z = sumAt K t g z := by
  unfold sumAt
  simp only [inferMark,ite_eq_left hz,setIntegral_const,smul_eq_mul]
  have hk := h.finite z (t-z.2) (sub_pos.mpr hz)
  by_cases he : (K z).real (tail (t-z.2)) = 0
  · rw [he,zero_mul,Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff hk).mp he),
      integral_zero_measure]
  exact mul_div_cancel₀ _ he

omit [ProperSpace X] [BorelSpace X] in
theorem Marks.infer_bound (h : Marks K) (hb : ∀ z, |g z| ≤ C) (t : ℝ) (z : X × ℝ) :
    |inferMark K t g z| ≤ C := by
  have hc := (abs_nonneg _).trans (hb (z,0))
  rw [inferMark]
  split
  · next hz =>
      let S := tail (t-z.2) (X:=X)
      have hk := h.finite z (t-z.2) (sub_pos.mpr hz)
      have : IsFiniteMeasure ((K z).restrict S) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hk⟩
      have he := norm_integral_le_of_norm_le_const
        (μ:=(K z).restrict S) (f:=fun q => g (z,q)) (C:=C)
        (Eventually.of_forall fun q => (Real.norm_eq_abs _).le.trans (hb _))
      have hd : |sumAt K t g z| ≤ C * weight K t z := by
        simpa only [Real.norm_eq_abs,measureReal_def,Measure.restrict_apply_univ,sumAt,weight,S] using he
      have hn : 0 ≤ weight K t z := measureReal_nonneg
      rw [mean,abs_div,abs_of_nonneg hn]
      rcases hn.eq_or_lt with h0|hp
      · rw [← h0,div_zero]
        exact hc
      exact (div_le_iff₀ hp).mpr hd
  exact hb _

#print axioms Marks.restore

end NonLocalLib.Application.H5Path
