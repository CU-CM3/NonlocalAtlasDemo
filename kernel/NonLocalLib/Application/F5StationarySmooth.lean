module

public import NonLocalLib.Application.F5StationaryAverage
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, a local perimeter lower bound by translation
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

variable {K G : Set (Space n)}

theorem smooth_cover (hk : IsCompact K) (hn : K.Nonempty) (hG : IsOpen G)
    (hsub : K ⊆ G) :
    ∃ f : X → ℝ, WeightFn f ∧ (∀ z, f z ∈ Icc (0:ℝ) 1) ∧
      (∀ z ∈ K, f z = 1) ∧ Function.support f ⊆ G := by
  obtain ⟨q,hq,hd,hr⟩ := hG.exists_contDiff_support_eq (n := 1)
  have hd' : ContDiff ℝ 1 q := hd
  obtain ⟨y,hy,hmin⟩ := hk.exists_isMinOn hn hd'.continuous.continuousOn
  have hy' : y ∈ Function.support q := hq.symm ▸ hsub hy
  have hp := lt_of_le_of_ne (hr (mem_range_self y)).1 (Ne.symm hy')
  let f := Real.smoothTransition ∘ (fun z => q z / q y)
  have hf (z : X) : f z ∈ Icc (0:ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have hs : ContDiff ℝ 1 f :=
    Real.smoothTransition.contDiff.comp (hd'.div_const _)
  refine ⟨f,⟨hs,1,zero_lt_one,fun z => by
    rw [abs_of_nonneg (hf z).1]; exact (hf z).2⟩,hf,?_,?_⟩
  · intro z hz
    exact Real.smoothTransition.one_of_one_le ((one_le_div hp).mpr (hmin hz))
  intro z hz
  rw [← hq]
  intro he
  apply hz
  change q z = 0 at he
  simp [f,he]

theorem overlap_estimate (he : MeasurableSet E) (hd : 0 < δ)
    (hk : IsCompact K) (hG : MeasurableSet G) (hG' : vol G ≠ ⊤)
    (hf : ∀ z, f z ∈ Icc (0:ℝ) 1) (hone : ∀ z ∈ K, f z = 1)
    (hsub : Function.support f ⊆ G) (hi : Integrable (fun z => diskMass E z δ * f z))
    (hvol : ∀ z ∈ K, c * (δ^n*unitVolume n) ≤ diskMass Eᶜ z δ) :
    (∫ z, diskMass E z δ * f z) ≤
      δ^n*unitVolume n * (volume.real G - c * volume.real K) := by
  let D := δ^n*unitVolume n
  have hI := (integrableOn_const (C := D) hG').integrable_indicator hG
  have hJ := (integrableOn_const (μ := vol) (C := c*D) hk.measure_lt_top.ne).integrable_indicator hk.measurableSet
  have hpoint (z : X) : diskMass E z δ * f z ≤
      G.indicator (fun _ => D) z - K.indicator (fun _ => c*D) z := by
    by_cases hz : z ∈ K
    · have hg : z ∈ G := hsub (show z ∈ Function.support f from
        (hone _ hz).trans_ne one_ne_zero)
      rw [indicator_of_mem hz,indicator_of_mem hg,hone z hz,mul_one]
      have hadd : diskMass Eᶜ z δ = D - diskMass E z δ := by
        rw [diskMass,show Eᶜ ∩ closedBall z δ = closedBall z δ \ (E ∩ closedBall z δ) by
          ext; simp; tauto,measureReal_sdiff inter_subset_right
          (he.inter measurableSet_closedBall) (isCompact_closedBall _ _).measure_lt_top.ne,
          disk_volume z hd.le]
        rfl
      exact le_sub_comm.mp ((hvol _ hz).trans_eq hadd)
    rw [indicator_of_notMem hz,sub_zero]
    by_cases hg : z ∈ G
    · rw [indicator_of_mem hg]
      refine (mul_le_of_le_one_right (disk_nonneg _ _ _) (hf _).2).trans ?_
      exact (measureReal_mono inter_subset_right (isCompact_closedBall _ _).measure_lt_top.ne).trans_eq
        (disk_volume z hd.le)
    have hh : f z = 0 := not_ne_iff.mp (fun h => hg (hsub h))
    rw [indicator_of_notMem hg,hh,mul_zero]
  have hh := integral_mono hi (hI.sub hJ) hpoint
  simp only [Pi.sub_apply] at hh
  rw [integral_sub hI hJ,integral_indicator hG,integral_indicator hk.measurableSet,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at hh
  unfold D at hh
  linarith

theorem Approx.local_lower (m : Approx b Ω E) (he : MeasurableSet E) (hc : 0 < c)
    (hd : 0 < δ) (hg : WeightFn g) (hg' : ∀ z, 0 ≤ g z)
    (h1 : ∀ z ∈ closedBall x (r+δ), 1 ≤ g z) (ho : closedBall x (r+δ) ⊆ Ω)
    (hvol : ∀ z ∈ E ∩ ball x r, c * (δ^n*unitVolume n) ≤ diskMass Eᶜ z δ) :
    c * volume.real (E ∩ ball x r) ≤ δ*m.area g := by
  by_contra! hs
  have hp := m.area_pos hg hg'
  have h₀ : 0 ≤ δ*m.area g / c := by positivity
  have hlt := ((ENNReal.ofReal_lt_ofReal_iff (h₀.trans_lt
    ((div_lt_iff₀' hc).mpr hs))).mpr ((div_lt_iff₀' hc).mpr hs)).trans_le
    (ENNReal.ofReal_toReal_le (a := vol (E ∩ ball x r)))
  obtain ⟨K,hK,hk,hkv⟩ := (he.inter measurableSet_ball).exists_lt_isCompact hlt
  have hkv' := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hk.measure_lt_top.ne).mpr hkv
  rw [ENNReal.toReal_ofReal h₀,← measureReal_def,div_lt_iff₀' hc] at hkv'
  have hn := nonempty_of_measure_ne_zero (μ := vol) (s := K) (by
    intro h
    rw [measureReal_def,h,ENNReal.toReal_zero,mul_zero] at hkv'
    exact (not_lt.mpr (mul_nonneg hd.le hp)) hkv')
  let D := volume.real K + (c*volume.real K - δ*m.area g)
  have hD : volume.real K < D := lt_add_of_pos_right _ (sub_pos.mpr hkv')
  have hD' : 0 < D := measureReal_nonneg.trans_lt hD
  have hh : vol K < ENNReal.ofReal D := by
    rw [← ENNReal.ofReal_toReal hk.measure_lt_top.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hD').mpr hD
  obtain ⟨U,hU,hU',hu⟩ := K.exists_isOpen_lt_of_lt _ hh
  let G := U ∩ ball x r
  have hG : IsOpen G := hU'.inter isOpen_ball
  have hsub : K ⊆ G := fun z hz => ⟨hU hz,(hK hz).2⟩
  have hv := (measure_mono (show G ⊆ U from inter_subset_left)).trans_lt hu
  have hG' := (ENNReal.toReal_lt_toReal (hv.trans_le le_top).ne ENNReal.ofReal_ne_top).mpr hv
  rw [ENNReal.toReal_ofReal hD'.le,← measureReal_def] at hG'
  obtain ⟨f,hf,hr,hf₁,hf₂⟩ := smooth_cover hk hn hG hsub
  have hf' : tsupport f ⊆ closedBall x r := closure_minimal
    ((hf₂.trans inter_subset_right).trans ball_subset_closedBall) isClosed_closedBall
  obtain ⟨hi,hav⟩ := m.averaged he hf' hf
    (fun z => by rw [abs_of_nonneg (hr z).1]; exact (hr z).2) hg hg' h1 ho
  rw [disk_volume _ hd.le] at hav
  have hm := overlap_estimate he hd hk hG.measurableSet (hv.trans_le le_top).ne hr hf₁ hf₂ hi
    (fun z hz => hvol z (hK hz))
  have hcmp : HasCompactSupport f :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hf'
  have hlow : volume.real K ≤ ∫ y in E, f y := by
    have hi := hf.smooth.continuous.integrable_of_hasCompactSupport (μ := vol) hcmp
    have hv' := setIntegral_mono_set hi.integrableOn (ae_of_all _ (fun z => (hr z).1))
      (show K ≤ᵐ[vol] E from Eventually.of_forall (fun z hz => (hK hz).1))
    rw [setIntegral_congr_fun hk.measurableSet (show EqOn f (fun _ => 1) K from hf₁),
      setIntegral_const,smul_eq_mul,mul_one] at hv'
    exact hv'
  have hh' := (mul_le_mul_iff_right₀ (mul_pos (pow_pos hd n) (unitVolume_pos n))).mp (hav.trans hm)
  unfold D at hG'
  linarith

#print axioms Approx.local_lower

end NonLocalLib.Application.F5.ClassicalArea
