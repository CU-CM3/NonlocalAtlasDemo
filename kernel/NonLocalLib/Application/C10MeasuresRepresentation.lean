module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10MeasuresSigned
public import NonLocalLib.Application.C10RoundTwoMeasures
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional
open scoped RealInnerProductSpace ContDiff NNReal CompactlySupported

noncomputable section

namespace NonLocalLib.Application.C10

namespace Derivative

variable {n : ℕ} {s : ℝ} {f : Space n → ℝ}
variable {φ ψ : Space n → Space n}

/-- Action of the proposed fractional derivative on a vector test. -/
def action (s : ℝ) (f : Space n → ℝ) (φ : Space n → Space n) :=
  -(∫ x, f x * div s φ x)

theorem traceControl [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hf : Integrable f) :
    (∀ x, Integrable (trace (kernel (normalization n s) s) φ x)) ∧
    Integrable (fun x => f x * div s φ x) := by
  obtain ⟨L,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd (by simp)
  obtain ⟨B,hB⟩ := ((hc.isCompact_range hd.continuous).image continuous_norm).bddAbove
  have hb : ∀ x, ‖φ x‖ ≤ B := fun x => hB ⟨φ x,⟨x,rfl⟩,rfl⟩
  let c := normalization n s
  have ha : 0 ≤ c := (normalization_pos n hs hs').le
  have hi : Integrable (fun z : Space n =>
      majorant (Module.finrank ℝ (Space n)) c s L B ‖z‖) :=
    majorant_integrable hs hs' _ _ _
  have hdom := majorizes ha hs hl hb
  have hm := hd.continuous.stronglyMeasurable
  have hk := measurable_kernel (E := Space n) c s
  refine ⟨trace_integrable hm hk hi hdom,?_⟩
  have ht := (test_integrable hf hm hk hi hdom).integral_prod_left
  simpa only [div, divergence, integral_const_mul,c] using ht

theorem actionAdd [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hd' : ContDiff ℝ ∞ ψ) (hc' : HasCompactSupport ψ) :
    action s f (φ + ψ) = action s f φ + action s f ψ := by
  obtain ⟨hφ,hφ'⟩ := traceControl hs hs' hd hc hf
  obtain ⟨hψ,hψ'⟩ := traceControl hs hs' hd' hc' hf
  have he (x) : div s (φ + ψ) x = div s φ x + div s ψ x := by
    unfold div divergence
    rw [← integral_add (hφ x) (hψ x)]
    apply integral_congr_ae
    filter_upwards with z
    simp only [trace, Pi.add_apply, add_sub_add_comm, inner_add_left]
  unfold action
  simp only [he,mul_add]
  rw [integral_add hφ' hψ']
  ring

theorem actionScale (c : ℝ) : action s f (c • φ) = c * action s f φ := by
  have he (x) : div s (c • φ) x = c * div s φ x := by
    unfold div divergence
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [trace,Pi.smul_apply,← smul_sub,real_inner_smul_left]
  unfold action
  simp only [he,mul_left_comm (f _) c,integral_const_mul]
  ring

theorem actionBound (hb : BddAbove (tests s f))
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {B : ℝ} (hp : 0 ≤ B)
    (hu : ∀ x, ‖φ x‖ ≤ B) : action s f φ ≤ sSup (tests s f) * B := by
  rcases hp.eq_or_lt with rfl|hp
  · have he : φ = 0 := funext fun x => norm_le_zero_iff.mp (hu x)
    rw [he,mul_zero]
    simp [action,div,divergence,trace]
  have ht : B⁻¹ * action s f φ ∈ tests s f := by
    refine ⟨(-B⁻¹) • φ,hd.const_smul (-B⁻¹),hc.smul_left (f:=fun _ => -B⁻¹),?_,?_⟩
    · intro x
      rw [Pi.smul_apply,norm_smul,norm_neg,Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hu x) (by positivity : 0 ≤ B⁻¹)).trans_eq
        (inv_mul_cancel₀ hp.ne')
    · have h := actionScale (s:=s) (f:=f) (φ:=φ) (-B⁻¹)
      rw [neg_mul] at h
      exact (neg_injective h).symm
  rw [mul_comm,← inv_mul_le_iff₀ hp]
  exact le_csSup hb ht

#print axioms actionBound

/-- Represent one directional component by two finite Borel measures. -/
theorem scalarMeasure [NeZero n] (hs : 0 < s) (hs' : s < 1) (hf : Integrable f)
    (hb : BddAbove (tests s f)) (e : Space n) (he : ‖e‖ = 1) :
    ∃ μ ν : Measure (Space n), IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      ∀ u : Space n → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
        action s f (fun x => u x • e) = (∫ x, u x ∂μ) - ∫ x, u x ∂ν := by
  let L := fun u : C_c(Space n,ℝ) => action s f (fun x => u x • e)
  have h0 : 0 ∈ tests s f := by
    refine ⟨0,contDiff_const,by simp [HasCompactSupport],fun x => by simp,?_⟩
    simp [div,divergence,trace]
  have ha (u v : C_c(Space n,ℝ)) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
      L (u+v) = L u + L v := by
    have hh := actionAdd hs hs' hf (hu.smul_const e)
      (u.hasCompactSupport.smul_right (f':=fun _ => e)) (hv.smul_const e)
      (v.hasCompactSupport.smul_right (f':=fun _ => e))
    unfold L
    rw [← hh]
    congr 1
    ext x
    simp [add_smul]
  have hscale (c : ℝ) (u : C_c(Space n,ℝ)) (_hu : ContDiff ℝ ∞ u) :
      L (c • u) = c * L u := by
    unfold L
    rw [← actionScale]
    congr 1
    ext x
    simp [smul_smul]
  have hbound (u : C_c(Space n,ℝ)) (B : ℝ) (hu : ContDiff ℝ ∞ u)
      (hp : 0 ≤ B) (hB : ∀ x, |u x| ≤ B) : L u ≤ sSup (tests s f) * B := by
    apply actionBound hb (hu.smul_const e) (u.hasCompactSupport.smul_right
      (f':=fun _ => e)) hp
    intro x
    simpa only [norm_smul,Real.norm_eq_abs,he,mul_one] using hB x
  obtain ⟨μ,ν,hμ,hν,h⟩ := SignedRiesz.signed L _ (le_csSup hb h0) ha hscale hbound
  exact ⟨μ,ν,hμ,hν,fun u hu hc => h ⟨⟨u,hu.continuous⟩,hc⟩ hu⟩

#print axioms scalarMeasure

theorem actionSum [NeZero n] (hs : 0 < s) (hs' : s < 1) (hf : Integrable f)
    (u : Fin n → Space n → Space n)
    (hd : ∀ i, ContDiff ℝ ∞ (u i)) (hc : ∀ i, HasCompactSupport (u i))
    (J : Finset (Fin n)) :
    ContDiff ℝ ∞ (∑ i ∈ J, u i) ∧ HasCompactSupport (∑ i ∈ J, u i) ∧
    action s f (∑ i ∈ J, u i) = ∑ i ∈ J, action s f (u i) := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨contDiff_const,by simp [HasCompactSupport],by simp [action,div,divergence,trace]⟩
  | @insert i J hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact ⟨(hd i).add ih.1,(hc i).add ih.2.1,
      (actionAdd hs hs' hf (hd i) (hc i) ih.1 ih.2.1).trans (congrArg _ ih.2.2)⟩

theorem differenceRN {μ ν ρ : Measure (Space n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure ρ] (hμ : μ ≪ ρ) (hν : ν ≪ ρ)
    {u : Space n → ℝ} (hu : Continuous u) (hc : HasCompactSupport u) :
    Integrable (fun x => ((μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal) * u x) ρ ∧
    (∫ x, ((μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal) * u x ∂ρ) =
      (∫ x, u x ∂μ) - ∫ x, u x ∂ν := by
  have hp := (integrable_toReal_rnDeriv_mul_iff hμ).mpr
    (hu.integrable_of_hasCompactSupport hc)
  have hn := (integrable_toReal_rnDeriv_mul_iff hν).mpr
    (hu.integrable_of_hasCompactSupport hc)
  simp only [sub_mul]
  exact ⟨hp.sub hn,by rw [integral_sub hp hn,integral_toReal_rnDeriv_mul hμ,
    integral_toReal_rnDeriv_mul hν]⟩

#print axioms differenceRN

/-- Existence in (3.1) directly from Definition 3.1. Extend each
coordinate functional by a signed Riesz measure. A single finite
dominating measure lets us assemble the scalar densities into a
vector density and test the result against arbitrary vector fields. -/
theorem representationOfBounds [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hb : BddAbove (tests s f)) :
    ∃ ρ : Measure (Space n), IsFiniteMeasure ρ ∧ ∃ v, represents s f ρ v := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  choose μ ν hm hn ha using fun i => scalarMeasure hs hs' hf hb (b i)
    (b.orthonormal.1 i)
  let ρ := Measure.sum fun i => μ i + ν i
  have hρ : IsFiniteMeasure ρ := by unfold ρ; infer_instance
  have hμ (i) : μ i ≪ ρ :=
    Measure.absolutelyContinuous_sum_right i
      (Measure.absolutelyContinuous_of_le (le_add_of_nonneg_right bot_le))
  have hν (i) : ν i ≪ ρ :=
    Measure.absolutelyContinuous_sum_right i
      (Measure.absolutelyContinuous_of_le (le_add_of_nonneg_left bot_le))
  let w := fun i x => ((μ i).rnDeriv ρ x).toReal - ((ν i).rnDeriv ρ x).toReal
  let v := fun x => ∑ i, w i x • b i
  have hw (i) : Integrable (w i) ρ :=
    Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv
  refine ⟨ρ,hρ,v,integrable_finsetSum _ (fun i _ => (hw i).smul_const (b i)),?_⟩
  intro φ hd hc
  let p := fun i x => ⟪φ x,b i⟫
  have hd' (i) : ContDiff ℝ ∞ (p i) := hd.inner ℝ contDiff_const
  have hc' (i) : HasCompactSupport (p i) :=
    hc.comp_left (g:=fun v => ⟪v,b i⟫) (by simp)
  let u := fun i x => p i x • b i
  have he : ∑ i, u i = φ := by
    funext x
    rw [Finset.sum_apply]
    simpa only [u,p,real_inner_comm (φ x)] using b.sum_repr' (φ x)
  have hsum := (actionSum hs hs' hf u (fun i => (hd' i).smul_const (b i))
    (fun i => (hc' i).smul_right (f':=fun _ => b i)) Finset.univ).2.2
  rw [he] at hsum
  have hRN (i) := differenceRN (hμ i) (hν i) (hd' i).continuous (hc' i)
  have hid : action s f φ = ∫ x, ⟪φ x,v x⟫ ∂ρ := by
    rw [hsum]
    simp only [v,inner_sum,real_inner_smul_right]
    rw [integral_finsetSum _ (fun i _ => (hRN i).1)]
    apply Finset.sum_congr rfl
    intro i _
    exact (ha i (p i) (hd' i) (hc' i)).trans (hRN i).2.symm
  exact (neg_eq_iff_eq_neg.mp hid)

#print axioms representationOfBounds

end Derivative

end NonLocalLib.Application.C10
