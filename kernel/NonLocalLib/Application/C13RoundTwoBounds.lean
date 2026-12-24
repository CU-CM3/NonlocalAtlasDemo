module

public import NonLocalLib.Application.C13
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.C13

variable {n : ℕ}

-- claim: C13-t2-2@2
/-- Theorem 2.2, critical case. From an exponential integral estimate on
the normalized field u/M, deduce a quantitative moment bound of every
finite positive order q. The Trudinger input, M proportional to the
gradient norm, and the zero-gradient case are outside this implication. -/
theorem criticalMoments {Ω : Set (Space n)} {u : Space n → ℝ}
    (hm : Measurable u) {M A q r : ℝ} (hM : 0 < M) (hq : 0 < q) (hr : 0 < r)
    (hi : IntegrableOn (fun x => Real.exp ((|u x| / M) ^ r)) Ω)
    (hA : (∫ x in Ω, Real.exp ((|u x| / M) ^ r)) ≤ A) :
    IntegrableOn (fun x => |u x| ^ q) Ω ∧
      (∫ x in Ω, |u x| ^ q) ≤ (M ^ q * (q/r) ^ (q/r)) * A := by
  let b := q/r
  have hb : 0 < b := div_pos hq hr
  let C := M^q * b^b
  have hc : 0 ≤ C := by unfold C; positivity
  have bound (x : Space n) :
      |u x| ^ q ≤ C * Real.exp ((|u x| / M) ^ r) := by
    let a := (|u x| / M) ^ r
    have ha : 0 ≤ a := by unfold a; positivity
    have hs : a ≤ b * Real.exp (a/b) := by
      rw [mul_comm, ← div_le_iff₀ hb]
      linarith [Real.add_one_le_exp (a/b)]
    have hpow := Real.rpow_le_rpow ha hs hb.le
    rw [Real.mul_rpow hb.le (Real.exp_pos _).le, ← Real.exp_mul, div_mul_cancel₀ a hb.ne'] at hpow
    have hleft : M^q * a^b = |u x| ^ q := by
      rw [show a = (|u x|/M)^r from rfl, ← Real.rpow_mul (by positivity),
        show r*b = q by unfold b; field_simp, Real.div_rpow (abs_nonneg _) hM.le,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hM q).ne']
    rw [← hleft,show C = M^q*b^b from rfl, mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hm' : Measurable (fun x => |u x| ^ q) := by fun_prop
  have hu : Integrable (fun x => |u x| ^ q) (volume.restrict Ω) := by
    apply (Integrable.const_mul hi C).mono' hm'.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ |u x| ^ q)]
    exact bound x
  refine ⟨hu,(integral_mono hu (Integrable.const_mul hi C) bound).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hA hc

#print axioms criticalMoments

-- claim: C13-t2-3@1
/-- Theorem 2.3, preservation of exterior values and globalization of
strong convergence. Use weak testing on all exterior sets of finite
measure and norm convergence on Ω. The compact embedding that gives this
interior convergence in the permitted range of q remains an input. -/
theorem exteriorLimit {Ω : Set (Space n)} (hΩ : MeasurableSet Ω)
    {u : ℕ → Space n → ℝ} {g v : Space n → ℝ}
    (hg : ∀ S, MeasurableSet S → volume.restrict Ωᶜ S < ⊤ →
      IntegrableOn g S (volume.restrict Ωᶜ))
    (hv : ∀ S, MeasurableSet S → volume.restrict Ωᶜ S < ⊤ →
      IntegrableOn v S (volume.restrict Ωᶜ))
    (fixed : ∀ k, u k =ᵐ[volume.restrict Ωᶜ] g)
    (weak : ∀ S, MeasurableSet S → volume.restrict Ωᶜ S < ⊤ →
      Tendsto (fun k => ∫ x in S, u k x ∂volume.restrict Ωᶜ) atTop
        (𝓝 (∫ x in S, v x ∂volume.restrict Ωᶜ)))
    {q : ℝ≥0∞}
    (inside : Tendsto (fun k => eLpNorm (u k - v) q (volume.restrict Ω)) atTop (𝓝 0)) :
    v =ᵐ[volume.restrict Ωᶜ] g ∧ Tendsto (fun k => eLpNorm (u k - v) q) atTop (𝓝 0) := by
  have limit : v =ᵐ[volume.restrict Ωᶜ] g := by
    apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite hv hg
    intro S hs hf
    apply tendsto_nhds_unique (weak S hs hf)
    exact tendsto_const_nhds.congr' (.of_forall fun k => integral_congr_ae
      (ae_restrict_of_ae (fixed k).symm))
  refine ⟨limit,inside.congr' (.of_forall fun k => ?_)⟩
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet]
  apply eLpNorm_congr_ae
  filter_upwards [(ae_restrict_iff' hΩ.compl).mp ((fixed k).trans limit.symm)] with x hx
  by_cases h : x ∈ Ω
  · exact indicator_of_mem h _
  · simp [h,hx h]

#print axioms exteriorLimit

-- claim: C13-t6-1@1
/-- Theorem 6.1, direct minimization on finite-energy deformations.
From pointwise growth derive the gradient bound on the initial sublevel,
select an infimizing sequence there and extract a minimizer. K denotes
finite-energy competitors only. The polyconvex compactness and lower
semicontinuity conclusions for gradient-bounded sequences are inputs. -/
theorem directMethod {Z M : Type*} [NormedAddCommGroup M]
    (V : Z → Space n → Space n) (D : Z → Space n → M)
    (W : Space n → Space n → M → ℝ)
    (K : Set Z) (hne : K.Nonempty) {p c : ℝ} (hc : 0 < c)
    (a : Space n → ℝ) (ha : Integrable a)
    (hi : ∀ z ∈ K, Integrable (fun x => W x (V z x) (D z x)))
    (hd : ∀ z ∈ K, Integrable (fun x => ‖D z x‖ ^ p))
    (hg : ∀ᵐ x ∂volume, ∀ v A, a x + c * ‖A‖ ^ p ≤ W x v A)
    (compact : ∀ z : ℕ → Z, (∀ k, z k ∈ K) →
       (∃ R : ℝ, ∀ k, (∫ x, ‖D (z k) x‖ ^ p) ≤ R) →
       ∃ y ∈ K, ∃ σ : ℕ → ℕ, StrictMono σ ∧
         (∫ x, W x (V y x) (D y x)) ≤ liminf
           (fun k => ∫ x, W x (V (z (σ k)) x) (D (z (σ k)) x)) atTop) :
    ∃ y ∈ K, IsMinOn (fun z => ∫ x, W x (V z x) (D z x)) K y := by
  let J := fun z => ∫ x, W x (V z x) (D z x)
  have lower (z : Z) (hz : z ∈ K) :
      (∫ x, a x) + c * (∫ x, ‖D z x‖ ^ p) ≤ J z := by
    rw [← integral_const_mul, ← integral_add ha ((hd z hz).const_mul c)]
    exact integral_mono_ae (ha.add ((hd z hz).const_mul c)) (hi z hz)
      (hg.mono fun x hx => hx _ _)
  have hb : BddBelow (J '' K) := by
    refine ⟨∫ x, a x, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (le_add_of_nonneg_right (mul_nonneg hc.le
      (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _))).trans (lower z hz)
  obtain ⟨u,hu,ht,hs⟩ := exists_seq_tendsto_sInf (hne.image J) hb
  choose z hz heq using hs
  have bd (i : ℕ) : (∫ x, ‖D (z i) x‖ ^ p) ≤ (u 0 - ∫ x, a x) / c := by
    rw [le_div_iff₀ hc]
    have h := lower (z i) (hz i)
    rw [heq] at h
    linarith [hu (Nat.zero_le i)]
  obtain ⟨y,hy,σ,hσ,hl⟩ := compact z hz ⟨_,bd⟩
  have hseq : Tendsto (fun i => J (z (σ i))) atTop (𝓝 (sInf (J '' K))) := by
    simpa only [Function.comp_def, heq] using ht.comp hσ.tendsto_atTop
  change J y ≤ liminf (fun i => J (z (σ i))) atTop at hl
  rw [hseq.liminf_eq] at hl
  exact ⟨y,hy,fun v hv => hl.trans (csInf_le hb ⟨v,hv,rfl⟩)⟩

#print axioms directMethod

end NonLocalLib.Application.C13
