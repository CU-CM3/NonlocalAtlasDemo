module

public import NonLocalLib.Application.E6FifthOscillationBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Strict positivity of nonzero nonnegative states

A local test captures positive mass near any prescribed time with a
nonzero state. The discrete lower comparison then gives strict pointwise
positivity at the specified point, without assuming conservation.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Fifth
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open NonLocalLib.Kernel ImplicitFlow
open E6EulerSpatial E6EulerWeakStep
open E6Continue.Linear E6StepMoment
open E5Parabolic (PowerPair gauge gauge_pos field pressure_cont lower gap Side Realized pair)
open E6MildTests E6Conservation E12Energy E5Tests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x y z : E}
    {a b e j s t h k d c p m w l A B C D L M K H α β δ κ θ ε q r R : ℝ}
    {u v f g φ ψ : E → ℝ}
variable [FractionalOrder E]
local notation "sF" => orderAt E
local notation "dim" => finrank ℝ E
local notation "α₁" => exponent E (orderAt E)
local notation "bond" => jumps μ (orderAt E) c
variable {G P T : Energy (jumps μ (orderAt E) c)} {D₁ W₀ W₁ : E → ℝ}

variable {U V : ℕ → E → ℝ} {n i l₀ : ℕ} {τ : ℝ}

variable {b' t₀ t₁ α₀ ξ : ℝ}

open E6Mild E6EulerGrid E6EulerConvergence E6EulerContinuity ContractiveExtension
variable {J : Resolver μ} {F : ℝ≥0 → bounded μ → bounded μ} {w₀ : bounded μ}
    {x₀ y₀ : Lp ℝ 1 μ} {X Y : ℕ → Lp ℝ 1 μ} {s₀ s₁ : ℝ≥0}

/-! ## Positive mass seen by a smooth test centered at any given point -/

section
def observed (φ : E → ℝ) (x₀ : Lp ℝ 1 μ) := E5Tests.dual μ x₀ φ

omit [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem observed_int (hw : Cutoff μ c K R z φ) (x₀ : Lp ℝ 1 μ) :
    Integrable (fun x => x₀ x * φ x) μ :=
  (L1.integrable_coeFn _).mul_bdd hw.smooth.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hw.range x).1]
      exact (hw.range x).2)

omit [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem observed_cont (hw : Cutoff μ c K R z φ) :
    Continuous (observed φ : Lp ℝ 1 μ → ℝ) := by
  refine (show LipschitzWith 1 (observed φ : Lp ℝ 1 μ → ℝ) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [NNReal.coe_one,one_mul,Real.dist_eq,E6EulerComparison.dist_eq,OrderGap.distance,
    observed,observed,E5Tests.dual,E5Tests.dual,← integral_sub (observed_int hw f) (observed_int hw g)]
  refine (abs_integral_le_integral_abs).trans ?_
  apply integral_mono ((observed_int hw f).sub (observed_int hw g)).abs
    ((L1.integrable_coeFn f).sub (L1.integrable_coeFn g)).abs
  intro x
  change |f x * φ x - g x * φ x| ≤ |f x - g x|
  rw [← sub_mul,abs_mul,abs_of_nonneg (hw.range x).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hw.range x).2

omit [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem capture (hw : Cutoffs μ c K) (z : E)
    (hx : 0 ≤ᵐ[μ] (x₀ : E → ℝ)) (hm : 0 < ∫ x, x₀ x ∂μ) :
    ∃ R > (0:ℝ), ∃ φ, Cutoff μ c K R z φ ∧ 0 < observed φ x₀ := by
  by_contra! hn
  choose φ hφ using fun n : ℕ => hw (4*((n:ℝ)+1)) (by positivity) z
  have he (n : ℕ) : ∀ᵐ x ∂μ, x₀ x * φ n x = 0 := by
    have hi : 0 ≤ᵐ[μ] fun x => x₀ x * φ n x :=
      hx.mono fun x hx => mul_nonneg hx ((hφ n).range x).1
    exact (integral_eq_zero_iff_of_nonneg_ae hi (observed_int (hφ n) x₀)).mp
      (le_antisymm (hn _ (by positivity) _ (hφ n)) (integral_nonneg_of_ae hi))
  apply hm.ne'
  apply integral_eq_zero_of_ae
  filter_upwards [ae_all_iff.mpr he] with x hx
  obtain ⟨n,hn⟩ := exists_nat_gt (dist x z)
  specialize hx n
  have h₀ := (hφ n).inside x (by linarith)
  rw [h₀,mul_one] at hx
  exact hx

end

/-! ## Selecting a short window with a positive initial reserve -/

section
omit [Nontrivial E] [BorelSpace E] in
theorem short_window {u₀ : ℝ≥0 → ℝ} (hc : 0 < c) (hK : 0 < K)
    (hpq : PowerPair p q) (hA : 0 < A) (hr : 0 < R)
    (hw : Continuous (fun s : ℝ≥0 => u₀ s)) (ht : 0 < s₀) (hu : 0 < u₀ s₀) :
    ∃ B κ ε : ℝ, ∃ s₁ : ℝ≥0, Plan μ c K p q B κ ε ∧
      (s₀:ℝ)-(s₁:ℝ) = 3*span E p A κ R/4 ∧
      B * (R^dim * gauge p A A) < u₀ s₁ := by
  have hg := gauge_pos p hA le_rfl
  let B := u₀ s₀/2/(R^dim*gauge p A A)
  have hb : 0 < B := by unfold B; positivity
  have he : B * (R^dim*gauge p A A) < u₀ s₀ := by
    unfold B
    rw [div_mul_cancel₀ _ (by positivity)]
    exact half_lt_self hu
  have he' := (hw.tendsto s₀).eventually (lt_mem_nhds he)
  obtain ⟨r,h₁,h₂⟩ := Metric.eventually_nhds_iff.mp he'
  have ht' := NNReal.coe_pos.mpr ht
  let M := min r (s₀:ℝ) / (A^(p-1)*R^sF)
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨κ,ε,hκ,hP⟩ := short_plan μ hc hK hpq hb hM
  have hT := span_pos E p hA hP.length hr
  have hL : span E p A κ R ≤ min r (s₀:ℝ) := by
    rw [span,mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp hκ
  let s₁ : ℝ≥0 := ⟨(s₀:ℝ)-3*span E p A κ R/4,by linarith [hL.trans (min_le_right _ _)]⟩
  refine ⟨B,κ,ε,s₁,hP,?_,h₂ (y:=s₁) ?_⟩
  · change (s₀:ℝ)-((s₀:ℝ)-3*span E p A κ R/4) = _
    ring
  change |((s₀:ℝ)-3*span E p A κ R/4)-(s₀:ℝ)| < r
  rw [abs_lt]
  constructor <;> linarith [hL.trans (min_le_left _ _)]

theorem grid_gap (hh : stepSize i ≤ L/4) (he : (s₀:ℝ)-(s₁:ℝ) = 3*L/4) :
    ∃ n : ℕ, index s₁ i + n = index s₀ i ∧ n*stepSize i ∈ Icc (L/2) L := by
  have ht := stepSize_pos i
  obtain ⟨h₀,h₁⟩ := sample_bounds s₀ i
  obtain ⟨h₂,h₃⟩ := sample_bounds s₁ i
  have hi : index s₁ i ≤ index s₀ i := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    exact le_of_mul_le_mul_right (by linarith) ht
  refine ⟨_,Nat.add_sub_of_le hi,?_⟩
  rw [Nat.cast_sub hi,sub_mul]
  constructor <;> linarith

end

/-! ## Lower barrier for a positive time gap on the common mesh -/

section
theorem gap_origin {X : Type*} (f : X → ℝ) : gap 0 1 f = f := by
  ext x
  simp [gap]

theorem Plan.lower (hc : Plan μ c K p q B κ ε)
    (hw : Cutoff μ c K R z φ) (hψ : Window μ (orderAt E) c K (R/2) z ψ) (hr : 0 < R)
    (hh : 0 < h) (hA : 0 < A) (ht : Track μ p c h U V)
    (hv : ∀ i, ∀ᵐ x ∂μ, V i x ∈ Icc (0:ℝ) A)
    (hi : B * (R^dim * gauge p A A) ≤ E5Tests.dual μ (U i) φ)
    (hn : n*h ∈ Icc (span E p A κ R/2) (span E p A κ R)) :
    ∀ᵐ x ∂μ, x ∈ ball z (R/4) → A*(ε/2)^q ≤ V (i+n) x := by
  have he : Side A A 0 1 := .inl ⟨(sub_self A).symm,rfl⟩
  have hs := ht.drop i
  have hw' : B*(R^dim*gauge p A A) ≤ E5Tests.dual μ (gap (0^p) 1 (U (i+0))) φ := by
    rw [Real.zero_rpow hc.exponents.1.ne',gap_origin,Nat.add_zero]
    exact hi
  have h₀ := hc.improve hw hr hh hA le_rfl he hs
    (fun l _ => base_band hc.gain hr hA (hv (i+l))) hw' hψ hn
  rw [gap_origin] at h₀
  exact h₀

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
omit [FractionalOrder E] in
theorem field_lower_limit (hm : 0 < m)
    (hx : Tendsto X atTop (𝓝 x₀)) {O : Set E}
    (h : ∀ᶠ i in atTop, ∀ᵐ x ∂μ, x ∈ O → a ≤ field m (X i) x) :
    ∀ᵐ x ∂μ, x ∈ O → a ≤ field m x₀ x := by
  obtain ⟨i,hi,hv⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  have h₀ : ∀ n : ℕ, ∀ᵐ x ∂μ, (∀ᵐ y ∂μ, y ∈ O → a ≤ field m (X n) y) →
      x ∈ O → a ≤ field m (X n) x := by
    intro n
    by_cases ht : ∀ᵐ y ∂μ, y ∈ O → a ≤ field m (X n) y
    · exact ht.mono fun _ hy _ => hy
    exact Eventually.of_forall fun _ hh => (ht hh).elim
  filter_upwards [hv,ae_all_iff.mpr h₀] with x hx hh
  intro hy
  exact ge_of_tendsto ((pressure_cont hm).continuousAt.tendsto.comp hx)
    ((hi.tendsto_atTop.eventually h).mono fun n hn => hh _ hn hy)

end

/-! ## Positive mass implies strict positivity at every spatial point -/

section
variable (hf : Flow μ c m J F) (hb : Datum μ B w₀)

namespace Flow
include hf hb

theorem positive (ht : 0 < s₀) (hm : 0 < ∫ x, (F s₀ w₀).val x ∂μ)
    (hv : Realized μ (field m (F s₀ w₀).val) v) (z : E) : 0 < v z := by
  obtain ⟨K,hK,hW⟩ := cutoffs μ c
  obtain ⟨R,hr,φ,hφ,h₀⟩ := capture hW z (hf.bounds hb s₀).1 hm
  obtain ⟨_,ψ,_,hψ⟩ := Cutoffs.nested hW z hr
  have hp := inv_pos.mpr hf.power
  have hA := Real.rpow_pos_of_pos hb.pos m
  have hu : Continuous (fun s : ℝ≥0 => observed φ (F s w₀).val) :=
    (observed_cont hφ).comp (hf.limit.time hf.power hf.solve hf.dense w₀)
  obtain ⟨C,κ,ε,s₁,hC,he,hD⟩ := short_window (μ:=μ) (u₀:=fun s => observed φ (F s w₀).val)
    hf.jump hK (pair hp) hA hr hu ht h₀
  have hs := (observed_cont hφ).continuousAt.tendsto.comp (hf.mesh s₁ w₀)
  have hi := span_pos E m⁻¹ hA hC.length hr
  let q := max 1 (m⁻¹)⁻¹
  have hn : ∀ᵐ x ∂μ, x ∈ ball z (R/4) → B^m*(ε/2)^q ≤ field m (F s₀ w₀).val x := by
    apply field_lower_limit hf.power (hf.mesh s₀ w₀)
    filter_upwards [stepSize_zero.eventually
      (gt_mem_nhds (by positivity : 0 < span E m⁻¹ (B^m) κ R/4)),
      hs.eventually (lt_mem_nhds hD)] with i hh hI
    obtain ⟨n,hn,hn'⟩ := grid_gap hh.le he
    unfold sample
    rw [← hn]
    exact hC.lower hφ hψ hr (stepSize_pos i) hA
      (hf.pressure_track hb (stepSize_pos i)) (hf.fields hb (stepSize_pos i))
      (i:=index s₁ i) hI.le hn'
  have hz := hv.closed_on isOpen_ball (isClosed_Ici (a:=B^m*(ε/2)^q))
    (mem_ball_self (by positivity : 0 < R/4) (x:=z)) hn
  exact lt_of_lt_of_le (mul_pos hA (Real.rpow_pos_of_pos (half_pos hC.gain) q)) hz

#print axioms positive
end Flow

end

end NonLocalLib.Application.E6Fifth
