module

public import NonLocalLib.Application.E6EulerFlow
public import NonLocalLib.Application.E6FifthPositivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Consistent pointwise values after smoothing

Use L¹ order and bounded restarts to obtain a single representative on
all positive-time strips. The strict inequality is conditioned on the
current state being nonzero.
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
open E5Parabolic (field field_range Realized realize)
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

variable (hf : Flow μ c m J F) (hb : Datum μ B w₀)

variable {W : ℝ≥0 → Lp ℝ 1 μ} {P₀ : ℝ≥0 → E → ℝ} {a₀ : ℝ≥0}

/-! ## Regularity data for a path restarting from bounded states -/

section
def Restarts (μ : Measure E) (F : ℝ≥0 → bounded μ → bounded μ) (W : ℝ≥0 → Lp ℝ 1 μ) : Prop :=
  ∀ a > (0:ℝ≥0), ∃ B w₀, Datum μ B w₀ ∧ ∀ s, W (s+a) = (F s w₀).val

def Values (μ : Measure E) (m : ℝ) (W : ℝ≥0 → Lp ℝ 1 μ) (P₀ : ℝ≥0 → E → ℝ) : Prop :=
  ∀ s > (0:ℝ≥0), Realized μ (field m (W s)) (P₀ s)

namespace Flow
include hf

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem restarted (hw : Restarts μ F W) (ht : 0 < s₀) :
    ∃ B > (0:ℝ), (0 ≤ᵐ[μ] (W s₀ : E → ℝ)) ∧ Cap μ (W s₀) B := by
  obtain ⟨B,w,hb,he⟩ := hw s₀ ht
  rw [← zero_add s₀,he]
  exact ⟨_,hb.pos,hf.bounds hb _⟩

omit [Nontrivial E] [BorelSpace E] in
theorem values (hw : Restarts μ F W) :
    ∃ P₀, Values μ m W P₀ := by
  have hv (s : ℝ≥0) : ∃ v : E → ℝ, 0 < s → Realized μ (field m (W s)) v := by
    by_cases hs : 0 < s
    · obtain ⟨B,_,hx,hb⟩ := hf.restarted hw hs
      obtain ⟨v,hv⟩ := realize (profile_of hf.power hx hb).pressure_bound.1
        (field_range hf.power hx hb)
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun hh => (hs hh).elim⟩
  choose P₀ hP using hv
  exact ⟨P₀,hP⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem identify (hw : Restarts μ F W) (hv : Values μ m W P₀) (ht : 0 < s₀) :
    (fun x => (P₀ s₀ x)^m⁻¹) =ᵐ[μ] W s₀ := by
  obtain ⟨B,_,hx,hb⟩ := hf.restarted hw ht
  filter_upwards [(hv s₀ ht).agree,(profile_of hf.power hx hb).graph] with x hx hy
  rw [hx,hy.2.symm]

end Flow

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
omit [FractionalOrder E] in
theorem Values.shift (hv : Values μ m W P₀) (ha : 0 < a₀)
    (he : ∀ s, W (s+a₀) = (F s w₀).val) (s : ℝ≥0) :
    Realized μ (field m (F s w₀).val) (P₀ (s+a₀)) := by
  rw [← he]
  exact hv _ (add_pos_of_nonneg_of_pos (by positivity) ha)

end

/-! ## Space-time Hölder bounds and positivity after a bounded restart -/

section
variable (hw : Restarts μ F W) (hv : Values μ m W P₀)

def OnStrips (α : ℝ) (u : ℝ≥0 → E → ℝ) : Prop :=
  ∀ a > (0:ℝ≥0), ∃ C > (0:ℝ), ∀ s t : ℝ≥0, a ≤ s → a ≤ t →
    ∀ x y : E, dist (u s x) (u t y) ≤ C * dist (s,x) (t,y) ^ α

namespace Flow
include hf hw hv

theorem strip (Z : Constants μ c m) : OnStrips Z.rate (fun s x => (P₀ s x)^m⁻¹) := by
  intro a ha
  let b := a/2
  have hb : 0 < b := half_pos ha
  obtain ⟨B,w,hw',he⟩ := hw b hb
  obtain ⟨C,hC,h⟩ := hf.holder hw' Z (hv.shift hb he) (NNReal.coe_pos.mpr hb)
  have h₀ : b+b = a := add_halves a
  have h₁ (s : ℝ≥0) (hs : a ≤ s) : ∃ t : ℝ≥0, (b:ℝ) ≤ t ∧ s = t+b := by
    have hsb : b ≤ s := (half_lt_self ha).le.trans hs
    refine ⟨s-b,?_,(tsub_add_cancel_of_le hsb).symm⟩
    exact NNReal.coe_le_coe.mpr ((le_tsub_iff_right hsb).mpr (h₀.trans_le hs))
  refine ⟨C,hC,?_⟩
  intro s t hs ht x y
  obtain ⟨s',hs',rfl⟩ := h₁ s hs
  obtain ⟨t',ht',rfl⟩ := h₁ t ht
  specialize h s' t' hs' ht' x y
  rw [← separation_eq,separation,NNReal.coe_add,NNReal.coe_add,add_sub_add_right_eq_sub]
  exact h

theorem strict (ht : 0 < s₀) (hm : 0 < ∫ x, W s₀ x ∂μ) (z : E) :
    0 < (P₀ s₀ z)^m⁻¹ := by
  have ht' := half_pos ht
  obtain ⟨B,w,hb,he⟩ := hw (s₀/2) ht'
  have h₀ := hv.shift ht' he (s₀/2)
  have h₁ := he (s₀/2)
  rw [add_halves] at h₀ h₁
  rw [h₁] at hm
  exact Real.rpow_pos_of_pos (hf.positive hb ht' hm h₀ z) _

#print axioms strip
#print axioms strict
end Flow

end

/-! ## Relating smoothed trajectories to bounded Euler restarts -/

section
variable {T₀ : ContractiveExtension.Flow (bounded μ)}

theorem of_boundedFlow (hm : 0 < m) (hc : 0 < c) (hT : BoundedFlow (jumps μ (orderAt E) c) m J T₀) :
    Flow μ c m J T₀.run :=
  ⟨hc,hm,hT.equation,
    fun f _ hr => E6EulerDense.near (order_mem E)
      hc hm hT.equation f hr,⟨T₀.start,fun t ht f => hT.limit f t ht⟩⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
omit [FractionalOrder E] in
theorem ae_nonneg_iff : 0 ≤ᵐ[μ] (x₀ : E → ℝ) ↔ 0 ≤ x₀ := by
  rw [← Lp.coeFn_le]
  exact eventuallyLE_congr (Lp.coeFn_zero ℝ 1 μ).symm EventuallyEq.rfl

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem Flow.order_zero (hf : Flow μ c m J T₀.run) (hx : 0 ≤ x₀) (t : ℝ≥0) :
    0 ≤ᵐ[μ] (T₀.evolve t x₀ : E → ℝ) := by
  have hz : (0 : Lp ℝ 1 μ) ∈ bounded μ :=
    MemLp.zero.ae_eq (Lp.coeFn_zero ℝ 1 μ).symm
  let v : bounded μ := ⟨0,hz⟩
  obtain ⟨A,hA,ha⟩ := E6StepMoment.bound v
  have hv : Datum μ A v := ⟨hA,ae_nonneg_iff.mpr le_rfl,ha⟩
  rw [ae_nonneg_iff]
  refine le_trans ?_ (T₀.ordered_map t hx)
  change 0 ≤ T₀.evolve t v.val
  rw [T₀.agree]
  exact ae_nonneg_iff.mp (hf.bounds hv t).1

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem Flow.restart (hf : Flow μ c m J T₀.run) (hx : 0 ≤ x₀)
    (he : ∀ t, W t = T₀.evolve t x₀)
    (hs : ∀ t > (0:ℝ≥0), eLpNorm (⇑(W t)) ⊤ μ < ⊤) :
    Restarts μ T₀.run W := by
  intro t ht
  let v : bounded μ := ⟨W t,(memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).mpr (hs t ht)⟩
  obtain ⟨A,hA,ha⟩ := E6StepMoment.bound v
  have ho : 0 ≤ᵐ[μ] (W t : E → ℝ) := by rw [he]; exact hf.order_zero hx t
  refine ⟨A,v,⟨hA,ho,ha⟩,fun s => ?_⟩
  rw [he,T₀.add,← he]
  exact T₀.agree s v

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
omit [FractionalOrder E] in
theorem mass_pos (hx : 0 ≤ x₀) (hne : x₀ ≠ 0) : 0 < ∫ x, x₀ x ∂μ := by
  have h := ae_nonneg_iff.mpr hx
  refine (integral_nonneg_of_ae h).lt_of_ne fun h₀ => hne ?_
  exact Lp.ext (((integral_eq_zero_iff_of_nonneg_ae h (L1.integrable_coeFn _)).mp
    h₀.symm).trans (Lp.coeFn_zero _ _ _).symm)

end

/-! ## Pointwise representatives with the same smoothing bound -/

section
variable {T₀ : ContractiveExtension.Flow (bounded μ)}

variable {H₀ : ℝ≥0 → ℝ}

def Representative (μ : Measure E) (x₀ : Lp ℝ 1 μ)
    (W : ℝ≥0 → Lp ℝ 1 μ) (α : ℝ) (H₀ : ℝ≥0 → ℝ) : Prop :=
  ∃ u : ℝ≥0 → E → ℝ,
    (∀ t > (0:ℝ≥0), u t =ᵐ[μ] W t ∧ ∀ x, |u t x| ≤ H₀ t) ∧
    (0 ≤ x₀ → OnStrips α u ∧
      ∀ t > (0:ℝ≥0), ∀ x, 0 ≤ u t x ∧ (W t ≠ 0 → 0 < u t x))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
omit [FractionalOrder E] in
theorem smoothing_cap (hB : 0 ≤ B)
    (h : eLpNorm (⇑x₀) ⊤ μ ≤ ENNReal.ofReal B) : Cap μ x₀ B := by
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)] at h
  filter_upwards [ae_le_eLpNormEssSup (f:=(x₀ : E → ℝ)) (μ:=μ)] with x hx
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hx.trans h)
  rwa [toReal_eNorm,Real.norm_eq_abs,ENNReal.toReal_ofReal hB] at he

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
omit [FractionalOrder E] in
theorem signed_values (hx : ¬0 ≤ x₀)
    (hB : ∀ t > (0:ℝ≥0), 0 ≤ H₀ t) (h : ∀ t > (0:ℝ≥0), Cap μ (W t) (H₀ t)) :
    Representative μ x₀ W α H₀ := by
  refine ⟨fun t x => if |W t x| ≤ H₀ t then W t x else 0,?_,fun hz => (hx hz).elim⟩
  intro t ht
  constructor
  · filter_upwards [h t ht] with x hx
    exact ite_eq_left hx
  intro x
  change |if |W t x| ≤ H₀ t then W t x else 0| ≤ H₀ t
  split
  · assumption
  rw [abs_zero]
  exact hB t ht

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
omit [FractionalOrder E] in
theorem lifted_range (hm : 0 < m) (hb : 0 ≤ B) (hs : 0 ≤ᵐ[μ] (x₀ : E → ℝ))
    (hB : Cap μ x₀ B) (hv : Realized μ (field m x₀) v) (x : E) :
    (v x)^m⁻¹ ∈ Icc (0:ℝ) B := by
  have h := hv.range x (field_range hm hs hB)
  exact ⟨Real.rpow_nonneg h.1 _,
    (Real.rpow_le_rpow h.1 h.2 (inv_pos.mpr hm).le).trans_eq (Real.rpow_rpow_inv hb hm.ne')⟩

end

/-! ## The regular representative of a possibly extinguishing L¹ evolution -/

section
variable {T₀ : ContractiveExtension.Flow (bounded μ)}

variable {H₀ : ℝ≥0 → ℝ}

theorem Flow.regular (hf : Flow μ c m J T₀.run) (Z : Constants μ c m)
    (he : ∀ t, W t = T₀.evolve t x₀)
    (hB : ∀ t > (0:ℝ≥0), 0 ≤ H₀ t)
    (hs : ∀ t > (0:ℝ≥0), eLpNorm (⇑(W t)) ⊤ μ ≤ ENNReal.ofReal (H₀ t)) :
    Representative μ x₀ W Z.rate H₀ := by
  have hC (t : ℝ≥0) (ht : 0 < t) := smoothing_cap (hB t ht) (hs t ht)
  by_cases hx : 0 ≤ x₀
  · have hw := hf.restart hx he (fun t ht => (hs t ht).trans_lt ENNReal.ofReal_lt_top)
    obtain ⟨P₀,hv⟩ := hf.values hw
    have hR (t : ℝ≥0) (ht : 0 < t) (x : E) :=
      lifted_range hf.power (hB t ht) (hf.restarted hw ht).choose_spec.2.1
        (hC t ht) (hv t ht) x
    refine ⟨fun s x => (P₀ s x)^m⁻¹,?_,fun _ => ⟨hf.strip hw hv Z,?_⟩⟩
    · intro t ht
      exact ⟨hf.identify hw hv ht,fun x =>
        (abs_of_nonneg (hR t ht x).1).trans_le (hR t ht x).2⟩
    intro t ht x
    have hpos : 0 ≤ W t := by
      rw [he]
      exact ae_nonneg_iff.mp (hf.order_zero hx t)
    exact ⟨(hR t ht x).1,fun hn => hf.strict hw hv ht (mass_pos hpos hn) x⟩
  exact signed_values hx hB hC

#print axioms Flow.regular

end

end NonLocalLib.Application.E6Fifth
