module

public import NonLocalLib.Application.E7TailEstimate
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · A jointly measurable representative for Theorems 4.2 and 4.4

Theorems 4.2 and 4.4, arXiv:1001.0410v2, pp. 13 and 18. Take the upper
limit of averages with a fixed smooth kernel. This choice preserves the
weak equation, agrees with the density almost everywhere on each slice,
and is unchanged by modifications on spatial null sets.
-/

@[expose] public section
noncomputable section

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

/-- Fixed smooth averages with radius 1/(n+1). A limit superior is used
so that no choice of exceptional spatial points depends on parameters. -/
def value (u : E → ℝ) (x : E) := limsup (fun n => wash n u x) atTop

def resolved (U : ℝ → E → ℝ) (t : ℝ) := value (U t)

omit [Nontrivial E] in
theorem resolved_meas (h : Measurable (Function.uncurry U)) :
    Measurable (Function.uncurry (resolved U)) :=
  Measurable.limsup (fun n => blend_meas h n)

omit [Nontrivial E] in
theorem value_congr (h : u =ᵐ[volume] f) : value u = value f := by
  have he (x : E) (n : ℕ) : wash n u x = wash n f x := by
    apply integral_congr_ae
    filter_upwards [h] with z hz
    rw [hz]
  funext x
  unfold value
  simp_rw [he]

omit [Nontrivial E] in
theorem value_ae (hu : Integrable u) : value u =ᵐ[volume] u := by
  filter_upwards [wash_ae hu.locallyIntegrable] with x hx
  exact hx.limsup_eq

omit [Nontrivial E] in
theorem wash_eventual (hu : Integrable u) (h : u ≤ᵐ[volume] f)
    (hf : ContinuousAt f x) (hb : f x < B) :
    ∀ᶠ n : ℕ in atTop, wash n u x ≤ B := by
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp (hf.eventually (gt_mem_nhds hb))
  filter_upwards [scale_zero.eventually (gt_mem_nhds hd)] with n hn
  apply wash_le hu n x
  filter_upwards [h] with y hy
  intro he
  exact le_trans hy (le_of_lt (hd' (by rw [Metric.mem_ball,dist_comm,dist_eq_norm]; exact he.trans hn)))

omit [Nontrivial E] in
theorem value_le (hu : Integrable u) (hn : 0 ≤ᵐ[volume] u)
    (h : u ≤ᵐ[volume] f) (hf : ContinuousAt f x) :
    value u x ≤ f x := by
  by_contra! hh
  obtain ⟨B,hb,hl⟩ := exists_between hh
  apply hl.not_ge
  exact limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun n => wash_nonneg hn n x))
    (wash_eventual hu h hf hb)

omit [Nontrivial E] in
theorem value_at (hu : Integrable u) (hn : 0 ≤ᵐ[volume] u)
    (hf : ContinuousAt u x) : value u x = u x := by
  apply le_antisymm (value_le hu hn (Eventually.of_forall (fun _ => le_rfl)) hf)
  by_contra! hh
  obtain ⟨B,hl,hb⟩ := exists_between hh
  apply hl.not_ge
  have he := wash_eventual hu.neg (Eventually.of_forall (fun _ => le_rfl))
    hf.neg (show (-u) x < -B from neg_lt_neg hb)
  apply le_limsup_of_frequently_le _
    (isBoundedUnder_of_eventually_le
      (wash_eventual hu (Eventually.of_forall (fun _ => le_rfl)) hf (lt_add_one _)))
  apply Eventually.frequently
  filter_upwards [he] with n hn'
  have hh : wash n (-u) x = -wash n u x := by simp [wash,integral_neg]
  rwa [hh,neg_le_neg_iff] at hn'

#print axioms resolved_meas
#print axioms value_congr
#print axioms value_ae
#print axioms wash_eventual
#print axioms value_le
#print axioms value_at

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
theorem Raw.change (h : Raw L M u) (hm : Measurable f) (he : u =ᵐ[volume] f) :
    Raw L M f := by
  refine ⟨hm,?_,h.int.congr he,?_⟩
  · filter_upwards [h.bounds,he] with x hx h
    rwa [← h]
  rw [← integral_congr_ae he]
  exact h.mass

omit [Nontrivial E] in
theorem potential_same (he : u =ᵐ[volume] f) :
    potentialAt b D u = potentialAt b D f := by
  funext x
  unfold potentialAt
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with z hz
  rw [hz]

omit [Nontrivial E] in
theorem DistributionLaw.change (h : DistributionLaw U (flowFlux U Zw) T)
    (he : ∀ t ≥ 0, U t =ᵐ[volume] W t) :
    DistributionLaw W (flowFlux W Zw) T := by
  intro f V hf θ hθ hT
  have h₁ (t) (ht : 0 ≤ t) : (∫ x, f x * W t x) = ∫ x, f x * U t x := by
    apply integral_congr_ae
    filter_upwards [he t ht] with x hx
    rw [hx]
  have h₂ (t) (ht : 0 ≤ t) :
      (∫ x, ⟪V x,flowFlux W Zw t x⟫) = ∫ x, ⟪V x,flowFlux U Zw t x⟫ := by
    apply integral_congr_ae
    filter_upwards [he t ht] with x hx
    rw [flowFlux,flowFlux,carried,carried,hx]
  dsimp only
  rw [h₁ 0 le_rfl]
  refine Eq.trans ?_ (h f V hf θ hθ hT)
  congr 1
  · apply setIntegral_congr_ae measurableSet_Ioc
    exact Eventually.of_forall fun t ht => by dsimp only; rw [h₁ _ ht.1.le]
  apply setIntegral_congr_ae measurableSet_Ioc
  exact Eventually.of_forall fun t ht => by dsimp only; rw [h₂ _ ht.1.le]

open Dissipation E6Continue.Spectral

omit [Nontrivial E] in
theorem HalfStrip.change {q : ℝ → Waves E} (h : HalfStrip s T U q)
    (he : ∀ t ≥ 0, U t =ᵐ[volume] W t) : HalfStrip s T W q := by
  refine ⟨?_,h.finite,h.int⟩
  filter_upwards [h.repr,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht ht'
  apply ht.trans
  filter_upwards [he t ht'.1.le] with x hx
  simp only [complexify,hx]

#print axioms Raw.change
#print axioms potential_same
#print axioms DistributionLaw.change
#print axioms HalfStrip.change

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
theorem EnergyPath.change (h : EnergyPath s D L T U Zw)
    (hm : Measurable (Function.uncurry W)) (he : ∀ t ≥ 0, U t =ᵐ[volume] W t) :
    EnergyPath s D L T W Zw := by
  obtain ⟨q,hq⟩ := h.half
  refine ⟨hm,?_,⟨q,hq.change he⟩,h.speed,h.localSpeed,?_,h.law.change he⟩
  · intro t ht
    rw [← integral_congr_ae (he 0 le_rfl)]
    exact (h.slices t ht).change (hm.comp (measurable_const.prodMk measurable_id)) (he t ht.1)
  filter_upwards [h.force,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht ht'
  rwa [← potential_same (he t ht'.1.le)]

omit [Nontrivial E] in
theorem EnergySolution.change (h : EnergySolution s D L U)
    (hm : Measurable (Function.uncurry W)) (he : ∀ t ≥ 0, U t =ᵐ[volume] W t) :
    EnergySolution s D L W := by
  constructor
  · intro T ht
    obtain ⟨Z,hZ⟩ := h.equation T ht
    exact ⟨Z,hZ.change hm he⟩
  intro t ht
  refine (h.trace t ht).congr' ?_
  filter_upwards [Ioi_mem_nhds ht] with r hr
  apply integral_congr_ae
  filter_upwards [he t ht.le,he r (le_of_lt hr)] with x hx hy
  rw [hx,hy]

omit [Nontrivial E] in
theorem EnergySolution.same (h : EnergySolution s D L U)
    (t : ℝ) (ht : 0 ≤ t) : resolved U t =ᵐ[volume] U t :=
  value_ae (h.space t ht)

omit [Nontrivial E] in
theorem EnergySolution.canonical (h : EnergySolution s D L U) :
    EnergySolution s D L (resolved U) := by
  obtain ⟨_,hh⟩ := h.equation 1 zero_lt_one
  exact h.change (resolved_meas hh.meas) (fun t ht => (h.same t ht).symm)

omit [Nontrivial E] in
theorem EnergySolution.fixed (h : EnergySolution s D L U) (t : ℝ) (ht : 0 ≤ t) :
    resolved (resolved U) t = resolved U t := value_congr (h.same t ht)

omit [Nontrivial E] in
theorem EnergySolution.slice (h : EnergySolution s D L U) (t : ℝ) (ht : 0 ≤ t) :
    Raw L (∫ x, U 0 x) (U t) := by
  obtain ⟨_,hv⟩ := h.equation (t+1) (by linarith)
  exact hv.slices t ⟨ht,le_add_of_nonneg_right zero_le_one⟩

omit [Nontrivial E] in
theorem EnergySolution.agrees (h : EnergySolution s D L U)
    (ht : 0 ≤ t) (hx : ContinuousAt (U t) x) : resolved U t x = U t x :=
  value_at (h.space t ht) ((h.slice t ht).bounds.mono fun _ h => h.1) hx

#print axioms EnergyPath.change
#print axioms EnergySolution.change
#print axioms EnergySolution.same
#print axioms EnergySolution.canonical
#print axioms EnergySolution.fixed
#print axioms EnergySolution.slice
#print axioms EnergySolution.agrees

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
theorem EnergySolution.pointwise (h : EnergySolution s D L U) (ht : 0 ≤ t)
    (hf : Continuous f) (hb : ∀ᵐ y ∂volume, U t y ≤ f y) (x : E) :
    resolved U t x ∈ Icc 0 L ∧ resolved U t x ≤ f x := by
  have hu := h.slice t ht
  have hn : 0 ≤ᵐ[volume] U t := hu.bounds.mono fun _ hy => hy.1
  have hl : U t ≤ᵐ[volume] (fun _ => L) := hu.bounds.mono fun _ hy => hy.2
  refine ⟨⟨?_,value_le hu.int hn hl continuousAt_const⟩,
    value_le hu.int hn hb hf.continuousAt⟩
  exact le_limsup_of_frequently_le
    (Eventually.frequently (Eventually.of_forall (fun n => wash_nonneg hn n x)))
    (isBoundedUnder_of_eventually_le (Eventually.of_forall
      (fun n => wash_le hu.int n x (hv:=hl.mono fun _ hh _ => hh))))

omit [Nontrivial E] in
theorem EnergySolution.envelope (h : EnergySolution s D L U) (ht : 0 ≤ t)
    (hf : Continuous f) (he : precise (U t) =ᵐ[volume] U t)
    (hb : ∀ y, precise (U t) y ≤ f y) (x : E) :
    resolved U t x ∈ Icc 0 L ∧ resolved U t x ≤ f x := by
  apply h.pointwise ht hf _ x
  filter_upwards [he] with y hy
  rw [← hy]
  exact hb y

-- claim: E7-t4-2@1
/-- Use exactly the same representative in (4.6) and (4.16), with the
same normalization and weak equation. Every conclusion below is for
each positive time and every spatial point of this representative. -/
theorem measured42 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hs : s ∈ Ioo (0:ℝ) (1/2)) (hD : 0 < D) (ha : 0 < a) (hA : 0 < A) (L : ℝ) :
    ∃ C > (0:ℝ), ∀ U : ℝ → E → ℝ, EnergySolution s D L U →
      (∀ᵐ z ∂volume, U 0 z ≤ A*exp (-a*‖z‖)) →
      EnergySolution s D L (resolved U) ∧
      (∀ t ≥ 0, resolved U t =ᵐ[volume] U t) ∧
      ∀ t > 0, ∀ x, resolved U t x ∈ Icc 0 L ∧
        resolved U t x ≤ A*exp (C*t-a*‖x‖) := by
  obtain ⟨C,hp,hC⟩ := energy42 E hs hD ha hA L
  refine ⟨C,hp,?_⟩
  intro U h h₀
  refine ⟨h.canonical,h.same,?_⟩
  intro t ht x
  obtain ⟨he,hb⟩ := hC U h h₀ t ht
  exact h.envelope ht.le (by fun_prop) he hb x

-- claim: E7-t4-4@1
/-- The critical and higher orders, with a strictly increasing speed. -/
theorem measured44 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hn : 2 ≤ finrank ℝ E) (hs : s ∈ Ico (1/2:ℝ) 1)
    (hD : 0 < D) (ha : 0 < a) (hA : 0 < A) (L : ℝ) :
    ∃ C > (0:ℝ), ∃ R : ℝ → ℝ, StrictMono R ∧ (∀ t ≥ 0, 0 < R t) ∧
      ∀ U : ℝ → E → ℝ, EnergySolution s D L U →
        (∀ᵐ z ∂volume, U 0 z ≤ A*exp (-a*‖z‖)) →
        EnergySolution s D L (resolved U) ∧
        (∀ t ≥ 0, resolved U t =ᵐ[volume] U t) ∧
        ∀ t > 0, ∀ x, resolved U t x ∈ Icc 0 L ∧
          resolved U t x ≤ A*exp (C*t-a*‖x‖) ∧
          resolved U t x ≤ A*exp (R t*t-a*‖x‖) := by
  obtain ⟨C,hp,R,hm,hr,hC⟩ := energy44 E hn hs hD ha hA L
  refine ⟨C,hp,R,hm,hr,?_⟩
  intro U h h₀
  refine ⟨h.canonical,h.same,?_⟩
  intro t ht x
  obtain ⟨he,hb⟩ := hC U h h₀ t ht
  have h₁ := h.envelope ht.le (f:=fun y => A*exp (C*t-a*‖y‖))
    (by fun_prop) he (fun y => (hb y).1) x
  have h₂ := h.envelope ht.le (f:=fun y => A*exp (R t*t-a*‖y‖))
    (by fun_prop) he (fun y => (hb y).2) x
  exact ⟨h₁.1,h₁.2,h₂.2⟩

#print axioms EnergySolution.pointwise
#print axioms EnergySolution.envelope
#print axioms measured42
#print axioms measured44

end NonLocalLib.Application.E7Fifth.Viscous
