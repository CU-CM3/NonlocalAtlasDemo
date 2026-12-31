module

public import NonLocalLib.Application.G6SliceLowerBound
public import NonLocalLib.Kernel.RadialMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G6, finite energy and the isotropic second moment
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
open Module Metric
open NonLocalLib.Kernel.BondScale
variable {u v : E → ℝ} {g : E → E} {r κ B : ℝ}
open NonLocalLib.Kernel.CellAverage
local notation "vol" => (volume : Measure E)
local notation "eng" => NonLocalLib.Kernel.RadialGraph.energy
variable {c : ℝ}
open scoped RealInnerProductSpace ContDiff
variable {z : E} {d f : E → ℝ}
variable {w : ℕ → E → ℝ} {φ : ℕ → ℕ} {M : ℝ}

def part (D : Set E) (ρ : E → ℝ) (η : ℝ → ℝ) (w : ℕ → E → ℝ) (ε : ℕ → ℝ)
    (n : ℕ) (z : E) := ENNReal.ofReal (η ‖z‖ * slice D ρ (w n) (ε n) z)

def low (D : Set E) (ρ : E → ℝ) (η : ℝ → ℝ) (w : ℕ → E → ℝ) (ε : ℕ → ℝ)
    (z : E) := liminf (fun n => part D ρ η w ε n z) atTop

def lowerTotal (μ : Measure E) (η : ℝ → ℝ) (w : ℕ → E → ℝ) (ε : ℕ → ℝ) :=
  liminf (fun n => ENNReal.ofReal (eng η μ (finrank ℝ E) 2 (ε n) (w n))) atTop

theorem Region.fatou (h : Region D μ ρ a b) (hp : Profile η) (S : SequenceOn D u w ε) :
    AEMeasurable (low D ρ η w ε) volume ∧
      (∫⁻ z, low D ρ η w ε z) ≤ lowerTotal μ η w ε := by
  have hx (n : ℕ) := h.slices hp (S.pos n) (h.from_volume (S.finite n)).1
  have hm (n : ℕ) : AEMeasurable (part D ρ η w ε n) volume :=
    (hx n).1.aemeasurable.ennreal_ofReal
  refine ⟨AEMeasurable.liminf hm,(lintegral_liminf_le' (u:=atTop) hm).trans_eq ?_⟩
  unfold lowerTotal
  refine congrArg (fun F : ℕ → ℝ≥0∞ => liminf F atTop) (funext fun n => ?_)
  rw [(hx n).2]
  exact (ofReal_integral_eq_lintegral_ofReal (hx n).1 (Eventually.of_forall fun z =>
    mul_nonneg (hp.nonneg _) (h.slice_nn _ _ _))).symm

omit [IsProbabilityMeasure μ] in
theorem Region.low_deriv (h : Region D μ ρ a b) (S : SequenceOn D u w ε)
    (hz : 0 < η ‖z‖) (hl : low D ρ η w ε z ≠ ⊤) :
    ∃ d, DerivIn D u z d ∧
      ENNReal.ofReal (η ‖z‖ * ∫ x, D.indicator ρ x ^ 2 * d x ^ 2) ≤ low D ρ η w ε z := by
  obtain ⟨φ,hφ,hφ'⟩ := exists_seq_tendsto_liminf (f:=atTop)
    (u:=fun n => part D ρ η w ε n z)
  have ht := ((ENNReal.tendsto_toReal hl).comp hφ).div_const (η ‖z‖)
  have he : Tendsto (fun n => slice D ρ ((w ∘ φ) n) ((ε ∘ φ) n) z)
      atTop (𝓝 ((low D ρ η w ε z).toReal / η ‖z‖)) := by
    refine ht.congr fun n => ?_
    simp only [Function.comp_apply,part,ENNReal.toReal_ofReal
      (mul_nonneg hz.le (h.slice_nn _ _ _)),mul_div_cancel_left₀ _ hz.ne']
  obtain ⟨d,hd,hb⟩ := h.direction_limit (S.pick hφ') z he
  refine ⟨d,hd,le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_toReal_le⟩
  rw [mul_comm]
  exact (le_div_iff₀ hz).mp hb

theorem Region.gradient_of_finite (h : Region D μ ρ a b) (hp : Profile η)
    (S : SequenceOn D u w ε) (hl : lowerTotal μ η w ε ≠ ⊤) :
    ∃ g, Gradient D u g := by
  obtain ⟨hm,he⟩ := h.fatou hp S
  obtain ⟨c,hc,hc'⟩ := positive_core hp
  refine gradient_from_ball S.target hc ?_
  filter_upwards [ae_lt_top' hm (ne_top_of_le_ne_top hl he)] with z hz
  intro h1
  obtain ⟨d,hd,_⟩ := h.low_deriv S (hc'.trans_le (hp.decreasing h1)) hz.ne
  exact ⟨d,hd⟩

omit [IsProbabilityMeasure μ] in
theorem Region.directional_floor (h : Region D μ ρ a b) (hp : Profile η)
    (S : SequenceOn D u w ε) (hg : Gradient D u g) (z : E) :
    ENNReal.ofReal (η ‖z‖ * directed D ρ g z) ≤ low D ρ η w ε z := by
  by_cases hz : 0 < η ‖z‖
  · by_cases hl : low D ρ η w ε z = ⊤
    · rw [hl]; exact le_top
    obtain ⟨d,hd,hb⟩ := h.low_deriv S hz hl
    have he : directed D ρ g z = ∫ x, D.indicator ρ x ^ 2 * d x ^ 2 := by
      apply integral_congr_ae
      filter_upwards [DerivIn.same h.domain (hg.deriv z) hd] with x hx
      by_cases hh : x ∈ D
      · rw [hx hh]
      simp [hh]
    rwa [he]
  rw [le_antisymm (le_of_not_gt hz) (hp.nonneg _),zero_mul,ENNReal.ofReal_zero]
  exact bot_le

#print axioms Region.fatou
#print axioms Region.low_deriv
#print axioms Region.gradient_of_finite
#print axioms Region.directional_floor

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
open Module Metric
open NonLocalLib.Kernel.BondScale
variable {u v : E → ℝ} {g : E → E} {r κ B : ℝ}
open NonLocalLib.Kernel.CellAverage
local notation "vol" => (volume : Measure E)
local notation "eng" => NonLocalLib.Kernel.RadialGraph.energy
variable {c : ℝ}
open scoped RealInnerProductSpace ContDiff
variable {z : E} {d f : E → ℝ}
open NonLocalLib.Kernel.BondHistory NonLocalLib.Kernel.RadialMoment
variable {e : E}

/-- The coefficient (1.9) in any unit direction. -/
def sigma (η : ℝ → ℝ) (e : E) := ∫ z, η ‖z‖ * ⟪z,e⟫^2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem angle_identity (η : ℝ → ℝ) (v z : E) :
    η ‖z‖ * ⟪z,v⟫^2 = ‖z‖^2 * η ‖z‖ * ⟪v,axis z⟫^2 := by
  have he : ⟪z,v⟫ = ‖z‖ * ⟪v,axis z⟫ := by
    rw [← real_inner_smul_right,axis_cancel,real_inner_comm]
  rw [he]
  ring

theorem isotropic_coefficient (η : ℝ → ℝ) (he : ‖e‖ = 1) (v : E) :
    sigma η v = sigma η e * ‖v‖^2 := by
  by_cases hv : v = 0
  · simp [sigma,hv]
  have hw : Radial (fun z : E => ‖z‖^2 * η ‖z‖) := fun x y h => by simp only [h]
  have h := rotate hw ((axis_unit_of_ne hv).trans he.symm)
  unfold sigma
  simp_rw [angle_identity]
  rw [← h,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with z
  have hi : ⟪v,axis z⟫ = ‖v‖*⟪axis v,axis z⟫ := by rw [← real_inner_smul_left,axis_cancel]
  rw [hi]
  ring

theorem coefficients_pos [Nontrivial E] (hp : Profile η) (hm : moment η (finrank ℝ E))
    (he : ‖e‖ = 1) :
    0 < NonLocalLib.Kernel.RadialGraph.mass η vol ∧ 0 < sigma η e := by
  obtain ⟨c,hc,hc'⟩ := positive_core hp
  obtain ⟨hi,hj⟩ := kernel_data (E:=E) hp hm
  constructor
  · apply (integral_pos_iff_support_of_nonneg (fun _ => hp.nonneg _) hi).mpr
    refine lt_of_lt_of_le (measure_ball_pos volume (0:E) hc) (measure_mono fun z hz => ?_)
    exact (hc'.trans_le (hp.decreasing (by simpa using (mem_ball.mp hz).le : ‖z‖ ≤ c))).ne'
  · have ha : Integrable (fun z => η ‖z‖ * ⟪z,e⟫^2) := by
      simp_rw [angle_identity]
      exact angular_integrable hj e
    apply (integral_pos_iff_support_of_nonneg (fun _ =>
      mul_nonneg (hp.nonneg _) (sq_nonneg _)) ha).mpr
    let U := ball (0:E) c ∩ {z | 0 < ⟪z,e⟫}
    have ho : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const
      (continuous_id.inner continuous_const))
    have hn : U.Nonempty := by
      refine ⟨(c/2) • e,?_,?_⟩
      · rw [mem_ball,dist_zero_right,norm_smul,he,mul_one,Real.norm_of_nonneg
          (half_pos hc).le]
        linarith
      · change 0 < ⟪(c/2) • e,e⟫
        rw [real_inner_smul_left,real_inner_self_eq_norm_sq,he,one_pow,mul_one]
        exact half_pos hc
    refine (ho.measure_pos volume hn).trans_le (measure_mono fun z hz => ?_)
    exact (mul_pos (hc'.trans_le (hp.decreasing
      (by simpa using (mem_ball.mp hz.1).le : ‖z‖ ≤ c))) (sq_pos_of_pos hz.2)).ne'

#print axioms angle_identity
#print axioms isotropic_coefficient
#print axioms coefficients_pos

end NonLocalLib.Application.G6.Physical
