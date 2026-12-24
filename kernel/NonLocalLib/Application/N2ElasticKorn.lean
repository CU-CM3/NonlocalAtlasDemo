module

public import NonLocalLib.Application.N2ElasticRestriction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology Module Metric
open scoped RealInnerProductSpace ContDiff NNReal Classical

namespace NonLocalLib.Application.N2
open Isotropic BondScale SourceForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ} {δ : ℝ} {u v : E → ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)

namespace Elastic

local notation "I" => Fin (finrank ℝ E)

variable {r : ℝ}

omit [Nontrivial E] in
section

def flat (a x : ℝ) : ℝ := if x < a then 1 else 0

theorem flat_core {a : ℝ} (pos : 0 < a) (unit : a ≤ 1) :
    Core (flat a) (a/2) 1 :=
  ⟨half_pos pos, (half_lt_self pos).le.trans unit, one_pos,
    fun _ _ => by unfold flat; split <;> norm_num,
    fun _ hx => by rw [flat, ite_eq_left (hx.2.trans_lt (half_lt_self pos))]⟩

theorem shift_eq (sq : Square u) (r : ℝ) (z : E) :
    shift univ u (r • z) = ‖diff r z sq.asLp‖ ^ 2 := by
  rw [lp_sq, shift]
  apply integral_congr_ae
  filter_upwards [sq.coe_asLp, move_ae (r • z) sq.asLp,
    (measurePreserving_add_right volume (r • z)).quasiMeasurePreserving.ae sq.coe_asLp,
    Lp.coeFn_sub (move (r • z) sq.asLp) sq.asLp] with x hx hm hy hd
  simp only [increment, diff, hd, Pi.sub_apply, hm, hx, hy, mem_univ, and_self, ↓reduceIte]

theorem flat_energy (sq : Square u) (hr : 0 < r) (a : ℝ) :
    FiniteEnergy univ u (flat a) r ∧
    energy univ u (flat a) r =
      (∫ z in ball (0:E) a, ‖diff r z sq.asLp‖ ^ 2) / r ^ 2 := by
  let F := fun z : E => scaled (finrank ℝ E) (flat a) r ‖z‖ * shift univ u z
  let f := fun z : E => ‖diff r z sq.asLp‖ ^ 2
  have c : Continuous f :=
    (((move_cont sq.asLp).comp (f := fun z => r • z)
      (continuous_const.smul continuous_id)).sub continuous_const).norm.pow 2
  have eq (z : E) :
      F (r • z) = (ball 0 a).indicator f z / r ^ (finrank ℝ E + 2) := by
    unfold F
    rw [scaled, norm_smul, Real.norm_of_nonneg hr.le, mul_div_cancel_left₀ _ hr.ne',
      shift_eq sq, flat]
    by_cases h : ‖z‖ < a
    · rw [ite_eq_left h, indicator_of_mem (mem_ball_zero_iff.mpr h)]
      unfold f
      ring
    · rw [ite_eq_right h, indicator_of_notMem (mt mem_ball_zero_iff.mp h), zero_div, zero_mul]
  have i := ((integ_ball c a).integrable_indicator measurableSet_ball).div_const
    (r ^ (finrank ℝ E + 2))
  constructor
  · apply (i.comp_smul (inv_ne_zero hr.ne')).congr
    filter_upwards with z
    change (ball 0 a).indicator f (r⁻¹ • z) / _ = F z
    rw [← eq, smul_inv_smul₀ hr.ne']
  · have b := Measure.integral_comp_smul_of_nonneg volume F r (hR := hr.le)
    simp_rw [eq] at b
    rw [integral_div, integral_indicator measurableSet_ball, smul_eq_mul] at b
    change (∫ z, F z) = (∫ z in ball (0:E) a, f z) / r ^ 2
    rw [pow_add] at b
    field_simp at b ⊢
    linarith only [b]

end

variable {s : MeasurableSet Ω} {U : VectorField E}

omit [Nontrivial E] in
theorem angular_upper (p : Profile E k) {a c : ℝ} (core : Core k a c)
    (h : Admits s k r U) (hr : 0 < r) :
    (∫ z in ball (0:E) a, ‖mixed U r z z‖ ^ 2) ≤
      (r ^ 2 / c) * (2 * cost s k r U) := by
  let f := fun z => ‖strain U r z‖ ^ 2
  obtain ⟨i,b⟩ := h.full p
  have cp := core.lower
  apply le_trans _ (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ r ^ 2 / c))
  rw [law_integral p, ← integral_const_mul, ← integral_indicator measurableSet_ball]
  apply integral_mono ((integ_ball ((diag_cont U r).norm.pow 2) a).integrable_indicator
    measurableSet_ball) (((law_integrable p f).mp i).const_mul _)
  intro z
  by_cases hz : z ∈ ball (0:E) a
  · rw [indicator_of_mem hz]
    by_cases e : z = 0
    · simp [e, mixed, diff, move_zero]
    have zn : 0 < ‖z‖ := norm_pos_iff.mpr e
    have b₁ := core.positive ‖z‖ ⟨zn, (mem_ball_zero_iff.mp hz).le⟩
    have b₂ : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le.trans core.unit
    have b₃ : c * ‖z‖ ^ 2 ≤ k ‖z‖ :=
      (mul_le_of_le_one_right cp.le (pow_le_one₀ zn.le b₂)).trans b₁
    dsimp only [f]
    rw [strain, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
    simp only [Pi.pow_apply]
    nlinarith only [mul_le_mul_of_nonneg_right b₃ (sq_nonneg ‖mixed U r z z‖)]
  · rw [indicator_of_notMem hz]
    have m := core.nonneg ‖z‖ (norm_nonneg z)
    dsimp only
    positivity

theorem korn (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1)) :
    ∃ a C : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < C ∧
      ∀ r > 0, ∀ U : VectorField E, Admits s k r U →
      ∀ (i : I) (u : E → ℝ) (sq : Square u), sq.asLp = U i →
        FiniteEnergy univ u (flat a) r ∧ energy univ u (flat a) r ≤ C * cost s k r U := by
  obtain ⟨a,c,core⟩ := core_of_profile p mono
  obtain ⟨L,lp,bd⟩ := angular_control (E := E) (a/2) (half_pos core.radius)
  have cp := core.lower
  refine ⟨a/2, 2*L/c, half_pos core.radius, (half_lt_self core.radius).le.trans core.unit,
    by positivity, fun r hr U h i u sq eq => ?_⟩
  obtain ⟨f,g⟩ := flat_energy sq hr (a/2)
  refine ⟨f,?_⟩
  rw [g,eq,div_le_iff₀ (by positivity : 0 < r ^ 2)]
  have b := bd U r i
  rw [show 2 * (a / 2) = a by ring] at b
  exact b.trans ((mul_le_mul_of_nonneg_left (angular_upper p core h hr) lp.le).trans_eq (by ring))

#print axioms korn

end Elastic

end NonLocalLib.Application.N2
