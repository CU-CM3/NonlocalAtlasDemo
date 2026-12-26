module

public import NonLocalLib.Application.F5SlabBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, sublevel-set variations of a minimizer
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

theorem Approx.compare_sublevels (m : Approx b Ω E) (he : MeasurableSet E)
    (hw : Field Ω W) (hf : ContDiff ℝ 1 f) (hh : ∀ z, f z ∈ Icc (0:ℝ) 1)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω)
    (hi : Integrable (price f W)) :
    (∫ z in E, f z * div b W z) ≤ ∫ z in E, price f W z := by
  have hg := int_div b hw.smooth hw.compact
  by_contra! h
  obtain ⟨a,ha,η,hη,t,ht,hcut⟩ :=
    moving_cut hf.continuous hh hg hi (price_nn hw f) h
  have hC : 0 < 1+2*a := by positivity
  let F := E ∩ {z | f z ≤ t}
  have hm : MeasurableSet F := he.inter (isClosed_le hf.continuous continuous_const).measurableSet
  have hm' : ∀ z ∉ tsupport f, z ∈ F ↔ z ∈ E := by
    intro z hz
    have heq : f z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hz).eq_of_nhds
    simp [F,heq,ht.1]
  refine (not_le.mpr (sub_lt_self m.total hη)) (m.compare _ hm ⟨_,hc,hs,hm'⟩ _ ?_)
  intro V hv
  apply le_of_tendsto (balance_limit b E hw hv hf hh ha t)
  filter_upwards [Ioo_mem_nhdsGT (div_pos (sub_pos.mpr ht.2) hC)] with d hd
  have hd' := mul_pos hC hd.1
  have hb := m.blend hw hv hf hi ha hd.1 t
  have ht' := hcut (t+(1+2*a)*d) ⟨by linarith,by linarith [(lt_div_iff₀' hC).mp hd.2]⟩
  have hj := secant_int hf.continuous hh hg E t ((1+2*a)*d)
  have hmix := mixed_int b hw hv (slice_smooth hf a t d).continuous (fun _ => slow_bounds ha _)
  unfold balanced
  rw [integral_sub hmix.integrableOn hj.1,hj.2]
  have hj' : (belowMass f (price f W) E (t+(1+2*a)*d) - belowMass f (price f W) E t)/d ≤
      (remnant f (div b W) E t - remnant f (div b W) E (t+(1+2*a)*d))/((1+2*a)*d) - η := by
    apply (mul_le_mul_iff_right₀ hd').mp
    rw [mul_sub ((1+2*a)*d),mul_div_cancel₀ _ hd'.ne',mul_assoc,mul_div_cancel₀ _ hd.1.ne']
    linarith
  linarith

end NonLocalLib.Application.F5.ClassicalArea
