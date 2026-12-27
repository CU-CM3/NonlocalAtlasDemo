module

public import NonLocalLib.Application.F5PlaneHolder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Taking a difference lowers the polynomial growth order by one half
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}
local notation "vol" => (volume : Measure H)

variable {L : ℝ}
variable [Nontrivial H]

omit [Nontrivial H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
theorem root_scaled (hr : 0 < R) (h : H) :
    Real.sqrt ‖R⁻¹ • h‖ = Real.sqrt ‖h‖ / R^((1:ℝ)/2) := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹),
    Real.sqrt_mul (by positivity),Real.sqrt_inv,inv_mul_eq_div,Real.sqrt_eq_rpow R]

theorem delta_bound (hs : 0 < s) (hs' : s < 1) (ha : 0 ≤ α) (ha' : α < s)
    (hf : Harmonic s α f) (hb : b ≤ 1+α) (hc : 0 < C) (bh : AtScale b C f)
    (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (hh : ‖h‖ ≤ R) :
    |diff h f x| ≤ 4*C*constant H s α*Real.sqrt ‖h‖ * R^(b-1/2) := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  have u : ‖R⁻¹ • h‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹),inv_mul_le_iff₀ hr,mul_one]
    exact hh
  obtain ⟨p,q⟩ := hf.recenter ha (ha'.trans hs').le hb hc bh hR hx
  have k := holder hs hs' ha ha' p q u
  simp only [zoom,smul_inv_smul₀ hr.ne',smul_zero,add_zero,← mul_sub,abs_mul] at k
  rw [abs_of_pos (by positivity : 0 < (4*C*R^b)⁻¹),root_scaled hr] at k
  apply ((inv_mul_le_iff₀ (by positivity : 0 < 4*C*R^b)).mp k).trans
  rw [Real.rpow_sub hr]
  exact le_of_eq (by ring)

theorem Scale.delta (hs : 0 < s) (hs' : s < 1) (ha : 0 ≤ α) (ha' : α < s)
    (hf : Harmonic s α f) (hb : b ≤ 1+α) (sc : Scale b f) (h : H) :
    Scale (b-1/2) (diff h f) := by
  obtain ⟨K,hK,hfK⟩ := sc
  let m := max 1 ‖h‖
  have h1 : 1 ≤ m := le_max_left _ _
  have h2 : ‖h‖ ≤ m := le_max_right _ _
  have hm : 0 < m := zero_lt_one.trans_le h1
  have hc : 0 < constant H s α := by linarith [constant_large (H:=H) s α]
  let L := 4*K*constant H s α*Real.sqrt ‖h‖
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨1+L*m^(b-1/2),by positivity,fun R hR x hx => ?_⟩
  have hr : 0 < R := zero_lt_one.trans_le hR
  have u : R ≤ m*R := le_mul_of_one_le_left hr.le h1
  have v : m ≤ m*R := le_mul_of_one_le_right hm.le hR
  apply (delta_bound hs hs' ha ha' hf hb hK hfK (hR.trans u)
    (hx.trans u) (h2.trans v)).trans
  rw [Real.mul_rpow hm.le hr.le,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end NonLocalLib.Application.F5.Planar
