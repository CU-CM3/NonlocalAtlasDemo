module

public import NonLocalLib.Application.F5PlaneDilation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Invariance of one-sided inequalities and normalization of solutions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}
local notation "vol" => (volume : Measure H)


theorem Sub.zoomed (hf : Sub s f) (hC : 0 < C) (hr : 0 < R) :
    Sub s (zoom C R f) := by
  intro x v A hA h e he
  let k := C / R^exponent H s * (R^Module.finrank ℝ H)⁻¹
  have hk : 0 < k := by unfold k; positivity
  have hv := hf _ _ _ (by positivity) (h.transfer hC hr) (e/k) (by positivity)
  have hm : Tendsto (fun t : ℝ => R*t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have c : Continuous (fun t : ℝ => R*t) := by fun_prop
      simpa only [mul_zero] using (c.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos hr ht
  filter_upwards [hm.eventually hv] with t ht
  rw [tail_zoom hr]
  change -e ≤ k * _
  apply (div_le_iff₀' hk).mp
  simpa [neg_div] using ht

theorem zoom_sub (hs : Sub s (-f)) (hc : 0 < C) (hr : 0 < R) :
    Sub s (-zoom C R f) := by
  have h : -zoom C R f = zoom C R (-f) := by ext; simp [zoom]
  rw [h]
  exact hs.zoomed hc hr

theorem Harmonic.zoomed (hf : Harmonic s α f) (hc : 0 < C) (hr : 0 < R)
    (hg : Grows α (zoom C R f)) : Harmonic s α (zoom C R f) := by
  have := hf.con
  exact ⟨by unfold zoom; fun_prop,hg,hf.plus.zoomed hc hr,zoom_sub hf.minus hc hr⟩

theorem Harmonic.recenter (hf : Harmonic s α f) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hb : b ≤ 1+α) (hc : 0 < C) (bound : AtScale b C f)
    (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) :
    let g := zoom (4*C*R^b)⁻¹ R (fun w => f (x+w))
    Harmonic s α g ∧ ∀ z, |g z| ≤ gauge α z := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  let g := zoom (4*C*R^b)⁻¹ R (fun w => f (x+w))
  have h : ∀ z, |g z| ≤ gauge α z := by
    intro z
    unfold g zoom
    rw [abs_mul,abs_of_pos (by positivity)]
    exact (inv_mul_le_iff₀ (by positivity)).mpr (bound.recenter hc ha' hb hR hx z)
  exact ⟨(hf.shift ha ha' x).zoomed (by positivity) hr
    ⟨1,by norm_num,fun z => by simpa only [one_mul] using h z⟩,h⟩

end NonLocalLib.Application.F5.Planar
