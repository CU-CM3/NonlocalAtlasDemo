module

public import NonLocalLib.Application.F4CoverVolumes
public import NonLocalLib.Application.F4CoverVariation
public import NonLocalLib.Application.F4CoverMeasurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, a fixed fraction of a stretched cube close to the envelope

The argument first keeps the sharper constant 16L and only then
uses the common, larger constant C.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.ABP
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity Weak
open NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {α β A B C D E M R r d L a b s σ c ε δ F : ℝ}
  {u f q H : Space n → ℝ} {x y z w p v : Space n} {Ω : Set (Space n)}

namespace Cube

variable {Q P : Cube n}

theorem open_stretch (Q : Cube n) : IsOpen Q.stretch := by
  simp only [stretch,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (((EuclideanSpace.proj i).continuous.sub continuous_const).abs) continuous_const

def band (Q : Cube n) (u : X → ℝ) (C F : ℝ) :=
  {y ∈ Q.stretch | roof u y - C*F*(diam Q.body)^2 ≤ u y}

def strictBand (Q : Cube n) (u : X → ℝ) (C F : ℝ) :=
  {y ∈ Q.stretch | roof u y - C*F*(diam Q.body)^2 < u y}

theorem band_measurable (Q : Cube n) (hu : Hyp a b σ u f) :
    MeasurableSet (Q.band u C F) :=
  Q.open_stretch.measurableSet.inter
    (measurableSet_le (hu.roof_measurable.sub measurable_const) hu.meas)

theorem cap_band (h : Touch u x p) (hL : 0 < L) (hF : f x ≤ F)
    (hr : r ∈ Ioc 0 (1/8)) (hw : Q.width = r/4) (hx : x ∈ Q.lid)
    (hw' : ‖w‖ = 3*r/4) :
    ball w (r/64) ∩ capSet u x p (L*f x) r ⊆ (fun z => x+z) ⁻¹' Q.band u (16*L) F := by
  intro z hz
  refine ⟨stretch_cap hr.1 hw hx hw' hz.1,?_⟩
  have hn : ‖z‖ < r := by simpa using (cap_inside hr.1 hw' hz.1).1
  have hh := h.affine.upper (h.near (z := z) (by linarith [hr.2]))
  rw [add_sub_cancel_left] at hh
  have hz' : u x + ⟪p,z⟫ - u (x+z) ≤ L*f x*r^2 := hz.2
  rw [Q.diameter,hw]
  linarith [mul_le_mul_of_nonneg_left hF (show 0 ≤ L*r^2 by positivity)]

theorem cap_mass [NeZero n] (h : Touch u x p) (hu : Hyp a b σ u f)
    (hg : Abundant u x p (L*f x) r) (hL : 0 < L) (hF : f x ≤ F)
    (hr : r ∈ Ioc 0 (1/8)) (hw : Q.width = r/4) (hx : x ∈ Q.lid) :
    mass n / V n * volume.real Q.body ≤ volume.real (Q.band u (16*L) F) := by
  have hr' := hr.1
  have hv := V_pos n
  have hm := mass_pos n
  have hn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos n)
  let w := diagonal n (3*r/4/Real.sqrt n)
  have hw' : ‖w‖ = 3*r/4 := by
    unfold w
    rw [diagonal_norm n (by positivity),mul_div_cancel₀ _ hn.ne']
  refine le_trans ?_ ((hg _ hw').trans ?_)
  · refine (mul_le_mul_of_nonneg_left (body_upper hr' hw) (by positivity)).trans ?_
    exact le_of_eq (by field_simp)
  have htr := measurePreserving_add_left vol x
  have hme : MeasurableSet (Q.band u (16*L) F) := Q.band_measurable hu
  rw [← htr.measureReal_preimage hme.nullMeasurableSet]
  refine measureReal_mono (cap_band h hL hF hr hw hx hw') ?_
  rw [htr.measure_preimage hme.nullMeasurableSet]
  exact measure_ne_top_of_subset (fun _ hz => hz.1) Q.stretch_finite

theorem band_full [NeZero n] (h : Touch u x p) (hu : Hyp a b σ u f)
    (hg : Abundant u x p (L*f x) r) (hL : 0 < L) (hf : 0 ≤ f x) (hF : f x ≤ F)
    (hr : r ∈ Ioc 0 (1/8)) (hw : Q.width = r/4) (hx : x ∈ Q.lid) (hC : 16*L < C) :
    mass n / V n * volume.real Q.body ≤ volume.real (Q.band u C F) ∧
    (0 < F → mass n / V n * volume.real Q.body ≤ volume.real (Q.strictBand u C F)) := by
  have hlow := cap_mass h hu hg hL hF hr hw hx
  have hd : 0 < diam Q.body := by rw [Q.diameter,hw]; exact div_pos hr.1 (by norm_num)
  constructor
  · refine hlow.trans (measureReal_mono ?_
      (measure_ne_top_of_subset (show Q.band u C F ⊆ Q.stretch from (fun _ hz => hz.1))
        Q.stretch_finite))
    rintro z ⟨hz,hz'⟩
    exact ⟨hz,le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC.le (hf.trans hF)) (sq_nonneg _)) _) hz'⟩
  intro hF'
  refine hlow.trans (measureReal_mono ?_
    (measure_ne_top_of_subset (show Q.strictBand u C F ⊆ Q.stretch from (fun _ hz => hz.1))
      Q.stretch_finite))
  rintro z ⟨hz,hz'⟩
  exact ⟨hz,lt_of_lt_of_le (sub_lt_sub_left (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right hC hF') (sq_pos_of_pos hd)) _) hz'⟩

#print axioms band_full

end Cube

end NonLocalLib.Application.F4.ABP
