module

public import NonLocalLib.Application.N3
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · L² on the interval and zero extension

Tao, Tian and Du (2017), (1), (6) and (8), pp. 283–284.
The physical states below are equivalence classes for
Lebesgue measure restricted to the open bar. Zero extension
is an isometry and preserves the two-point form.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Energy
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel
open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Neumann NonLocalLib.Kernel.Isotropic
open scoped Classical ContDiff RealInnerProductSpace

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J
local notation "X" => Lp ℝ 2 (volume : Measure ℝ)
local notation "Y" => Lp ℝ 2 μ


variable {k f g : ℝ → ℝ} {δ : ℝ}

def onBar (u : X) : Y :=
  ((Lp.memLp u).mono_measure Measure.restrict_le_self).toLp _

theorem onBar_ae (u : X) : ⇑(onBar u) =ᵐ[μ] u :=
  ((Lp.memLp u).mono_measure Measure.restrict_le_self).coeFn_toLp

theorem onBar_lipschitz : LipschitzWith 1 onBar := by
  intro u v
  rw [ENNReal.coe_one, one_mul, Lp.edist_def, Lp.edist_def,
    eLpNorm_congr_ae ((onBar_ae u).sub (onBar_ae v))]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

def cut (u : Y) := (J).indicator (u : ℝ → ℝ)

theorem cut_mem (u : Y) : MemLp (cut u) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr (Lp.memLp u)

theorem cut_square (u : Y) : Square (cut u) :=
  ⟨(Lp.stronglyMeasurable u).measurable.indicator measurableSet_Ioo,
    (memLp_two_iff_integrable_sq (cut_mem u).aestronglyMeasurable).mp (cut_mem u)⟩

theorem cut_ae (u : Y) : cut u =ᵐ[μ] u := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact indicator_of_mem hx _

theorem cut_zero (u : Y) : ∀ x ∉ J, cut u x = 0 := fun _ hx => indicator_of_notMem hx _

def extend (u : Y) : X := (cut_square u).asLp

theorem extend_ae (u : Y) : ⇑(extend u) =ᵐ[volume] cut u := (cut_square u).coe_asLp

theorem extend_on (u : Y) : ⇑(extend u) =ᵐ[μ] u :=
  ((extend_ae u).filter_mono (ae_mono Measure.restrict_le_self)).trans (cut_ae u)

theorem onBar_extend (u : Y) : onBar (extend u) = u :=
  Lp.ext ((onBar_ae _).trans (extend_on u))

theorem extend_isometry : Isometry extend := by
  intro u v
  rw [Lp.edist_def, Lp.edist_def, eLpNorm_congr_ae ((extend_ae u).sub (extend_ae v))]
  change eLpNorm ((J).indicator (⇑u) - (J).indicator (⇑v)) 2 volume = _
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet]
  congr 1
  funext x
  simp only [Pi.sub_apply, indicator]
  split <;> simp

theorem compact_on_bar (w : ℕ → Y)
    (hc : IsCompact (closure (range (fun n => extend (w n))))) :
    IsCompact (closure (range w)) := by
  have h := hc.image onBar_lipschitz.continuous
  apply h.of_isClosed_subset isClosed_closure
  apply closure_minimal _ h.isClosed
  rintro _ ⟨n,rfl⟩
  exact ⟨extend (w n), subset_closure ⟨n,rfl⟩, onBar_extend _⟩

theorem form_ae {f' g' : ℝ → ℝ} (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    bilinear J k δ f g = bilinear J k δ f' g' := by
  apply integral_congr_ae
  filter_upwards [hf,hg] with x hx hx'
  apply integral_congr_ae
  filter_upwards [hf,hg] with y hy hy'
  rw [hx,hx',hy,hy']

theorem energy_ae (h : f =ᵐ[μ] g) : form J J f k δ = form J J g k δ := by
  rw [← BondScale.diagonal, ← BondScale.diagonal, form_ae h h]

theorem energy_shift (u : Y) (a : ℝ) :
    form J J (fun x => cut u x - a) k δ = form J J u k δ := by
  apply integral_congr_ae
  filter_upwards [cut_ae u] with x hx
  apply integral_congr_ae
  filter_upwards [cut_ae u] with y hy
  rw [hy,hx,sub_sub_sub_cancel_right]

/-- Formula (8) written in the scalar bar coordinates. The
profile k incorporates the normalization factor from (6). -/
theorem form_explicit (u v : Y) : bilinear J k δ u v =
    ∫ x in J, ∫ y in J, k (|y-x|/δ) / δ^3 * ((u y-u x)*(v y-v x)) := by
  simp only [bilinear, scaled, Real.norm_eq_abs, Module.finrank_self]

#print axioms compact_on_bar
#print axioms extend_isometry

end NonLocalLib.Application.N3.Energy
