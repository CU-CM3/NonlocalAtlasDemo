module

public import NonLocalLib.Application.N2Cells
public import Mathlib.Analysis.Calculus.MeanValue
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

theorem cost_to_energy (s : MeasurableSet Ω) (p : Profile E k)
    (mono : AntitoneOn k (Ioc 0 1)) (pos : 0 < δ)
    (first : Integrable (fun z : E => k ‖z‖ * ‖z‖))
    {C : ℝ} (sq : Square u) (bd : ∀ z, shift univ u z ≤ C * ‖z‖) :
    |ballForm Ω u k δ| ≤ C * ((∫ z : E, k ‖z‖ * ‖z‖) / δ) := by
  obtain ⟨a,c,core⟩ := core_of_profile p mono
  have ms : Measurable (fun z : E => scaled (finrank ℝ E) k δ ‖z‖) :=
    (p.measurable.comp (measurable_norm.div_const _)).div_const _
  have mf : Measurable (fun q : E × E => (u (q.2 + q.1) - u q.2) ^ 2) :=
    ((sq.measurable.comp (measurable_snd.add measurable_fst)).sub
      (sq.measurable.comp measurable_snd)).pow_const _
  have m : Measurable (source Ω u) :=
    (mf.stronglyMeasurable.integral_prod_right (ν := volume.restrict Ω)).measurable
  have md : Measurable (density Ω u k δ) := ms.mul m
  have dom (z : E) : ‖density Ω u k δ z‖ ≤ C * firstMoment E k δ z := by
    have i := sq.integrable MeasurableSet.univ z
    have small : source Ω u z ≤ shift univ u z := by
      simp only [increment, mem_univ, and_self, ↓reduceIte] at i
      simp only [source, shift, increment, mem_univ, and_self, ↓reduceIte]
      exact setIntegral_le_integral i (Eventually.of_forall fun x => sq_nonneg _)
    have nn : 0 ≤ source Ω u z := integral_nonneg (fun _ => sq_nonneg _)
    rw [density, firstMoment, Real.norm_of_nonneg (mul_nonneg (scaled_pos p pos _) nn),
      mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (small.trans (bd z)) (scaled_pos p pos _)
  have finite := (scaled_first first pos).const_mul C
  have d := finite.mono' md.aestronglyMeasurable (Eventually.of_forall dom)
  rw [← exterior_eq_ballForm s sq core p.measurable p.cutoff pos d, exteriorEnergy,
    ← Real.norm_eq_abs, ← moment_eq E pos, ← integral_const_mul]
  exact norm_integral_le_of_norm_le finite (Eventually.of_forall dom)

omit [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem interior_lip (h : Interior Ω v) : ∃ B : ℝ, ∀ x y, |v x - v y| ≤ B * dist x y := by
  obtain ⟨B, _, b⟩ := h.compact.exists_bound_iteratedFDeriv h.smooth 1
  have bd (x : E) : ‖fderiv ℝ v x‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_one] using b 1 le_rfl x
  refine ⟨B, fun x y => ?_⟩
  rw [← Real.norm_eq_abs, dist_eq_norm]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h.smooth.differentiable (by simp) z)
    (fun z _ => bd z) (mem_univ y) (mem_univ x)

/-- For P0 the squared energy error of a smooth interior test is O(h/δ).
The bound follows from translation losses of individual cells, so no
fractional projection estimate at the H^(1/2) endpoint is needed. -/
theorem Cells.sample_energy (o : IsOpen Ω) (μ : volume Ω ≠ ⊤)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1)) (pos : 0 < δ)
    (first : Integrable (fun z : E => k ‖z‖ * ‖z‖))
    {L h B : ℝ} (hp : 0 ≤ h) (lp : 0 ≤ L) (M : Cells Ω L h)
    {W : Submodule ℝ (BondGraph.space univ Ω False μ k δ)} (full : M.Conforming W)
    (hv : Interior Ω v) (lip : ∀ x y, |v x - v y| ≤ B * dist x y) :
    |ballForm Ω (v - M.sample v) k δ| ≤
      (4 * B ^ 2 * (1 + 2 * (finrank ℝ E + 1 : ℝ) * L) * volume.real Ω *
        (∫ z : E, k ‖z‖ * ‖z‖)) * (h / δ) := by
  have off (x : E) (hx : x ∉ Ω) : v x = 0 :=
    Classical.byContradiction fun h => hx (hv.inside (subset_tsupport v h))
  have sq : Square (v - M.sample v) :=
    hv.square.sub (M.sample_trial o.measurableSet p pos full v).square
  refine (cost_to_energy o.measurableSet p mono pos first sq
    (M.sample_shift μ hp lp sq lip off)).trans_eq ?_
  ring

#print axioms Cells.sample_energy

theorem cell_approximation (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1))
    {r h : ℕ → ℝ} (hr : ∀ n, r n ∈ Ioc (0 : ℝ) 1)
    (hp : ∀ n, 0 < h n) (small : Tendsto (fun n => h n / r n) atTop (𝓝 0))
    {L : ℝ} (lp : 0 ≤ L) (M : ∀ n, Cells Ω L (h n))
    {W : ∀ n, Submodule ℝ (BondGraph.space univ Ω False bounded.measure_lt_top.ne k (r n))}
    (full : ∀ n, (M n).Conforming (W n)) : Approximates W := by
  intro v smooth compact inside
  have hv : Interior Ω v := ⟨smooth,compact,inside⟩
  refine ⟨fun n => (M n).sample v, fun n => (M n).sample_trial o.measurableSet p
    (hr n).1 (full n) v, fun n => full n _, ?_⟩
  by_cases ne : Ω.Nonempty
  · have first := first_of_p0 o bounded ne p mono (hr 0)
      ((M 0).flag_trial o.measurableSet p (hr 0).1 (full 0))
    obtain ⟨B, lip⟩ := interior_lip hv
    let C := 4 * B ^ 2 * (1 + 2 * (finrank ℝ E + 1 : ℝ) * L) * volume.real Ω *
      (∫ z : E, k ‖z‖ * ‖z‖)
    have l := small.const_mul C
    rw [mul_zero] at l
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _)
      (fun n => Cells.sample_energy o bounded.measure_lt_top.ne p mono (hr n).1 first
        (hp n).le lp (M n) (full n) hv lip) l
  · have z : Ω = ∅ := Set.not_nonempty_iff_eq_empty.mp ne
    simp [ballForm, z]

#print axioms cell_approximation

end NonLocalLib.Application.N2
