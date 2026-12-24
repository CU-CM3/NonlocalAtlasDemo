module

public import NonLocalLib.Application.N2ElasticLaw
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# N2 · Elastic fields in the L² pivot space

The values of each bounded coefficient outside the physical domain
are ignored. The product is extended by zero. The angular integral
will then live in one fixed real Hilbert space.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module NonLocalLib.Kernel.Isotropic
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.N2.Elastic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℝ → ℝ}

local notation "d" => (finrank ℝ E : ℝ)
local notation "b" => stdOrthonormalBasis ℝ E
local notation "I" => Fin (finrank ℝ E)

local notation "X" => Lp ℝ 2 (volume : Measure E)

abbrev Tensor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  Fin (finrank ℝ E) → Fin (finrank ℝ E) → Lp ℝ 2 (volume : Measure E)

def angular (A : Tensor E) (z : E) : X := ∑ i, ∑ j, probe i j z • A i j

variable {Ω : Set E} {a : E → ℝ}

theorem exists_weight (m : Measurable a) (C : ℝ) (h : ∀ x, ‖a x‖ ≤ C) :
    ∃ L : X →L[ℝ] X, ∀ f : X, ⇑(L f) =ᵐ[volume] fun x => a x * f x := by
  have prod (f : X) : MemLp (fun x => a x * f x) 2 volume := by
    refine ((Lp.memLp f).norm.const_mul C).mono'
      (m.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)
  let T : X →ₗ[ℝ] X :=
    { toFun := fun f => (prod f).toLp _
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [(prod (f + g)).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add ((prod f).toLp _) ((prod g).toLp _),
          (prod f).coeFn_toLp, (prod g).coeFn_toLp] with x ha hb hc hd he
        simp only [Pi.add_apply] at ha hb hc hd he
        rw [ha, hb, hc, hd, he, mul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [(prod (c • f)).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((prod f).toLp _), (prod f).coeFn_toLp] with x ha hb hc hd
        simp only [Pi.smul_apply, smul_eq_mul] at ha hb hc hd
        change ((prod (c • f)).toLp _) x = (c • (prod f).toLp _) x
        rw [ha, hb, hc, hd, mul_left_comm] }
  have bound (f : X) : ‖T f‖ ≤ C * ‖f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(prod f).coeFn_toLp] with x hx
    change ‖((prod f).toLp _) x‖ ≤ _
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)
  exact ⟨T.mkContinuous C bound, fun f => (prod f).coeFn_toLp⟩

def material (Ω : Set E) (a : E → ℝ) : X →L[ℝ] X := by
  classical
  exact if h : ∃ L : X →L[ℝ] X, ∀ f : X, ⇑(L f) =ᵐ[volume] fun x =>
    Ω.indicator a x * f x then h.choose else 0

theorem material_ae (s : MeasurableSet Ω) (m : Measurable a)
    (h : ∃ C : ℝ, ∀ x ∈ Ω, |a x| ≤ C) (f : X) :
    ⇑(material Ω a f) =ᵐ[volume] Ω.indicator (fun x => a x * f x) := by
  obtain ⟨C,hC⟩ := h
  have bound (x : E) : ‖Ω.indicator a x‖ ≤ max C 0 := by
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
      exact (hC x hx).trans (le_max_left ..)
    simp [hx]
  have ex := exists_weight (m.indicator s) _ bound
  rw [material, dite_eq_left ex]
  filter_upwards [ex.choose_spec f] with x hx
  rw [hx]
  by_cases hi : x ∈ Ω <;> simp [hi]

end NonLocalLib.Application.N2.Elastic
