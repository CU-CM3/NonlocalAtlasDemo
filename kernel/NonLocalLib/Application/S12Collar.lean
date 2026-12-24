module

public import NonLocalLib.Application.S12Weak
public import NonLocalLib.Application.N2ElasticCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# S12 · Recovering the two-endpoint volume constraint

The state-based model uses the entire collar of thickness 2δ.
A nonzero energy contribution must have one endpoint in the body
and the second endpoint at distance at most δ from the first.
Both endpoints therefore lie in the region used in the paper.
-/

@[expose] public section
noncomputable section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology Module Metric
open scoped RealInnerProductSpace Classical
open NonLocalLib.Kernel.Isotropic NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.SourceForm
open NonLocalLib.Application.N2.Elastic

namespace NonLocalLib.Application.S12.Static

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ} {δ μ lam : ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)
local notation "I" => Fin (finrank ℝ E)
local notation "d" => (finrank ℝ E : ℝ)
local notation "ν" => momentLaw E k

def region (Ω : Set E) (δ : ℝ) := cthickening (2*δ) Ω

def physicalBond (k : ℝ → ℝ) (δ : ℝ) (U : VectorField E) (t : E × E) :=
  weight k δ t.1 t.2 * extension U t.1 t.2 ^ 2

theorem collar_support (p : Profile E k) (hr : 0 < δ)
    {U : VectorField E} (h : Supported Ω U) :
    (region Ω δ ×ˢ region Ω δ).indicator (physicalBond k δ U) =ᵐ[volume.prod volume]
      physicalBond k δ U := by
  have both : ∀ᵐ x ∂volume, ∀ i : I, x ∉ Ω → U i x = 0 := ae_all_iff.mpr h
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae both,
    Measure.quasiMeasurePreserving_snd.ae both] with t a b
  obtain ⟨x,y⟩ := t
  by_cases e : (x,y) ∈ region Ω δ ×ˢ region Ω δ
  · exact indicator_of_mem e _
  rw [indicator_of_notMem e]
  change 0 = weight k δ x y * extension U x y ^ 2
  by_cases small : ‖y-x‖ ≤ δ
  · have bnd : dist y x ≤ 2*δ := by rw [dist_eq_norm]; linarith
    have offx : x ∉ Ω := fun hx => e
      ⟨mem_cthickening_of_dist_le x x (2*δ) Ω hx (by simp; positivity),
       mem_cthickening_of_dist_le y x (2*δ) Ω hx bnd⟩
    have offy : y ∉ Ω := fun hy => e
      ⟨mem_cthickening_of_dist_le x y (2*δ) Ω hy (by rwa [dist_comm]),
       mem_cthickening_of_dist_le y y (2*δ) Ω hy (by simp; positivity)⟩
    change ∀ i : I, x ∉ Ω → U i x = 0 at a
    change ∀ i : I, y ∉ Ω → U i y = 0 at b
    simp [extension,fun i => a i offx,fun i => b i offy]
  · have lt : 1 < ‖y-x‖ / δ := (lt_div_iff₀ hr).mpr (by rw [one_mul]; exact lt_of_not_ge small)
    simp [weight,scaled,p.cutoff _ lt]

theorem collar_integral (p : Profile E k) (hr : 0 < δ)
    {U : VectorField E} (h : Supported Ω U) :
    (IntegrableOn (physicalBond k δ U) (region Ω δ ×ˢ region Ω δ) (volume.prod volume) ↔
      Integrable (physicalBond k δ U) (volume.prod volume)) ∧
    (∫ t in (region Ω δ ×ˢ region Ω δ), physicalBond k δ U t ∂volume.prod volume) =
      ∫ t, physicalBond k δ U t ∂volume.prod volume := by
  have s : MeasurableSet (region Ω δ) := isClosed_cthickening.measurableSet
  rw [← integrable_indicator_iff (s.prod s), ← integral_indicator (s.prod s)]
  exact ⟨integrable_congr (collar_support p hr h), integral_congr_ae (collar_support p hr h)⟩

theorem collar_mass (hr : 0 < δ) {U : VectorField E} (h : Supported Ω U) :
    (∫ x in region Ω δ, ∑ i, U i x ^ 2) = massSq U := by
  have s : MeasurableSet (region Ω δ) := isClosed_cthickening.measurableSet
  rw [← integral_indicator s]
  have e : (region Ω δ).indicator (fun x => ∑ i, U i x ^ 2) =ᵐ[volume]
      fun x => ∑ i, U i x ^ 2 := by
    filter_upwards [ae_all_iff.mpr h] with x hx
    by_cases a : x ∈ region Ω δ
    · rw [indicator_of_mem a]
    have b : x ∉ Ω := fun hx => a
      (mem_cthickening_of_dist_le x x (2*δ) Ω hx (by simp; positivity))
    simp [a, fun i => hx i b]
  rw [integral_congr_ae e, integral_finsetSum _ fun i _ => (BondGraph.square_lp (U i)).finite]
  simp only [massSq,lp_sq]

#print axioms collar_integral
#print axioms collar_mass

end NonLocalLib.Application.S12.Static
