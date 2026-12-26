module

public import NonLocalLib.Application.P10FurtherAdjointScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Propagation of two-scale convergence from arbitrary bounded initial sequences
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic
open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.IsAddHaarMeasure]
    {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {ε : ℕ → ℝ}
open NonLocalLib.Kernel.LinearEvolution
namespace Coeff
variable {Ω : Set X} {B C : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [IsFiniteMeasure (m.restrict Ω)] (D : Coeff (m.restrict Ω) Y C B)
    (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    (P : Cell X Y) (hp : p ≠ ∞)

local notation "μ" => m.restrict Ω
local notation "LiftSpace" => Lp C(Y,ℝ) p μ
local notation "V" => Lp ℝ p μ

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q] {T : ℝ}

local notation "M" => Lp ℝ p (Measure.prod μ ν)
local notation "Z" => Lp C(Y,ℝ) q μ

theorem adjoint_reconstruction (hΩ : MeasurableSet Ω) (he : ∀ n, ε n ≠ 0)
    (hε : Tendsto ε atTop (𝓝 0)) (z : LiftSpace) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => ‖prop (D.adjointScale P hp (ε n)) t (reconstruct μ P (ε n) z) -
      reconstruct μ P (ε n) (prop (D.adjointGenerator ν hp) t z)‖) atTop (𝓝 0) := by
  exact NonLocalLib.Application.P10Reconstruction.firstReconstruction
    (A := fun n => D.adjointScale P hp (ε n)) (R := fun n => reconstruct (p := p) μ P (ε n))
    (B := D.adjointGenerator ν hp) (b := 0) (x := z)
    (u := fun s => prop (D.adjointGenerator ν hp) s z)
    (U := fun n s => prop (D.adjointScale P hp (ε n)) s (reconstruct μ P (ε n) z))
    (fun n => D.adjoint_bound P hp (ε n)) (fun n => reconstruct_norm μ P (ε n))
    (D.adjoint_defect ν P hp hΩ he hε)
    (prop_solve _ z) (fun n => by
      simp only [Function.comp_def,Pi.zero_apply,map_zero]
      exact prop_solve _ _) ht

theorem tested (hq : q ≠ ∞) (hs : ∀ s t, D.K s t = D.K t s)
    (hΩ : MeasurableSet Ω) (he : ∀ n, ε n ≠ 0)
    (hε : Tendsto ε atTop (𝓝 0)) {u₀ : M} {a : ℕ → V} {L : ℝ}
    (ha : ∀ n, ‖a n‖ ≤ L)
    (h : ∀ z : Z, Tendsto (fun n => pair μ p q (a n) (reconstruct μ P (ε n) z))
      atTop (𝓝 (cellPair ν μ p q u₀ z))) {t : ℝ} (ht : t ∈ Icc 0 T) (z : Z) :
    Tendsto (fun n => pair μ p q (prop (D.atScale P hp (ε n)) t (a n))
      (reconstruct μ P (ε n) z)) atTop
      (𝓝 (cellPair ν μ p q (prop (D.generator ν hp) t u₀) z)) := by
  let w := prop (D.adjointGenerator ν hq) t z
  let test := fun n => prop (D.adjointScale P hq (ε n)) t (reconstruct μ P (ε n) z)
  let approx := fun n => reconstruct μ P (ε n) w
  have ht' : Tendsto (fun n => pair μ p q (a n) (test n - approx n)) atTop (𝓝 0) := by
    have hb := (D.adjoint_reconstruction ν P hq hΩ he hε z ht).const_mul (‖pair μ p q‖ * L)
    rw [mul_zero] at hb
    refine squeeze_zero_norm (fun n => ?_) hb
    exact ((pair μ p q (a n)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((pair μ p q).le_of_opNorm_le le_rfl _ |>.trans
        (mul_le_mul_of_nonneg_left (ha n) (norm_nonneg _))) (norm_nonneg _))
  have hj := ht'.add (h w)
  rw [zero_add] at hj
  rw [prop_dual _ _ _ (D.limit_adjoint ν hp hq hs)]
  refine hj.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [map_sub,prop_dual _ _ _ (D.scale_adjoint P hp hq hs (ε n))]
  exact sub_add_cancel _ _

end Coeff

end NonLocalLib.Application.P10.Periodic
