module

public import NonLocalLib.Application.P10FurtherPropagation
public import NonLocalLib.Application.P10FurtherNorming
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-scale limit for unprepared scalar initial conditions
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
local notation "U" => Lp C(Y,ℝ) p μ
local notation "V" => Lp ℝ p μ

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q] {T : ℝ}

local notation "M" => Lp ℝ p (Measure.prod μ ν)
local notation "Z" => Lp C(Y,ℝ) q μ

def initialLimit (u₀ : M) (a : ℕ → V) (ε : ℕ → ℝ) (q : ℝ≥0∞)
    [Fact (1 ≤ q)] [p.HolderConjugate q] :=
  ∀ z : Lp C(Y,ℝ) q μ, Tendsto (fun n => ∫ x in Ω, a n x * z x (P.phase (ε n) x) ∂m)
    atTop (𝓝 (∫ x in Ω, ∫ y, u₀ (x,y) * z x y ∂ν ∂m))

omit [FiniteDimensional ℝ X] [m.IsAddHaarMeasure] [IsTopologicalAddGroup Y]
    [ν.IsAddLeftInvariant] in
theorem initial_pair {u₀ : M} {a : ℕ → V} (h : initialLimit ν P u₀ a ε q) (z : Z) :
    Tendsto (fun n => pair μ p q (a n) (reconstruct μ P (ε n) z))
      atTop (𝓝 (cellPair ν μ p q u₀ z)) := by
  rw [cellPair_eq]
  apply (h z).congr'
  filter_upwards with n
  rw [pair_eq]
  apply integral_congr_ae
  filter_upwards [reconstruct_coe μ P (ε n) z] with x hx
  rw [hx]

-- claim: P10-t3-1@1
/-- Theorem 3.1 with the two-scale initial and space-time tests from
Definitions 2.3 and 2.5. The full Lᵖ product generator is formula above,
and on_micro gives (3.3). The initial norms need not be supplied:
they are controlled by applying uniform boundedness to slow tests. -/
theorem rough_initial (hq : q ≠ ∞) (hr : 1 < p.toReal)
    (hd : (p.toReal - 1) * q.toReal = p.toReal)
    (hs : ∀ s t, D.K s t = D.K t s) (hΩ : MeasurableSet Ω)
    (he : ∀ n, ε n ≠ 0) (hε : Tendsto ε atTop (𝓝 0))
    {u₀ : M} {a : ℕ → V} (h : initialLimit ν P u₀ a ε q)
    {w : ℕ → ℝ → V} (hw : ∀ n, Solves (D.atScale P hp (ε n)) 0 (a n) T (w n)) :
    ∃ u : ℝ → M, ContDiff ℝ 1 u ∧ Solves (D.generator ν hp) 0 u₀ T u ∧
      (∀ v, Solves (D.generator ν hp) 0 u₀ T v → EqOn v u (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, initialLimit ν P (u t) (fun n => w n t) ε q) ∧
      (∀ ψ : ℝ → Z, StronglyMeasurable ψ → MemLp ψ q (volume.restrict (Icc 0 T)) →
        Tendsto (fun n => ∫ t in Icc 0 T, ∫ x in Ω,
          w n t x * ψ t x (P.phase (ε n) x) ∂m) atTop
          (𝓝 (∫ t in Icc 0 T, ∫ x in Ω, ∫ y, u t (x,y) * ψ t x y ∂ν ∂m))) := by
  let u := response (D.generator ν hp) 0 u₀
  have hu : Solves (D.generator ν hp) 0 u₀ T u := response_solves _ continuousOn_const _
  refine ⟨u,smooth_response _ _,hu,fun _ hv => hv.eq_response continuousOn_const,?_⟩
  have h₀ := initial_pair ν P h
  obtain ⟨L,hL⟩ := uniform_initial hp hq hr hd (a := a) fun v => by
    have h' := h₀ (lift q μ Y v)
    simp_rw [lift_id] at h'
    exact ⟨_,h'⟩
  let z := fun n t => prop (D.atScale P hp (ε n)) t (a n)
  have hz (n) : w n =ᵐ[volume.restrict (Icc 0 T)] z n := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using prop_eq (hw n) ht
  have ht (t) (ht : t ∈ Icc 0 T) (v : Z) :
      Tendsto (fun n => pair μ p q (z n t) (reconstruct μ P (ε n) v)) atTop
        (𝓝 (cellPair ν μ p q (u t) v)) := by
    rw [prop_eq hu ht]
    exact D.tested ν P hp hq hs hΩ he hε hL h₀ ht v
  have ia (n t) (v : Z) : pair μ p q (z n t) (reconstruct μ P (ε n) v) =
      ∫ x in Ω, z n t x * v x (P.phase (ε n) x) ∂m := by
    rw [pair_eq]
    apply integral_congr_ae
    filter_upwards [reconstruct_coe μ P (ε n) v] with x hx
    rw [hx]
  constructor
  · intro t hmem v
    have h' := ht t hmem v
    simp_rw [ia,cellPair_eq] at h'
    apply h'.congr'
    filter_upwards with n
    rw [prop_eq (hw n) hmem]
  · intro ψ hm hi
    let M₀ := Real.exp ((C+C)*B*T) * L
    have hc (n) : Continuous (z n) := (prop_continuous _).clm_apply continuous_const
    have hb (n t) (hi : t ∈ Icc 0 T) : ‖z n t‖ ≤ M₀ := by
      have hC := D.kernel_bound.positive
      have hB := D.pos
      apply (prop_bound (D.op_bound P hp (ε n)) hi.1 _).trans
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi.2
        (by positivity))) (hL n) (norm_nonneg _) (Real.exp_pos _).le
    have hc' (n) := (reconstruct (p := q) μ P (ε n)).continuous.comp_stronglyMeasurable hm
    have h' := time_limit (u := z) (v := fun n t => reconstruct μ P (ε n) (ψ t))
      ((hi.integrable (Fact.out : 1 ≤ q)).norm.const_mul M₀) hc hc' (fun n t hmem => by
        apply mul_le_mul (hb n t hmem) _ (norm_nonneg _) ((norm_nonneg _).trans (hb n t hmem))
        simpa only [one_mul] using (reconstruct μ P (ε n)).le_of_opNorm_le
          (reconstruct_norm μ P (ε n)) (ψ t)) (fun t hmem => ht t hmem (ψ t))
    simp_rw [ia,cellPair_eq] at h'
    apply h'.congr'
    filter_upwards with n
    apply integral_congr_ae
    filter_upwards [hz n] with t ht'
    rw [ht']

#print axioms rough_initial
end Coeff

end NonLocalLib.Application.P10.Periodic
