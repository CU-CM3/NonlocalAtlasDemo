module

public import NonLocalLib.Application.P10StateForces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diagonal actions, density inversion and order of composition
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

section
variable {V U Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {V' U' Z' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup U'] [NormedSpace ℝ U'] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']

variable {I : Type*} [Fintype I]
    {R : Bridge U V Z} {T : Bridge U' V' Z'} {D : Pairing R T}


def Consistent.diagonal (A : Consistent R) (I : Type*) [Fintype I] :
    Consistent (R.vector I) where
  micro n := component I (A.micro n)
  regular := component I A.regular
  uniform := by
    obtain ⟨c,hc⟩ := A.uniform
    have h₀ := (norm_nonneg _).trans (hc 0)
    refine ⟨c,fun n => ContinuousLinearMap.opNorm_le_bound _ h₀ ?_⟩
    intro v
    exact (pi_norm_le_iff_of_nonneg (mul_nonneg h₀ (norm_nonneg _))).mpr fun i =>
      ((A.micro n).le_of_opNorm_le (hc n) _).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) h₀)
  strong u := tendsto_pi_nhds.mpr fun i => A.strong (u i)

def Entry.diagonal (A : Entry D) (I : Type*) [Fintype I] : Entry (D.vector I) where
  direct := A.direct.diagonal I
  dual := A.dual.diagonal I
  adjoint n v z := by
    change dots I D.bulk (component I (A.direct.micro n) v) z =
      dots I D.bulk v (component I (A.dual.micro n) z)
    simp only [dots_apply,component_apply,A.adjoint]

theorem Consistent.composition [CompleteSpace Z] (A B : Consistent R) :
    (A.comp B).effective = A.effective.comp B.effective := by
  symm
  apply (A.comp B).effective_unique
  intro v
  rw [ContinuousLinearMap.comp_apply,B.compatible,A.compatible]
  rfl

theorem Consistent.effective_inverse [CompleteSpace Z] (A B : Consistent R)
    (h : ∀ u, A.regular (B.regular u) = u) (z : Z) :
    A.effective (B.effective z) = z := by
  apply R.dense.induction_on z (p := fun x => A.effective (B.effective x) = x)
  · exact isClosed_eq (A.effective.continuous.comp B.effective.continuous) continuous_id
  · intro u
    rw [B.compatible,A.compatible,h]

end

variable {d : ℕ} {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {Ω : Set (V d)}

variable (S : Scales Ω Y)
local notation "μ" => Measure.restrict volume Ω

variable (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : p ≠ ∞) (hq : q ≠ ∞) [IsFiniteMeasure (Measure.restrict volume Ω)]

local notation "𝒟" => Pairing.vector (S.pairing volume ν hp hq) (Fin d)
local notation "Eₚ" => Fin d → Lp ℝ p (Measure.restrict volume Ω)
local notation "Zₚ" => Fin d → Lp ℝ p (Measure.prod (Measure.restrict volume Ω) ν)
local notation "Uₚ" => Fin d → Lp C(Y,ℝ) p (Measure.restrict volume Ω)


namespace Medium
def coeff (g : C(Y,ℝ)) : Entry 𝒟 := (material S ν hp hq g).diagonal (Fin d)

theorem exact_sample (g : C(Y,ℝ)) (n : ℕ) (u : Uₚ) :
    (coeff S ν hp hq g).direct.micro n
      (component (Fin d) (reconstruct μ S.P (S.e n)) u) =
    component (Fin d) (reconstruct μ S.P (S.e n)) ((coeff S ν hp hq g).direct.regular u) := by
  funext i
  let M := Multiplier.periodic volume S g
  let r := reconstruct μ S.P (S.e n) (p := p)
  change (M.physical n).applyLp (r (u i)) = r (M.cell.applyLp (u i))
  apply Lp.ext
  filter_upwards [(M.physical n).coe (r (u i)),
    reconstruct_coe μ S.P (S.e n) (M.cell.applyLp (u i)),M.cell.coe (u i),
    reconstruct_coe μ S.P (S.e n) (u i)] with x ha hb hc hd
  change r (M.cell.applyLp (u i)) x = _ at hb
  change r (u i) x = _ at hd
  rw [ha,hb,hc,hd]
  rfl

theorem regular_inverse (g h : C(Y,ℝ)) (hg : ∀ y, g y * h y = 1) (u : Uₚ) :
    (coeff S ν hp hq g).direct.regular ((coeff S ν hp hq h).direct.regular u) = u := by
  funext i
  let A := Multiplier.periodic volume S g
  let B := Multiplier.periodic volume S h
  change A.cell.applyLp (B.cell.applyLp (u i)) = u i
  apply Lp.ext
  filter_upwards [A.cell.coe (B.cell.applyLp (u i)),B.cell.coe (u i)] with x ha hb
  rw [ha,hb]
  change g * (h * u i x) = u i x
  have he : g * h = 1 := by ext y; exact hg y
  rw [← mul_assoc,he,one_mul]

theorem physical_inverse (g h : C(Y,ℝ)) (hg : ∀ y, g y * h y = 1) (n : ℕ) (v : Eₚ) :
    (coeff S ν hp hq g).direct.micro n ((coeff S ν hp hq h).direct.micro n v) = v := by
  funext i
  let A := (Multiplier.periodic volume S g).physical n
  let B := (Multiplier.periodic volume S h).physical n
  change A.applyLp (B.applyLp (v i)) = v i
  apply Lp.ext
  filter_upwards [A.coe (B.applyLp (v i)),B.coe (v i)] with x ha hb
  rw [ha,hb]
  change g (S.P.phase (S.e n) x) * (h (S.P.phase (S.e n) x) * v i x) = v i x
  rw [← mul_assoc,hg,one_mul]

end Medium

end NonLocalLib.Application.P10.Periodic.State
