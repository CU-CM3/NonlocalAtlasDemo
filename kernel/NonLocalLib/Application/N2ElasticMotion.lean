module

public import NonLocalLib.Application.N2WeakJet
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

namespace Elastic

local notation "I" => Fin (finrank ℝ E)

variable {r : ℝ}

omit [Nontrivial E] in
section

/-- Positive spatial translation on the L² pivot. -/
def move (z : E) : X →ₗᵢ[ℝ] X :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_right volume z)

theorem move_ae (z : E) (f : X) :
    ⇑(move z f) =ᵐ[volume] (fun x => f (x+z)) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume z)

theorem move_comp (z w : E) (f : X) : move z (move w f) = move (z+w) f := by
  apply Lp.ext
  filter_upwards [move_ae z (move w f), move_ae (z+w) f,
    (measurePreserving_add_right volume z).quasiMeasurePreserving.ae (move_ae w f)]
    with x a b c
  rw [a,b,← add_assoc]
  exact c

theorem move_zero (f : X) : move 0 f = f := by
  apply Lp.ext
  simpa using move_ae 0 f

theorem move_adj (z : E) (f g : X) : ⟪move z f,g⟫ = ⟪f,move (-z) g⟫ := by
  conv_lhs => rw [← (move (-z)).inner_map_map]
  rw [move_comp, neg_add_cancel, move_zero]

theorem move_cont (f : X) : Continuous (fun z : E => move z f) := by
  let C : C(E,C(E,E)) := (⟨fun q => q.2+q.1, continuous_snd.add continuous_fst⟩ :
    C(E × E,E)).curry
  exact continuous_const.compMeasurePreservingLp (g:=C) (f:=fun _ => f) C.continuous
    (fun z => measurePreserving_add_right volume z) (by norm_num)

/-- Components relative to the fixed orthonormal basis. -/
abbrev VectorField (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  Fin (finrank ℝ E) → Lp ℝ 2 (volume : Measure E)

def project (U : VectorField E) (z : E) := ∑ i, ⟪axis i,z⟫ • U i

def diff (r : ℝ) (z : E) (f : X) := move (r • z) f - f

def mixed (U : VectorField E) (r : ℝ) (z w : E) := diff r z (project U w)

variable (U : VectorField E) (r : ℝ)

theorem project_sub (z w : E) : project U (z-w) = project U z - project U w := by
  simp only [project, inner_sub_right, sub_smul, Finset.sum_sub_distrib]

theorem project_neg (z : E) : project U (-z) = -project U z := by
  simp [project, inner_neg_right]

theorem project_smul (t : ℝ) (z : E) : project U (t • z) = t • project U z := by
  simp only [project, real_inner_smul_right, Finset.smul_sum, mul_smul]

theorem project_axis (i : I) : project U (axis i) = U i := by
  simp [project, axis, orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ E).orthonormal]

theorem mixed_cont : Continuous (fun p : E × E => mixed U r p.1 p.2) := by
  have eq (z w : E) :
      mixed U r z w = ∑ i, ⟪axis i,w⟫ • (move (r • z) (U i) - U i) := by
    simp only [mixed, diff, project, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
  simp_rw [eq]
  apply continuous_finsetSum
  intro i _
  have h : Continuous (fun p : E × E => ⟪axis i,p.2⟫) :=
    (continuous_const (y := axis (E := E) i)).inner (𝕜 := ℝ) continuous_snd
  have m : Continuous (fun p : E × E => move (r • p.1) (U i)) :=
    (move_cont (U i)).comp (show Continuous (fun p : E × E => r • p.1) from
      (continuous_const (y := r)).smul continuous_fst)
  exact h.smul (m.sub (continuous_const (y := U i)))

theorem diag_cont : Continuous (fun z => mixed U r z z) :=
  (mixed_cont U r).comp (f := fun z => (z,z)) (continuous_id.prodMk continuous_id)

theorem mixed_swap (z w : E) : ⟪mixed U r z w,mixed U r w z⟫ =
    ⟪mixed U r (-w) (-w),mixed U r (-z) (-z)⟫ := by
  have idn (a b : E) (f g : X) :
      ⟪move a f,move b g⟫ = ⟪move (-b) f,move (-a) g⟫ := by
    rw [move_adj, move_adj, move_comp, move_comp, neg_neg, add_comm (-a)]
  simp only [mixed, diff, project_neg, smul_neg, map_neg, neg_sub_neg,
    inner_sub_left, inner_sub_right, idn (r • z) (r • w)]
  simp only [move_adj, neg_neg, move_comp]
  simp only [add_comm (r • w)]
  ring

theorem triangle (z w : E) :
    mixed U r z w + mixed U r w z = mixed U r z z + mixed U r w w -
      move (r • z) (mixed U r (w-z) (w-z)) := by
  simp only [mixed, diff, project_sub, map_sub, move_comp, smul_sub,
    add_sub_cancel]
  abel

theorem triangle_bound (z w : E) :
    ‖mixed U r z w‖ ^ 2 + 2 * ⟪mixed U r z w,mixed U r w z⟫ ≤
      3 * (‖mixed U r z z‖ ^ 2 + ‖mixed U r w w‖ ^ 2 + ‖mixed U r (w-z) (w-z)‖ ^ 2) := by
  have aux (a b c : X) : ‖a + b - c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
    have h := (norm_sub_le (a+b) c).trans (add_le_add_left (norm_add_le a b) _)
    apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    nlinarith only [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖b‖-‖c‖),sq_nonneg (‖c‖-‖a‖)]
  have h := aux (mixed U r z z) (mixed U r w w) (move (r • z) (mixed U r (w-z) (w-z)))
  rw [← triangle, LinearIsometry.norm_map, norm_add_sq_real] at h
  linarith only [h, sq_nonneg ‖mixed U r w z‖]

end

end Elastic

end NonLocalLib.Application.N2
