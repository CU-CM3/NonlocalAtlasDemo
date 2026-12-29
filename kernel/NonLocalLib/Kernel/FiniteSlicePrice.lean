module
public import NonLocalLib.Kernel.DeepMajorant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite inner slice price controls the whole section family
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)

/-- Derive the measurable upper bound, and hence integrability on almost
every section, from the lower integral alone. Starts on the boundary of
a core are never used. Convexity of the body is unnecessary. -/
theorem Projection.finite_family (hq : ‖q‖ = 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hc : ConcaveOn ℝ (Ici 0) f)
    (hf : ContinuousOn f (Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hw : Measurable w) (hu : MemLp w 2 (volume.restrict U))
    (hM : 0 ≤ M) (hm : ∀ x, ‖w x‖ ≤ M)
    (hfin : P.insideCost (bondMeasure d C J) (direction q) U a b w < ∞) :
    (∀ᵐ p ∂lineMeasure (bondMeasure d C J) (direction q),
      FiniteSBV (windowSet U (direction q) p) (P.sectionAt (direction q) w p) ∧
      MemLp (P.sectionAt (direction q) w p) ∞
        (volume.restrict (windowSet U (direction q) p))) ∧
    UpperBound (lineMeasure (bondMeasure d C J) (direction q))
      (fun p => griffith (windowSet U (direction q) p) a b (P.sectionAt (direction q) w p))
      (P.insideCost (bondMeasure d C J) (direction q) U a b w) := by
  let μ := bondMeasure d C J
  have : IsFiniteMeasure μ := weight_finite d hC hK hJ
  let e := direction q
  let δ := fun n : ℕ => 1/((n:ℝ)+1)
  have hd (n) : 0 < δ n := by unfold δ; positivity
  have hd' : Antitone δ := by
    intro m n h
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
  have ht' : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let E := fun n => P.deepAction U q (extend f) w (δ n)
  have h₁ := fun n => P.deep_bound hq hC hK hj hJ hc hf ha hr ht hU hb hw hu (hd n)
  have h₂ (n) : Measurable (E n) := (h₁ n).1
  let G := fun p => liminf (fun n => E n p) atTop
  have hG : Measurable G := Measurable.liminf h₂
  have h₃ : (∫⁻ p, G p ∂lineMeasure μ e) ≤ P.insideCost μ e U a b w := by
    refine (lintegral_liminf_le (u := atTop) h₂).trans ?_
    exact (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
      (limsup_le_of_le (by isBoundedDefault) (.of_forall fun n => (h₁ n).2))
  have h₄ := ae_lt_top hG (h₃.trans_lt hfin).ne
  have h₅ := P.limit_mem (μ := μ) (direction_meas q) (dir_unit hq) hU hw hu
  have h₆ := (h₅.and h₄).mono fun p hp => P.deep_row (extended hc hf ha hr ht)
    hq hU hb hw hM hm hd hd' ht' p hp.1 hp.2
  exact ⟨h₆.mono fun _ h => h.1, G,hG,h₆.mono fun _ h => h.2,h₃⟩

#print axioms Projection.finite_family

end NonLocalLib.Kernel.SliceLimit
