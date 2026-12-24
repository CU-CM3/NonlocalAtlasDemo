module

public import NonLocalLib.Application.P19
public import NonLocalLib.Kernel.BoundedRecovery
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# P19 · Bounded displacement classes and the Griffith limit

We work at a fixed common L∞ bound R in the topology inherited from
vector L². Inputs from the spatial theory are kept separate from the
recovery, compactness-in-time and sublevel arguments.
-/

@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory NonLocalLib.Kernel
open scoped ENNReal

namespace NonLocalLib.Application.P19Recovery

open NonLocalLib.Application.P19 (Space uniformEnergy)

variable {d : ℕ} {D : Set (Space d)} {R : ℝ}

/-- A closed constraint can specify the prescribed exterior displacement. -/
def bounded (S : Set (P19.Field D)) (R : ℝ) : Set (P19.Field D) :=
  {u | u ∈ S ∧ ∀ᵐ x ∂volume.restrict D, ‖u x‖ ≤ R}

theorem bounded_closed {S : Set (P19.Field D)} (hS : IsClosed S) (R : ℝ) :
    IsClosed (bounded S R) := by
  refine IsSeqClosed.isClosed fun u x hu hx => ?_
  refine ⟨hS.mem_of_tendsto hx (Eventually.of_forall fun n => (hu n).1), ?_⟩
  obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  filter_upwards [hφ, ae_all_iff.mpr (fun n => (hu n).2)] with y hy hb
  exact le_of_tendsto hy.norm (Eventually.of_forall fun n => hb (φ n))

variable {S B : Set (P19.Field D)} {P : ℕ → P19.Field D → ℝ≥0∞} {G : P19.Field D → ℝ≥0∞}

/-- B represents the spatial SBD class. The lower theorem requires
both (6.12) bounds, with the displacement bound enforced by the domain. -/
structure Spatial (S : Set (P19.Field D)) (R : ℝ) (B : Set (P19.Field D))
    (P : ℕ → P19.Field D → ℝ≥0∞) (G : P19.Field D → ℝ≥0∞) : Prop where
  upper : ∀ x ∈ bounded S R, x ∈ B → ∀ n, P n x ≤ G x
  lower : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (z : ℕ → P19.Field D) (x : P19.Field D),
    (∀ i, z i ∈ bounded S R) → Tendsto z atTop (𝓝 x) →
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n, P (φ n) (z n) ≤ C) →
    x ∈ B ∧ G x ≤ liminf (fun n => P (φ n) (z n)) atTop

open scoped Classical in
def energy (B : Set (P19.Field D)) (G : P19.Field D → ℝ≥0∞) (u : P19.Field D) : ℝ≥0∞ :=
  if u ∈ B then G u else ⊤

theorem Spatial.lowerOn (h : Spatial S R B P G) :
    Gamma.BoundedLower (fun n (x : bounded S R) => P n x) (fun x => energy B G x) := by
  intro φ hφ z x hz hc
  obtain ⟨hx, hl⟩ := h.lower φ hφ (fun n => z n) x (fun n => (z n).property)
    (continuous_subtypeVal.continuousAt.tendsto.comp hz) hc
  change energy B G x ≤ liminf (fun n => P (φ n) (z n)) atTop
  rw [energy, ite_eq_left hx]
  exact hl

theorem Spatial.upperOn (h : Spatial S R B P G) (x : bounded S R) :
    energy B G x < ⊤ → ∀ n, P n x ≤ energy B G x := by
  intro _ n
  by_cases hx : (x : P19.Field D) ∈ B
  · rw [energy, ite_eq_left hx]
    exact h.upper x x.property hx n
  · rw [energy, ite_eq_right hx]
    exact le_top

-- claim: P19-t6-5@1
/-- Theorem 6.5, (6.33)–(6.34), PDF pp. 24–25. For a fixed
bounded SBD displacement, deduce convergence from the upper
comparison of Theorem 2.1 and the bounded-sequence spatial theorem
6.4. This treats infinite energy as well. The comparison and the
identification of the Griffith functional by slicing are inputs. -/
theorem fixedField (h : Spatial S R B P G) {x : P19.Field D} (hx : x ∈ bounded S R) (hb : x ∈ B) :
    Tendsto (fun n => P n x) atTop (𝓝 (G x)) := by
  have ht := h.lowerOn.pointwise h.upperOn ⟨x, hx⟩
  simpa only [energy, ite_eq_left hb] using ht

#print axioms fixedField

-- claim: P19-t7-1@1
/-- Theorem 7.1, (7.1)–(7.3), PDF pp. 42–43. Prove sequential
Γ-convergence in vector L² on each fixed common L∞ ball with the
state constraint. Extract a bounded-energy subsequence if a general
lower bound were violated, recover by constant states even off SBD,
and prove closedness of limiting sublevels. Theorems 2.1 and 6.4
supply the spatial inputs. The common L∞ bound is explicit here.
Arbitrary sequences with no such bound are outside this proof. -/
theorem fractureGamma (h : Spatial S R B P G) :
    Gamma.Limit (fun n (x : bounded S R) => P n x) (fun x => energy B G x) ∧
      (∀ x : bounded S R, Tendsto (fun n => P n x) atTop (𝓝 (energy B G x))) ∧
      LowerSemicontinuous (fun x : bounded S R => energy B G x) :=
  ⟨h.lowerOn.limit h.upperOn, h.lowerOn.pointwise h.upperOn, h.lowerOn.lsc h.upperOn⟩

#print axioms fractureGamma

-- claim: P19-t5-2@1
/-- Theorem 5.2, (5.6) and (6.31)–(6.32), PDF pp. 17 and 24.
Derive the common energy bound from the mechanical equation and
initial comparison. Pass the common essential bound and closed
constraint to the L² limit, and apply the spatial lower theorem
at every time to deduce SBD membership and a uniform bound for G.
The SBD class B and the Griffith functional G are parameters.
The spatial slicing theorem and its material constants remain inputs. -/
theorem boundedFracture {ρ T L : ℝ} {b : ℝ → P19.Field D} {η : Set ℝ}
    {W : η → P19.Field D → ℝ} {u v a g : η → ℝ → P19.Field D} {u₀ v₀ : P19.Field D}
    (hρ : 0 < ρ) (hb : ContinuousOn b (Icc 0 T))
    (hm : ∀ ε, Trajectory.Motion ρ T b (W ε) (u ε) (v ε) (a ε) (g ε))
    (hu : ∀ ε, u ε 0 = u₀) (hv : ∀ ε, v ε 0 = v₀) (hlefm : ∀ ε, W ε u₀ ≤ L)
    (r : ℕ → η) (hS : IsClosed S) (hs : ∀ n, ∀ t ∈ Icc 0 T, u (r n) t ∈ bounded S R)
    (h : Spatial S R B (fun n x => ENNReal.ofReal (W (r n) x)) G)
    (x : ℝ → P19.Field D) (hx : ∀ t ∈ Icc 0 T, Tendsto (fun n => u (r n) t) atTop (𝓝 (x t))) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 T,
      x t ∈ bounded S R ∧ x t ∈ B ∧ G (x t) ≤ ENNReal.ofReal M := by
  obtain ⟨M, hM, he⟩ := uniformEnergy hρ hb hm hu hv hlefm
  refine ⟨M, hM, ?_⟩
  intro t ht
  have hz : ∀ n, ENNReal.ofReal (W (r n) (u (r n) t)) ≤ ENNReal.ofReal M :=
    fun n => ENNReal.ofReal_le_ofReal
      ((le_add_of_nonneg_right (mul_nonneg (half_pos hρ).le (sq_nonneg _))).trans (he _ t ht))
  obtain ⟨hB, hl⟩ := h.lower id strictMono_id _ _ (fun n => hs n t ht) (hx t ht)
    ⟨_, ENNReal.ofReal_lt_top, hz⟩
  refine ⟨(bounded_closed hS R).mem_of_tendsto (hx t ht)
    (Eventually.of_forall fun n => hs n t ht), hB, hl.trans ?_⟩
  simpa only [liminf_const] using! (liminf_le_liminf (Eventually.of_forall (f := atTop) hz))

#print axioms boundedFracture

end NonLocalLib.Application.P19Recovery
