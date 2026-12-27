module

public import NonLocalLib.Application.P10StateMotion
public import NonLocalLib.Application.P10StateReconstruct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P10, Theorem 4.9. The general heterogeneous displacement limit
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {d : ℕ} {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {Ω : Set (V d)}

variable (D : Medium d Y) (S : Scales Ω Y)
local notation "μ" => Measure.restrict volume Ω

variable (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : p ≠ ∞) (hq : q ≠ ∞) [IsFiniteMeasure (Measure.restrict volume Ω)]

variable [NeZero d]
local notation "𝒟" => Pairing.vector (S.pairing volume ν hp hq) (Fin d)
local notation "Eₚ" => Fin d → Lp ℝ p (Measure.restrict volume Ω)
local notation "Zₚ" => Fin d → Lp ℝ p (Measure.prod (Measure.restrict volume Ω) ν)
local notation "Uₚ" => Fin d → Lp C(Y,ℝ) p (Measure.restrict volume Ω)

open NonLocalLib.Kernel.LinearEvolution NonLocalLib.Kernel.SecondOrder
local notation "ℛ" => Bridge.vector (S.bridge volume ν hp) (Fin d)

variable {t : ℝ}
local notation "τ" => Measure.restrict (volume : Measure ℝ) (Icc 0 t)


namespace Medium

/-- Integrated form of (4.1), with an arbitrary Lᵖ body force. -/
def microMotion (n : ℕ) (b : Lp (Eₚ) p τ) (x y : Eₚ) (w v : ℝ → Eₚ) :=
  let Q := (D.reciprocal S ν hp hq).direct.micro n
  Motion (Q.comp (D.physicalForce S ν hp hq n)) (Q.compLpL p τ b) x y w v

/-- Integrated form of the two-scale equation (4.3)–(4.4). -/
def cellMotion (b : Lp (Zₚ) p τ) (x y : Zₚ) (u v : ℝ → Zₚ) :=
  let Q := (D.reciprocal S ν hp hq).direct.effective
  Motion (Q.comp (D.limitForce S ν hp hq)) (Q.compLpL p τ b) x y u v

theorem microMotion.of_classical (n : ℕ) {b : Lp (Eₚ) p τ} {f : ℝ → Eₚ}
    {x y : Eₚ} {w v : ℝ → Eₚ} (hc : ContinuousOn f (Icc 0 t))
    (he : ⇑b =ᵐ[τ] f) (h : D.microscopic S ν hp hq n f x y t w v) :
    D.microMotion S ν hp hq n b x y w v := by
  let Q := (D.reciprocal S ν hp hq).direct.micro n
  exact motion_of_classical h (Q.continuous.comp_continuousOn hc)
    ((Q.coeFn_compLpL b).trans (he.mono fun _ hx => congrArg Q hx))

theorem cellMotion.classical (ht : 0 ≤ t) {b : Lp (Zₚ) p τ} {f : ℝ → Zₚ}
    {x y : Zₚ} {w v : ℝ → Zₚ} (hc : ContinuousOn f (Icc 0 t))
    (he : ⇑b =ᵐ[τ] f) (h : D.cellMotion S ν hp hq b x y w v) :
    D.effectiveMotion S ν hp hq f x y t w v := by
  let Q := (D.reciprocal S ν hp hq).direct.effective
  exact Motion.classical h ht (Q.continuous.comp_continuousOn hc)
    ((Q.coeFn_compLpL b).trans (he.mono fun _ hx => congrArg Q hx))

/-- Recover both initial values and the unnormalized momentum balance.
The density acts on the velocity increment. -/
theorem cellMotion.weighted {b : Lp (Zₚ) p τ} {x y : Zₚ} {w v : ℝ → Zₚ}
    (h : D.cellMotion S ν hp hq b x y w v) {s : ℝ} (hs : s ∈ Icc 0 t) :
    w s = x + primitive v s ∧ (D.inertia S ν hp hq).direct.effective (v s - y) =
      D.limitForce S ν hp hq (primitive w s) + primitive b s :=
  Motion.density _ _ _ (D.undo_density S ν hp hq) h hs

-- claim: P10-t4-9@1
/-- Theorem 4.9 on p. 1448. The three data have only the stated two-scale
limits. Use time-integrated equations for Lᵖ loads. The preceding lemmas
identify the usual classical equations for continuous representatives.
The two-scale force is the very same operator as in Theorem 4.4. -/
theorem motion_limit (ht : 0 < t) {x y : ℕ → Eₚ} {x₀ y₀ : Zₚ}
    (hx : Tests 𝒟 x x₀) (hy : Tests 𝒟 y y₀)
    {a : ℕ → Lp (Eₚ) p τ} {b : Lp (Zₚ) p τ} (hb : InTime 𝒟 q a b) :
    ∃ u v, D.cellMotion S ν hp hq b x₀ y₀ u v ∧
      (∀ u' v', D.cellMotion S ν hp hq b x₀ y₀ u' v' →
        EqOn u' u (Icc 0 t) ∧ EqOn v' v (Icc 0 t)) ∧
      ∀ w z : ℕ → ℝ → Eₚ, (∀ n, D.microMotion S ν hp hq n (a n) (x n) (y n) (w n) (z n)) →
        ∃ h : WeakPath 𝒟 t w u, InTime 𝒟 q (fun n => (path_mem (h.physical n) p).toLp _)
          ((path_mem h.limit p).toLp _) := by
  let Q := D.reciprocal S ν hp hq
  let F := D.forces S ν hp hq
  let L := Q.direct.effective.comp F.direct.effective
  obtain ⟨u,v,hu,hunique⟩ := motion_exists L (Q.direct.effective.compLpL p τ b) x₀ y₀ ht.le
  refine ⟨u,v,hu,hunique,?_⟩
  intro w z hw
  have hl := slow_tests S ν hq
  have h₁ := Q.time_transfer hq hl hb
  have hm : Motion (Q.after F).direct.effective (Q.direct.effective.compLpL p τ b) x₀ y₀ u v := by
    change Motion (Q.direct.comp F.direct).effective _ _ _ _ _
    rw [Q.direct.composition]
    exact hu
  have h := (Q.after F).motion_limit hl ht.le hx hy h₁ (v := z) (a := w) hw hm
  exact ⟨h,h.in_time p q⟩

#print axioms motion_limit
#print axioms cellMotion.weighted
#print axioms cellMotion.classical

end Medium

end NonLocalLib.Application.P10.Periodic.State
