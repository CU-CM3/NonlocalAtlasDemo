module

public import NonLocalLib.Application.P10StateBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence, uniqueness and convergence of forced motions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace


section
open NonLocalLib.Kernel.LinearEvolution NonLocalLib.Kernel.SecondOrder
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {A : V →L[ℝ] V} {x : V} {t : ℝ} {b w : ℝ → V}

variable {y : V} {v : ℝ → V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
local notation "τ" => Measure.restrict (volume : Measure ℝ) (Icc 0 t)

variable {f : Lp V p (volume.restrict (Icc 0 t))}

theorem Motion.eq_evolve (h : Motion A f x y w v) (ht : 0 ≤ t) :
    EqOn (fun r => (w r,v r)) (evolve (block A) ((inject V).compLpL p τ f) (x,y)) (Icc 0 t) :=
  IntegralMotion.unique h ht ((Lp.memLp _).integrable (Fact.out : 1 ≤ p))

theorem motion_exists (A : V →L[ℝ] V) (f : Lp V p τ) (x y : V) (ht : 0 ≤ t) :
    ∃ w v, Motion A f x y w v ∧ ∀ w' v', Motion A f x y w' v' →
      EqOn w' w (Icc 0 t) ∧ EqOn v' v (Icc 0 t) := by
  let a := (inject V).compLpL p τ f
  let h := evolve (block A) a (x,y)
  refine ⟨fun r => (h r).1,fun r => (h r).2,?_,?_⟩
  · exact integral_motion (block A) ht ((Lp.memLp a).integrable (Fact.out : 1 ≤ p)) _
  · intro w v hw
    exact ⟨fun _ hs => congrArg Prod.fst (hw.eq_evolve ht hs),
      fun _ hs => congrArg Prod.snd (hw.eq_evolve ht hs)⟩

theorem Motion.density (Q P L : V →L[ℝ] V) (inv : ∀ z, P (Q z) = z)
    (h : Motion (Q.comp L) (Q.compLpL p τ f) x y w v)
    {s : ℝ} (hs : s ∈ Icc 0 t) :
    w s = x + primitive v s ∧ P (v s - y) = L (primitive w s) + primitive f s := by
  have hf : IntegrableOn (⇑f) (Icc 0 t) volume :=
    (Lp.memLp f).integrable (Fact.out : 1 ≤ p)
  refine ⟨(h.balances hs).1,?_⟩
  rw [(h.balances hs).2, primitive_congr (Q.coeFn_compLpL f) hs,
    show primitive (fun r => Q (f r)) s = Q (primitive f s) from map_primitive Q hf hs,
    ContinuousLinearMap.comp_apply, add_assoc, add_sub_cancel_left, map_add, inv, inv, add_comm]

end

variable {V U Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {V' U' Z' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup U'] [NormedSpace ℝ U'] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']

variable {R : Bridge U V Z} {T : Bridge U' V' Z'} {D : Pairing R T}
  {δ : Measure ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

open NonLocalLib.Kernel.LinearEvolution NonLocalLib.Kernel.SecondOrder
variable {t : ℝ}
local notation "τ" => Measure.restrict (volume : Measure ℝ) (Icc 0 t)

variable [CompleteSpace V] [CompleteSpace V'] [CompleteSpace Z] [CompleteSpace U']
    {a : ℕ → ℝ → V} {u : ℝ → Z}


/-- The convergence theorem for a general second-order consistent
system. No compactness of trajectories or convergence of derivatives
is included in the assumptions. -/
theorem Entry.motion_limit (A : Entry D) (hl : HasLift T) (ht : 0 ≤ t)
    {x y : ℕ → V} {z w : Z} (hx : Tests D x z) (hy : Tests D y w)
    {b : ℕ → Lp V p τ} {f : Lp Z p τ} (hb : InTime D q b f)
    {v : ℕ → ℝ → V} {r : ℝ → Z}
    (ha : ∀ n, Motion (A.direct.micro n) (b n) (x n) (y n) (a n) (v n))
    (hu : Motion A.direct.effective f z w u r) :
    WeakPath D t a u := by
  have h := evolve_limit A.phase hl.phase ht (hx.phase hy) hb.phase
  change WeakPath D.phase t (fun n => evolve (block (A.direct.micro n))
    ((inject V).compLpL p τ (b n)) (x n,y n))
    (evolve A.direct.phase.effective ((inject Z).compLpL p τ f) (z,w)) at h
  rw [Consistent.effective_phase] at h
  have hh : WeakPath D.phase t (fun n s => (a n s,v n s)) (fun s => (u s,r s)) :=
    h.same (fun n => (ha n).eq_evolve ht) (hu.eq_evolve ht)
  exact hh.position

end NonLocalLib.Application.P10.Periodic.State
