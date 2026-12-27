module

public import NonLocalLib.Application.P10StateTimeTransfer
public import NonLocalLib.Kernel.SecondOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase space for heterogeneous motion
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {V U Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {V' U' Z' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup U'] [NormedSpace ℝ U'] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']

variable {R : Bridge U V Z} {T : Bridge U' V' Z'} {D : Pairing R T}
  {δ : Measure ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

open NonLocalLib.Kernel.LinearEvolution NonLocalLib.Kernel.SecondOrder

def double (A : U →L[ℝ] V) : U × U →L[ℝ] V × V :=
  (A.comp (ContinuousLinearMap.fst ℝ U U)).prod (A.comp (ContinuousLinearMap.snd ℝ U U))

def Bridge.phase (R : Bridge U V Z) : Bridge (U × U) (V × V) (Z × Z) where
  sample n := double (R.sample n)
  embed := double R.embed
  contract n := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul,Prod.norm_def]
    exact max_le ((R.le n v.1).trans (norm_fst_le v)) ((R.le n v.2).trans (norm_snd_le v))
  dense := R.dense.prodMap R.dense
  limit u := by
    simp only [Prod.norm_def]
    exact (R.limit u.1).max (R.limit u.2)

theorem HasLift.phase (h : HasLift T) : HasLift T.phase := by
  obtain ⟨l,hl⟩ := h
  exact ⟨double l,fun n v => Prod.ext (hl n v.1) (hl n v.2)⟩

/-- The two test coordinates are in the opposite order, so that the
transpose of the block system is again a block system. -/
def cross (B : V →L[ℝ] V' →L[ℝ] ℝ) : V × V →L[ℝ] V' × V' →L[ℝ] ℝ :=
  (((B.comp (ContinuousLinearMap.fst ℝ V V)).flip).comp (ContinuousLinearMap.snd ℝ V' V')).flip +
  (((B.comp (ContinuousLinearMap.snd ℝ V V)).flip).comp (ContinuousLinearMap.fst ℝ V' V')).flip

theorem cross_eq (B : V →L[ℝ] V' →L[ℝ] ℝ) (v : V × V) (w : V' × V') :
    cross B v w = B v.1 w.2 + B v.2 w.1 := rfl

def Pairing.phase (D : Pairing R T) : Pairing R.phase T.phase where
  bulk := cross D.bulk
  limit := cross D.limit
  onSamples u z := (D.onSamples u.1 z.2).add (D.onSamples u.2 z.1)

def Consistent.phase (A : Consistent R) : Consistent R.phase where
  micro n := block (A.micro n)
  regular := block A.regular
  uniform := by
    obtain ⟨c,hc⟩ := A.uniform
    exact ⟨max 1 c,fun n => block_norm (hc n)⟩
  strong u := by
    have h₁ : Tendsto (fun n => R.sample n u.2 - R.sample n u.2) atTop (𝓝 0) := by simp
    exact h₁.prodMk_nhds (A.strong u.1)

theorem Consistent.effective_phase [CompleteSpace Z] (A : Consistent R) :
    A.phase.effective = block A.effective := by
  symm
  apply A.phase.effective_unique
  intro v
  exact Prod.ext rfl (A.compatible v.1)

def Entry.phase (A : Entry D) : Entry D.phase where
  direct := A.direct.phase
  dual := A.dual.phase
  adjoint n v z := by
    change D.bulk v.2 z.2 + D.bulk (A.direct.micro n v.1) z.1 =
      D.bulk v.1 (A.dual.micro n z.1) + D.bulk v.2 z.2
    rw [A.adjoint,add_comm]

theorem Tests.phase {x y : ℕ → V} {u v : Z} (hx : Tests D x u) (hy : Tests D y v) :
    Tests D.phase (fun n => (x n,y n)) (u,v) := fun z => (hx z.2).add (hy z.1)

theorem Tests.position {x : ℕ → V × V} {u : Z × Z} (h : Tests D.phase x u) :
    Tests D (fun n => (x n).1) u.1 := by
  intro z
  have ht := h (0,z)
  change Tendsto (fun n => D.bulk (x n).1 (T.sample n z) + D.bulk (x n).2 (T.sample n 0))
    atTop (𝓝 (D.limit u.1 z + D.limit u.2 0)) at ht
  simpa only [map_zero,add_zero] using ht

end NonLocalLib.Application.P10.Periodic.State
