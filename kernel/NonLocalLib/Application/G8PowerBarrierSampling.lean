module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierAnnulus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · one sample for all rows and every allowed cap
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {o x y : Vec d} {r h β α p s : ℝ}

open Voids

variable {ι : Type*} {L : ι → Vec d} {i : ι} {g : ι → ℝ}
    {η : ℝ → ℝ} {γ f u : Vec d → ℝ} {R b B F D K δ : ℝ} {ζ : ℝ≥0∞}
    {n : ℕ} {z : ℕ → Vec d}

variable {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure (Debias.law f)] {Z : ℕ → X → Vec d}

omit [IsProbabilityMeasure (Debias.law f)] in
theorem finite_law (S : Sample P (Debias.law f) Z) (n : ℕ) :
    MeasurePreserving (fun ω => draws (fun j => Z j ω) n) P
      (G7Sampling.sample (Debias.law f) n) := by
  let Y := fun i : Fin n => Z i
  have hm (j : Fin n) : Measurable (Y j) := (S.laws j).measurable
  have hi : ProbabilityTheory.iIndepFun Y P := S.independent.precomp Fin.val_injective
  refine ⟨Measurable.of_eval hm,?_⟩
  have he := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (fun j => (hm j).aemeasurable)).mp hi
  refine he.trans ?_
  unfold G7Sampling.sample
  congr 1
  exact funext fun j => (S.laws j).map_eq

def Accurate (z : ℕ → Vec d) (n : ℕ) (P : Debias.Patch f (ball o (R/2)) b h)
    (hh : 0 < h) (hη : Radial η B) (j : Fin d) :=
  ∀ k : Fin n, z k ∈ ball o (R/2) →
    Debias.Unbiased (Debias.chart P hh hη j) (draws z n) k
      (Debias.size (profile hη j).mass B b) 1

theorem deviations (S : Sample P (Debias.law f) Z)
    (H : Debias.Patch f (ball o (R/2)) b h) (hh : 0 < h) (hh' : h ≤ 1)
    (hη : Radial η B) (j : Fin d) (hn : 0 < n) :
    P.real {ω | ¬ Accurate (fun k => Z k ω) n H hh hη j} ≤ Debias.miss n d h 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨E,hm,hp,he⟩ := Debias.event H hh hη j zero_lt_one (by simpa using hh') m
  let q := fun ω => draws (fun k => Z k ω) (m+1)
  have hq : MeasurePreserving q P (G7Sampling.sample (Debias.law f) (m+1)) := finite_law S _
  have hb : {ω | ¬ Accurate (fun k => Z k ω) (m+1) H hh hη j} ⊆ (q ⁻¹' E)ᶜ :=
    fun ω hω h => hω (he (q ω) h)
  apply (measureReal_mono hb (measure_ne_top _ _)).trans
  rw [measureReal_compl (hq.measurable hm),hq.measureReal_preimage hm.nullMeasurableSet]
  rw [show P.real univ = 1 by simp [Measure.real_def]]
  linarith

end NonLocalLib.Application.G8.PowerBarrier
