module

public import NonLocalLib.Application.H5PathDelay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Path limits along increasing observation times

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1715–1717.
DOI 10.1214/13-AOP905.
For a càdlàg path the increasing sequence may eventually equal its
limit or approach strictly from the left. Both cases are retained.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {c t s r a v : ℝ} {x : X}
    {z : X × ℝ} {u w : ℝ≥0}

variable {P Q : Measure (Path X)} {A : Action (Phase X)} {L : Family X}
    {I : Finset ℝ≥0} {D : ℝ≥0 → Set (X × ℝ)}

variable {f : Payoff X} {C : ℝ}

variable {F : Flow X} {T : Path X → ℝ} {B : Set (Path X)}
    {p : Path X} {d : ℝ}


variable {U V : Path X → ℝ≥0} {b : ℝ≥0}

variable {W : ℕ → Path X → ℝ≥0}

def look (U : Path X → ℝ≥0) (b : ℝ≥0) (p : Path X) :=
  sample false (U p + b) p

def arriving (W : ℕ → Path X → ℝ≥0) (b : ℝ≥0) (p : Path X) :=
  limUnder atTop (fun n => look (W n) b p)

def Ascends (W : ℕ → Path X → ℝ≥0) (V : Path X → ℝ≥0) (p : Path X) :=
  Monotone (fun n => W n p) ∧ Tendsto (fun n => W n p) atTop (𝓝 (V p))

theorem look_meas (h : Measurable U) (b : ℝ≥0) : Measurable (look U b) :=
  (sample_meas false).comp ((h.add_const b).prodMk measurable_id)

theorem arriving_meas (h : ∀ n, Measurable (W n)) (b : ℝ≥0) :
    Measurable (arriving W b) :=
  (StronglyMeasurable.limUnder (l:=atTop) (f:=fun n => look (W n) b)
    (fun n => (look_meas (h n) b).stronglyMeasurable)).measurable

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.ascend (hp : Regular p) (hw : Ascends W V p) (b : ℝ≥0) :
    Tendsto (fun n => look (W n) b p) atTop (𝓝 (arriving W b p)) := by
  have hb (n : ℕ) : W n p ≤ V p :=
    ge_of_tendsto hw.2 ((eventually_ge_atTop n).mono fun _ hn => hw.1 hn)
  have h : ∃ y, Tendsto (fun n => look (W n) b p) atTop (𝓝 y) := by
    simp only [look,hp.after]
    by_cases he : ∃ n, W n p = V p
    · obtain ⟨n,hn⟩ := he
      refine ⟨p (V p+b),tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_ge_atTop n] with m hm
      rw [le_antisymm (hb m) (hn.ge.trans (hw.1 hm))]
    have ht (n : ℕ) : W n p + b < V p + b :=
      add_lt_add_left ((hb n).lt_of_ne fun h => he ⟨n,h⟩) _
    have hv : 0 < V p + b := lt_of_le_of_lt zero_le (ht 0)
    exact ⟨_,(hp.before hv).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hw.2.add_const b,Eventually.of_forall ht⟩)⟩
  obtain ⟨y,hy⟩ := h
  rw [arriving,hy.limUnder_eq]
  exact hy

#print axioms Regular.ascend

end NonLocalLib.Application.H5Path
