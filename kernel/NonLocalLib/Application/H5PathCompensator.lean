module

public import NonLocalLib.Application.H5PathSingleJump
public import NonLocalLib.Application.H5PathTailLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Selecting one mark in the compensation formula

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1705–1706 and 1718–1719.
DOI 10.1214/13-AOP905.
Work against predictable indicators. For a bounded mark test with
at most one nonzero summand, (2.10)–(2.11) reduce to a signed
integral against the raw kernel.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {c t s r a v : ℝ} {x : X}
    {z : X × ℝ} {u w : ℝ≥0}

variable {P Q : Measure (Path X)} {A : Action (Phase X)} {L : Family X}
    {I : Finset ℝ≥0} {D : ℝ≥0 → Set (X × ℝ)}

variable {p : Path X} {q : ℝ}

abbrev JumpLaw (X : Type*) [MeasurableSpace X] := X × ℝ → Measure (X × ℝ)
abbrev Probe (X : Type*) := (X × ℝ) × (X × ℝ) → ℝ
abbrev Indicator (X : Type*) [TopologicalSpace X] := Set (Path X × ℝ≥0)

def charge (Z : Indicator X) (g : Probe X) (p : Path X) (u : ℝ≥0) : ℝ := by
  classical
  exact if 0 < u ∧ (p,u) ∈ Z ∧ increment u p ≠ 0 then
    g (sample true u p,increment u p) else 0

def spend (Z : Indicator X) (K : JumpLaw X) (g : Probe X) (p : Path X) (u : ℝ≥0) : ℝ := by
  classical
  exact if (p,u) ∈ Z then
    ∫ q, g (sample true u p,q) ∂K (sample true u p) else 0

def Compensates (P : Measure (Path X)) (du : Measure ℝ≥0)
    (K : JumpLaw X) (Z : Indicator X) : Prop :=
  ∀ g : Probe X, Measurable g → (∃ C, ∀ z, |g z| ≤ C) →
    (∀ᵐ p ∂P, ∃ v, ∀ u, u ≠ v → charge Z g p u = 0) →
      (∫ p, ∑' u, charge Z g p u ∂P) = ∫ p, ∫ u, spend Z K g p u ∂du ∂P

def gated (t : ℝ) (g : Probe X) : Probe X := by
  classical
  exact fun z => if selected t z.1 z.2 then g z else 0

open Classical
variable {Z : Indicator X} {g : Probe X} {C : ℝ}
    {K : JumpLaw X} {du : Measure ℝ≥0}

omit [ProperSpace X] [NormedAddCommGroup X] [BorelSpace X] in
theorem gated_meas (t : ℝ) (hg : Measurable g) : Measurable (gated t g) := by
  classical
  apply Measurable.ite _ hg measurable_const
  exact (measurableSet_lt measurable_fst.snd measurable_const).inter
    (measurableSet_le measurable_const (measurable_fst.snd.add measurable_snd.snd))

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup X] in
theorem gated_bound (t : ℝ) (hc : 0 ≤ C) (hg : ∀ z, |g z| ≤ C) :
    ∀ z, |gated t g z| ≤ C := by
  intro z
  rw [gated]
  split
  · exact hg z
  simpa using hc

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.elsewhere (hp : Regular p) (Z : Indicator X) (g : Probe X)
    (h : u ≠ epoch t p) : charge Z (gated t g) p u = 0 := by
  classical
  rw [charge]
  split
  · rw [gated,ite_eq_right fun hs => h ((hp.selected_iff _).mp hs).1]
  rfl

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.jump_sum (hp : Regular p) (Z : Indicator X) (g : Probe X)
    (ht : (p 0).2 ≤ t) :
    (∑' u, charge Z (gated t g) p u) =
      if (p,epoch t p) ∈ Z ∧ (tip true t p).2 < t then
        g (tip true t p,increment (epoch t p) p) else 0 := by
  classical
  rw [tsum_eq_single (epoch t p) (fun _ => hp.elsewhere _ _)]
  split
  · next he =>
      have hj : increment (epoch t p) p ≠ 0 := by
        intro hj
        have h' : p (epoch t p) = tip true t p := sub_eq_zero.mp hj
        exact he.2.not_ge (h' ▸ hp.reaches t)
      rw [charge,ite_eq_left ⟨hp.beyond ht he.2,he.1,hj⟩,gated,
        ite_eq_left ((hp.selected_iff _).mpr ⟨rfl,he.2⟩)]
      rfl
  next he =>
    rw [charge]
    split
    · next hn =>
        rw [gated,ite_eq_right fun hs => he ⟨hn.2.1,((hp.selected_iff _).mp hs).2⟩]
    rfl

end NonLocalLib.Application.H5Path
