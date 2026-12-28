module

public import NonLocalLib.Application.H5PathCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Càdlàg paths of the leading pair

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1702–1704 and 1709.
DOI 10.1214/13-AOP905.
The inverse clock is continuous and increasing. At a left-hand
approach the inverse can be locally constant or strictly below its
limit. The two possibilities produce the requisite left limits.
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


variable {J : X × ℝ → Flow X}

def LeadingRegular (p : Path X) : Prop :=
  (∀ t, 0 ≤ (pair false t p).2) ∧
  (∀ t, Tendsto (fun s => pair false s p) (𝓝[>] t) (𝓝 (pair false t p))) ∧
  ∀ t, ∃ z, Tendsto (fun s => pair false s p) (𝓝[<] t) (𝓝 z)

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.leading_paths (hp : Regular p) : LeadingRegular p := by
  refine ⟨hp.residual_nonneg,?_,?_⟩
  · intro t
    have h₁ : Tendsto (fun s => epoch s p) (𝓝[>] t) (𝓝[≥] (epoch t p)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hp.toClock.continuous.continuousWithinAt,
          (Filter.eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ h => hp.mono (le_of_lt h)⟩
    have h₂ : ContinuousWithinAt p (Ici (epoch t p)) (epoch t p) :=
      continuousWithinAt_Ioi_iff_Ici.mp (hp.right _)
    have ht := h₂.tendsto.comp h₁
    simp only [pair,tip,hp.after,Bool.false_eq_true,ite_false]
    exact ht.fst_nhds.prodMk_nhds
      (ht.snd_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds))
  intro t
  have he : ∃ y, Tendsto (fun s => p (epoch s p)) (𝓝[<] t) (𝓝 y) := by
    by_cases hc : ∃ s, s < t ∧ epoch s p = epoch t p
    · obtain ⟨s,hs,he⟩ := hc
      refine ⟨p (epoch t p),tendsto_const_nhds.congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs),self_mem_nhdsWithin]
        with a ha ha'
      rw [le_antisymm (hp.mono (le_of_lt ha')) (he.ge.trans (hp.mono (le_of_lt ha)))]
    have hlt (s : ℝ) (hs : s < t) : epoch s p < epoch t p :=
      (hp.mono hs.le).lt_of_ne (fun he => hc ⟨s,hs,he⟩)
    have hpos : 0 < epoch t p :=
      lt_of_le_of_lt zero_le (hlt (t-1) (sub_lt_self _ zero_lt_one))
    have hu : Tendsto (fun s => epoch s p) (𝓝[<] t) (𝓝[<] (epoch t p)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hp.toClock.continuous.continuousWithinAt,(Filter.eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ h => hlt _ h⟩
    exact ⟨_,(hp.before hpos).comp hu⟩
  obtain ⟨y,hy⟩ := he
  refine ⟨(y.1,y.2-t),?_⟩
  simp only [pair,tip,hp.after,Bool.false_eq_true,ite_false]
  exact hy.fst_nhds.prodMk_nhds (hy.snd_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds))

#print axioms Regular.leading_paths

end NonLocalLib.Application.H5Path
