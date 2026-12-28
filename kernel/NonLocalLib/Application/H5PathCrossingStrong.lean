module

public import NonLocalLib.Application.H5PathRenewalOperator

/-!
# H5 · First-passage strong Markov formula

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702, 1708–1709
and 1715–1717. DOI 10.1214/13-AOP905.
Transfer conditional expectations and announced limits using equality of
the whole paths on a common event. The value assigned by readTime to infinity
is never used in the conclusion on the finite event.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {A : Action (Phase X)} {L : Family X} {J : X × ℝ → Flow X}
    {p : Path X} {z : X × ℝ}

variable {d C : ℝ} {g : X × ℝ≥0 → ℝ} {T : Path X → ℝ} {U : Extended X}

omit [ProperSpace X] [BorelSpace X] in
theorem FullData.crossing_test (h : FullData A L J) (z : X × ℝ)
    (g : X × ℝ≥0 → ℝ) (T : Path X → ℝ) (d : ℝ) :
    ((fun p => g (crossing (T p + d) p)) ∘ rawMap (L z)) =ᵐ[(L z).completion]
      (outcome g d T ∘ rawMap (L z)) := by
  change (fun p => g (crossing (T p+d) p)) =ᵐ[L z] outcome g d T
  exact (h.regular z).mono fun _ hp => congrArg g (hp.crossing_eq _)

theorem FullData.crossing_strong (h : FullData A L J) (ht : Time (observed h z) T)
    (hd : 0 ≤ d) (hg : Measurable g) (hb : ∀ y, |g y| ≤ C) :
    (L z).completion[(fun p => g (crossing (T p+d) p)) ∘ rawMap (L z) | fieldAt h z T ht]
      =ᵐ[(L z).completion] (fun p => renewalQ L (T p) (T p+d) g
        (crossing (T p) p)) ∘ rawMap (L z) := by
  refine (condExp_congr_ae (h.crossing_test z g T d)).trans ?_
  refine (h.raw.positive_strong ht hd hg hb).trans ?_
  rw [h.renewal_eq]
  change (fun p => transition L (T p) (T p+d) g (leading (T p) p)) =ᵐ[L z]
    fun p => transition L (T p) (T p+d) g (crossing (T p) p)
  exact (h.regular z).mono fun p hp => congrArg (transition L (T p) (T p+d) g)
    (hp.crossing_eq _).symm

theorem FullData.crossing_extended (h : FullData A L J)
    (hu : CutTime (observed h z) U) (hd : 0 ≤ d)
    (hg : Measurable g) (hb : ∀ y, |g y| ≤ C) :
    ∀ᵐ p ∂(L z).completion, U (rawMap (L z) p) ≠ ⊤ →
      (L z).completion[(fun p => g (crossing (readTime U p+d) p)) ∘ rawMap (L z) |
        extendedInfo (L z) (observed h z) U hu] p =
      renewalQ L (readTime U (rawMap (L z) p)) (readTime U (rawMap (L z) p)+d) g
        (crossing (readTime U (rawMap (L z) p)) (rawMap (L z) p)) := by
  have hr : ∀ᵐ p ∂(L z).completion, Regular (rawMap (L z) p) := h.regular z
  have he := condExp_congr_ae (m:=extendedInfo (L z) (observed h z) U hu)
    (h.crossing_test z g (readTime U) d)
  filter_upwards [hr,he,h.extended_strong hu hd hg hb] with p hp hc hs hf
  rw [hc,hs hf,h.renewal_eq,hp.crossing_eq]

theorem FullData.crossing_limit (h : FullData A L J)
    (hu : CutTime (observed h z) U) (S : ℕ → Extended X)
    (hs : ∀ n, CutTime (observed h z) (S n))
    (hw : ∀ᵐ p ∂L z, Monotone (fun n => S n p) ∧
      IsLUB (range (fun n => S n p)) (U p)) :
    ∀ᵐ p ∂L z, U p ≠ ⊤ →
      Tendsto (fun n => crossing (readTime (S n) p) p) atTop
        (𝓝 (crossing (readTime U p) p)) := by
  filter_upwards [h.regular z,(h.all_times hu).2 S hs hw] with p hp he hf
  simp only [hp.crossing_eq]
  exact he hf

#print axioms FullData.crossing_strong
#print axioms FullData.crossing_extended

end NonLocalLib.Application.H5Path
