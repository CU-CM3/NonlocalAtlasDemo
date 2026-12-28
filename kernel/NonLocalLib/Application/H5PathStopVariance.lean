module

public import NonLocalLib.Application.H5PathStrong
public import NonLocalLib.Application.H5PathFluctuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Second moment at an arbitrary stopping time

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1715–1717.
DOI 10.1214/13-AOP905.
Apply the established post-stop law with a mixed test. Only the
initial sample and the value after a fixed delay are observed.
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

theorem FixedTests.square [IsFiniteMeasure P] (h : FixedTests F A P)
    (hc : Canonical A L) (hL : Measurable L) (hu : Usual F P)
    (ha : Adapted F) (hr : ∀ᵐ p ∂P, Regular p)
    (hs : Stopping F U) (g : Phase X) (b : ℝ≥0) :
    (∫ p, (g (look U b p) - g (look U 0 p))^2 ∂P) =
      ∫ p, squareStep A g b (look U 0 p) ∂P := by
  let test : Path X × Path X → ℝ :=
    fun y => (g (y.2 b) - g (sample false (U y.1) y.1))^2
  have ht := hu.time_meas hs
  have hm : Measurable[stopped F U hs] (fun p => sample false (U p) p) :=
    fun _ hd => ⟨((sample_meas false).comp (ht.prodMk measurable_id)) hd,
      hu.sampled ha hr hs ht hd⟩
  have h₁ := @measurable_fst (Path X) (Path X) (stopped F U hs) Subtype.instMeasurableSpace
  have h₂ := @measurable_snd (Path X) (Path X) (stopped F U hs) Subtype.instMeasurableSpace
  have hm' : @Measurable _ _ ((stopped F U hs).prod Subtype.instMeasurableSpace) _ test :=
    (((map_continuous g).measurable.comp ((slot_meas b).comp h₂)).sub
      ((map_continuous g).measurable.comp (hm.comp h₁))).pow_const _
  have he := h.strong hc hL hu ha hr U hs (stopped F U hs) (fun _ h => h.1)
    (fun _ h => h.2) univ MeasurableSet.univ test hm'
    ⟨_,fun _ => (Real.norm_eq_abs _).symm.le.trans (square_bound g _ _)⟩
  rw [Measure.restrict_univ] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hr] with p hp
    simp only [test,look,add_zero,future]
  apply integral_congr_ae
  filter_upwards [hr] with p hp
  simp only [test,look,add_zero,hp.after,hc.square]

#print axioms FixedTests.square

end NonLocalLib.Application.H5Path
