module

public import NonLocalLib.Application.H5PathRestart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Testing jointly on the stopped past and the future

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1715–1717.
DOI 10.1214/13-AOP905.
The projection to the observed sigma field need not be injective.
A rectangle argument lifts all post-stop marginal identities to
bounded measurable functions of both variables at once.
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

variable {Y : Type*} [mY : MeasurableSpace Y] {r : Path X → Y}
    {q : Path X → Path X} {κ : Kernel (Path X) (Path X)}

omit [ProperSpace X] [BorelSpace X] in
theorem product_law [IsFiniteMeasure P] [IsMarkovKernel κ]
    (hr : Measurable r) (hq : Measurable q)
    (he : ∀ D, MeasurableSet D → (P.restrict (r ⁻¹' D)).map q =
      mixed (P.restrict (r ⁻¹' D)) κ) :
    P.map (fun p => (r p,q p)) =
      (P ⊗ₘ κ).map (fun pq => (r pq.1,pq.2)) := by
  apply Measure.ext_prod
  intro D E hD hE
  have hm : Measurable (fun pq : Path X × Path X => (r pq.1,pq.2)) :=
    (hr.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply (hr.prodMk hq) (hD.prod hE),
    Measure.map_apply hm (hD.prod hE)]
  change P ((r ⁻¹' D) ∩ (q ⁻¹' E)) = (P ⊗ₘ κ) ((r ⁻¹' D) ×ˢ E)
  rw [Measure.compProd_apply_prod (hr hD) hE,inter_comm,
    ← Measure.restrict_apply (hq hE),← Measure.map_apply hq hE,
    he D hD,Kernel.comp_apply' _ _ _ hE,Kernel.const_apply]

omit [ProperSpace X] [BorelSpace X] in
theorem product_test [IsFiniteMeasure P] [IsMarkovKernel κ]
    (hr : Measurable r) (hq : Measurable q)
    (he : ∀ D, MeasurableSet D → (P.restrict (r ⁻¹' D)).map q =
      mixed (P.restrict (r ⁻¹' D)) κ)
    {g : Y × Path X → ℝ} (hg : Measurable g) (hb : ∀ z, |g z| ≤ C) :
    (∫ p, g (r p,q p) ∂P) = ∫ p, ∫ w, g (r p,w) ∂κ p ∂P := by
  have hm : Measurable (fun pq : Path X × Path X => (r pq.1,pq.2)) :=
    (hr.comp measurable_fst).prodMk measurable_snd
  have hi : Integrable (fun pq => g (r pq.1,pq.2)) (P ⊗ₘ κ) :=
    (integrable_const C).mono' (hg.comp hm).aestronglyMeasurable
      (Eventually.of_forall fun _ => (Real.norm_eq_abs _).le.trans (hb _))
  rw [← integral_map (hr.prodMk hq).aemeasurable hg.aestronglyMeasurable,
    product_law hr hq he,integral_map hm.aemeasurable hg.aestronglyMeasurable,
    Measure.integral_compProd hi]

#print axioms product_test

end NonLocalLib.Application.H5Path
