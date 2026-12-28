module

public import NonLocalLib.Application.H5PathPairs
public import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Zero-age and zero-residual restarts

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1708–1711.
DOI 10.1214/13-AOP905.
The restarts are expectations of the actual two evaluations of (2.3).
Borel dependence of the canonical law on the starting point is from p. 1701.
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

def start (L : Family X) (b : Bool) : Restart X :=
  fun s t f x => ∫ p, Function.uncurry f (pair b t p) ∂L (x,s)

def fresh (L : Family X) (b : Bool) : Origin X := fun t => start L b 0 t

theorem Canonical.measurable_start (h : Canonical A L) (hm : Measurable L)
    (hf : Measurable (Function.uncurry f)) (b : Bool) :
    Measurable (fun z : (X × ℝ) × ℝ => start L b z.1.2 z.2 f z.1.1) := by
  let k : Kernel ((X × ℝ) × ℝ) (Path X) := ⟨fun z => L z.1,hm.comp measurable_fst⟩
  have : IsMarkovKernel k := ⟨fun z => (h.laws z.1).prob⟩
  have hg : Measurable (fun z : ((X × ℝ) × ℝ) × Path X =>
      Function.uncurry f (pair b z.1.2 z.2)) :=
    hf.comp ((pair_meas b).comp (measurable_fst.snd.prodMk measurable_snd))
  exact (hg.stronglyMeasurable.integral_kernel_prod_right' (κ:=k)).measurable

theorem Canonical.measurable_fresh (h : Canonical A L) (hm : Measurable L)
    (hf : Measurable (Function.uncurry f)) (b : Bool) :
    Measurable (fun z : X × ℝ => fresh L b z.2 f z.1) :=
  (h.measurable_start hm hf b).comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

omit [ProperSpace X] [BorelSpace X] in
theorem Canonical.bound (h : Canonical A L) (hb : ∀ z, |Function.uncurry f z| ≤ C)
    (b : Bool) (s t : ℝ) (x : X) : |start L b s t f x| ≤ C := by
  have := (h.laws (x,s)).prob
  rw [start,← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const
    (μ:=L (x,s)) (f:=fun p => Function.uncurry f (pair b t p)) (C:=C)
    (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; apply hb)

theorem Canonical.reduce (h : Canonical A L) (hA : Additive A)
    (hf : Measurable (Function.uncurry f)) (b : Bool) (s t : ℝ) (x : X) :
    start L b s t f x = fresh L b (t-s) f x := by
  unfold fresh start
  rw [h.translated hA,integral_map (f:=fun p => Function.uncurry f (pair b t p))
    (shift_meas s).aemeasurable (hf.comp (pair_at _ _)).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [h.regular (x,0)] with p hp
  rw [hp.shift_pair]

#print axioms Canonical.reduce

end NonLocalLib.Application.H5Path
