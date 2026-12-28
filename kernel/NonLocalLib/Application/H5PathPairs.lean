module

public import NonLocalLib.Application.H5PathClockTest
public import NonLocalLib.Application.H5PathUniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Leading and lagging positions on the canonical space

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1702–1704 and 1711.
DOI 10.1214/13-AOP905.
On regular paths the two values are respectively the post-crossing
and the pre-crossing state, as in (2.3), (2.7) and (2.8).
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

def tip (b : Bool) (t : ℝ) (p : Path X) := sample b (epoch t p) p

def pair (b : Bool) (t : ℝ) (p : Path X) : X × ℝ :=
  ((tip b t p).1,if b then t-(tip b t p).2 else (tip b t p).2-t)

theorem tip_meas (b : Bool) :
    Measurable (fun z : ℝ × Path X => tip b z.1 z.2) :=
  (sample_meas b).comp (epoch_meas.prodMk measurable_snd)

theorem pair_meas (b : Bool) :
    Measurable (fun z : ℝ × Path X => pair b z.1 z.2) := by
  cases b
  · exact (tip_meas _).fst.prodMk ((tip_meas _).snd.sub measurable_fst)
  exact (tip_meas _).fst.prodMk (measurable_fst.sub (tip_meas _).snd)

theorem pair_at (b : Bool) (t : ℝ) : Measurable (pair (X:=X) b t) :=
  (pair_meas b).comp (measurable_const.prodMk measurable_id)

variable {p : Path X}

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.shift_pair (h : Regular p) (b : Bool) (c t : ℝ) :
    pair b t (shift c p) = pair b (t-c) p := by
  simp only [pair,tip,shifted_epoch,h.translate_sample,move]
  congr 1
  cases b <;> simp <;> linarith

structure Canonical (A : Action (Phase X)) (L : Family X) : Prop where
  laws : ∀ z, Governs A z (L z)
  regular : ∀ z, ∀ᵐ p ∂L z, Regular p

def Additive (A : Action (Phase X)) := ∀ c, A.Intertwines (translate c)

theorem Canonical.translated (h : Canonical A L) (hA : Additive A) (x : X) (c : ℝ) :
    L (x,c) = (L (x,0)).map (shift c) := by
  have hm := (h.laws (x,0)).moved (hA c)
  rw [show move c (x,0) = (x,c) by simp [move]] at hm
  exact (h.laws _).unique hm

theorem Canonical.joint_law (h : Canonical A L) (hA : Additive A) (x : X) (c t : ℝ) :
    (L (x,c)).map (fun p => (pair true t p,pair false t p)) =
      (L (x,0)).map (fun p => (pair true (t-c) p,pair false (t-c) p)) := by
  rw [h.translated hA,Measure.map_map ((pair_at _ _).prodMk (pair_at _ _)) (shift_meas c)]
  apply Measure.map_congr
  filter_upwards [h.regular (x,0)] with p hp
  exact Prod.ext (hp.shift_pair _ _ _) (hp.shift_pair _ _ _)

#print axioms Canonical.joint_law

end NonLocalLib.Application.H5Path
