module

public import NonLocalLib.Application.F5StationaryTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, composition of first variations

Write each cofactor pullback in the form v + t A(t,x,v). The
continuous remainder A composes without differentiating the inverse.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

def drift (A : ℝ → X → X → X) (t : ℝ) (x v : X) := v + t • A t x v

structure Realization (b : OrthonormalBasis (Fin n) ℝ X) (Ω K : Set X) (U : X → X) where
  map : ℝ → X → X
  A : ℝ → X → X → X
  cts : Continuous (fun p : ℝ × X => map p.1 p.2)
  rem : Continuous (fun p : ℝ × X × X => A p.1 p.2.1 p.2.2)
  base : ∀ x, map 0 x = x
  fixed : ∀ t x, x ∉ K → map t x = x
  away : ∀ t x v, x ∉ K → A t x v = 0
  scale : ∀ t x v (r : ℝ), A t x (r • v) = r • A t x v
  first : ∀ x v, A 0 x v = div b U x • v - fderiv ℝ U x v
  law : ∀ᶠ t in 𝓝 (0:ℝ), Transfer b Ω K (map t) (drift A t)

def trivial_motion (b : OrthonormalBasis (Fin n) ℝ X) (Ω K : Set X) :
    Realization b Ω K 0 where
  map := fun _ x => x
  A := fun _ _ _ => 0
  cts := continuous_snd
  rem := continuous_const
  base _ := rfl
  fixed _ _ _ := rfl
  away _ _ _ _ := rfl
  scale _ _ _ _ := by simp
  first _ _ := by simp [div]
  law := by
    filter_upwards with t
    have he : drift (fun _ _ _ => (0:X)) t = fun _ v => v := by
      funext x v
      simp [drift]
    rw [he]
    exact id_transfer b Ω K

variable {K : Set (Space n)}

theorem Realization.cont_map {Y : Type*} [TopologicalSpace Y] (h : Realization b Ω K U)
    {s : Y → ℝ} {x : Y → X} (hs : Continuous s) (hx : Continuous x) :
    Continuous (fun y => h.map (s y) (x y)) := h.cts.comp (hs.prodMk hx)

theorem Realization.cont_rem {Y : Type*} [TopologicalSpace Y] (h : Realization b Ω K U)
    {s : Y → ℝ} {x v : Y → X} (hs : Continuous s) (hx : Continuous x)
    (hv : Continuous v) : Continuous (fun y => h.A (s y) (x y) (v y)) :=
  h.rem.comp (hs.prodMk (hx.prodMk hv))

theorem Realization.cont_drift {Y : Type*} [TopologicalSpace Y] (h : Realization b Ω K U)
    {s : Y → ℝ} {x v : Y → X} (hs : Continuous s) (hx : Continuous x)
    (hv : Continuous v) : Continuous (fun y => drift h.A (s y) (x y) (v y)) :=
  hv.add (hs.smul (h.cont_rem hs hx hv))

theorem Realization.scaled (h : Realization b Ω K U) (t : ℝ) (x v : X) (r : ℝ) :
    drift h.A t x (r • v) = r • drift h.A t x v := by
  rw [drift,h.scale,drift,smul_add,smul_comm t r]

def Realization.append (h : Realization b Ω K U) (g : Realization b Ω K V)
    (hu : ContDiff ℝ 1 U) (hv : ContDiff ℝ 1 V) : Realization b Ω K (U+V) where
  map t x := g.map t (h.map t x)
  A t x v := g.A t (h.map t x) v + h.A t x (drift g.A t (h.map t x) v)
  cts := g.cont_map continuous_fst h.cts
  rem := by
    have hc : Continuous (fun p : ℝ × X × X => h.map p.1 p.2.1) :=
      h.cont_map continuous_fst continuous_snd.fst
    exact (g.cont_rem continuous_fst hc continuous_snd.snd).add
      (h.cont_rem continuous_fst continuous_snd.fst
        (g.cont_drift continuous_fst hc continuous_snd.snd))
  base x := by rw [h.base,g.base]
  fixed t x hx := by rw [h.fixed _ _ hx,g.fixed _ _ hx]
  away t x v hx := by rw [h.fixed _ _ hx,g.away _ _ _ hx,h.away _ _ _ hx,add_zero]
  scale t x v r := by rw [g.scale,g.scaled,h.scale,smul_add]
  first x v := by
    have hU := hu.differentiable one_ne_zero x
    have hV := hv.differentiable one_ne_zero x
    rw [h.base,g.first,drift,zero_smul,add_zero,h.first,div_sum b hU hV,fderiv_add hU hV,
      clm_add_action]
    module
  law := by
    filter_upwards [h.law,g.law] with t ht gt
    have he : drift (fun t x v => g.A t (h.map t x) v + h.A t x (drift g.A t (h.map t x) v)) t =
        fun x v => drift h.A t x (drift g.A t (h.map t x) v) := by
      funext x v
      simp only [drift,smul_add,add_assoc]
    rw [he]
    exact ht.comp gt

end NonLocalLib.Application.F5.ClassicalArea
