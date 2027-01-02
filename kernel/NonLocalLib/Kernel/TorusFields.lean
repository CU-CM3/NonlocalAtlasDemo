module

public import NonLocalLib.Kernel.PhaseConstants
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Periodic Sobolev functions on a probability torus

All first derivatives here are distributional derivatives specified by
their Fourier coefficients. A function is represented by its L² class.
The gradient in the phase equation is the vector of these derivatives.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.TorusFields

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel.ConservedPhase
open UnitAddTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Space (d : ℕ) := UnitAddTorus (Fin d)

abbrev prob (d : ℕ) := (volume : Measure (Space d))

instance probability (d : ℕ) : IsProbabilityMeasure (prob d) := by
  unfold prob
  infer_instance

abbrev Field (d : ℕ) := H (prob d)
abbrev Vector (d : ℕ) := PiLp 2 (fun _ : Fin d => Field d)
abbrev Mode (d : ℕ) := Fin d → ℤ

variable {d : ℕ}

def complexify (d : ℕ) : Field d →L[ℝ] Lp ℂ 2 (prob d) :=
  Complex.ofRealCLM.compLpL 2 (prob d)

theorem complexify_ae (u : Field d) :
    ⇑(complexify d u) =ᵐ[prob d] fun x => (u x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL u

def coef (u : Field d) (n : Mode d) : ℂ := mFourierBasis.repr (complexify d u) n

theorem coef_sub (u v : Field d) (n : Mode d) :
    coef (u-v) n = coef u n - coef v n := by
  unfold coef
  rw [map_sub,map_sub]
  rfl

theorem coef_zero (n : Mode d) : coef (0 : Field d) n = 0 := by
  unfold coef
  rw [map_zero,map_zero]
  rfl

theorem coef_const (c : ℝ) (n : Mode d) :
    coef (Const (prob d) c) n = if n = 0 then (c : ℂ) else 0 := by
  have he : complexify d (Const (prob d) c) =
      (c : ℂ) • mFourierBasis (0 : Mode d) := by
    apply Lp.ext
    rw [coe_mFourierBasis]
    filter_upwards [complexify_ae (Const (prob d) c),const_ae (prob d) c,
      Lp.coeFn_smul (c : ℂ) (mFourierLp 2 (0 : Mode d)),coeFn_mFourierLp 2 (0 : Mode d)]
      with x hx hc hs hp
    rw [hx,hc,hs,Pi.smul_apply,hp,mFourier_zero]
    simp
  unfold coef
  rw [he,map_smul,HilbertBasis.repr_self]
  by_cases hn : n = 0
  · simp [hn]
  simp [hn,lp.single_apply]

theorem coef_injective {u v : Field d} (h : ∀ n, coef u n = coef v n) : u = v := by
  have hu : complexify d u = complexify d v := by
    apply mFourierBasis.repr.injective
    exact lp.ext (funext h)
  apply Lp.ext
  filter_upwards [complexify_ae u,complexify_ae v] with x hx hy
  rw [hu,hy] at hx
  exact Complex.ofReal_injective hx.symm

def symbol (i : Fin d) (n : Mode d) : ℂ := 2 * Real.pi * Complex.I * (n i : ℂ)

def grad (d : ℕ) : Grad (prob d) (Vector d) where
  test u p := ∀ i n, coef (p i) n = symbol i n * coef u n
  sub := by
    intro u v p q hp hq i n
    change coef (p i-q i) n = _
    rw [coef_sub,hp,hq,coef_sub,mul_sub]

theorem grad_const (c : ℝ) : (grad d).test (Const (prob d) c) 0 := by
  intro i n
  change coef (0 : Field d) n = _
  rw [coef_zero,coef_const]
  by_cases h : n = 0 <;> simp [h,symbol]

theorem grad_unique {u : Field d} {p q : Vector d}
    (hp : (grad d).test u p) (hq : (grad d).test u q) : p = q := by
  ext i : 1
  exact coef_injective fun n => (hp i n).trans (hq i n).symm

end NonLocalLib.Kernel.TorusFields
