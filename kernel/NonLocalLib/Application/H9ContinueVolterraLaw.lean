module

public import NonLocalLib.Application.H9ContinueVolterraPulse
public import NonLocalLib.Application.H9ContinueVolterraIntFubini
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Closure of the inhomogeneous Volterra identity
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology MeasureTheory
open NonLocalLib.Kernel.SectorIntegral

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r t q a C : ℝ} {z d : ℂ} {cfl : Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

variable {M : Submodule ℂ (E × E)} {p T y s : ℝ}

/-- Zero-initial-data evolution at a fixed positive time. The two integrability
fields ensure that the displayed fractional integrals are actual Bochner integrals. -/
structure PulseLaw (M : Submodule ℂ (E × E)) (α t : ℝ) (u f : ℝ → E) : Prop where
  trajectory : IntegrableOn (fun s => gammaWeight α s • u (t-s)) (Ioo 0 t)
  source : IntegrableOn (fun s => gammaWeight α s • f (t-s)) (Ioo 0 t)
  equation : graph M (fracI α u t) (u t - fracI α f t)

variable {u v f g D : ℝ → E}

theorem frac_add (hu : IntegrableOn (fun s => gammaWeight α s • u (t-s)) (Ioo 0 t))
    (hv : IntegrableOn (fun s => gammaWeight α s • v (t-s)) (Ioo 0 t)) :
    fracI α (fun r => u r+v r) t = fracI α u t+fracI α v t := by
  simp only [fracI,smul_add,integral_add hu hv]

theorem PulseLaw.add (hu : PulseLaw M α t u f) (hv : PulseLaw M α t v g) :
    PulseLaw M α t (fun r => u r+v r) (fun r => f r+g r) := by
  constructor
  · simp only [smul_add]
    exact hu.trajectory.add hv.trajectory
  · simp only [smul_add]
    exact hu.source.add hv.source
  · rw [frac_add hu.trajectory hv.trajectory,frac_add hu.source hv.source,
      add_sub_add_comm]
    exact hu.equation.add hv.equation

theorem PulseLaw.zero (M : Submodule ℂ (E × E)) (α t : ℝ) :
    PulseLaw M α t (fun _ => 0) (fun _ => 0) := by
  constructor
  · simp
  · simp
  · simpa [fracI] using graph.zero M

theorem PulseLaw.sum {U F : ℕ → ℝ → E} (n : ℕ)
    (h : ∀ i : ℕ, PulseLaw M α t (U i) (F i)) :
    PulseLaw M α t (fun r => ∑ i ∈ range n, U i r) (fun r => ∑ i ∈ range n, F i r) := by
  induction n with
  | zero => simpa using PulseLaw.zero M α t
  | succ n ih => simpa only [sum_range_succ] using ih.add (h n)

theorem PulseLaw.congr (hu : PulseLaw M α t u f)
    (hv : ∀ r ∈ Ioc 0 t, u r = v r) (hg : ∀ r ∈ Ioc 0 t, f r = g r) (ht : 0 < t) :
    PulseLaw M α t v g := by
  have hs {s : ℝ} (hs : s ∈ Ioo 0 t) : t-s ∈ Ioc 0 t :=
    ⟨sub_pos.mpr hs.2,sub_le_self _ hs.1.le⟩
  have hf : EqOn (fun s => gammaWeight α s • f (t-s))
      (fun s => gammaWeight α s • g (t-s)) (Ioo 0 t) :=
    fun _ h => congrArg _ (hg _ (hs h))
  have he : EqOn (fun s => gammaWeight α s • u (t-s))
      (fun s => gammaWeight α s • v (t-s)) (Ioo 0 t) :=
    fun _ h => congrArg _ (hv _ (hs h))
  refine ⟨hu.trajectory.congr_fun he measurableSet_Ioo,
    hu.source.congr_fun hf measurableSet_Ioo,?_⟩
  rw [fracI,fracI,← setIntegral_congr_fun measurableSet_Ioo he,← setIntegral_congr_fun
    measurableSet_Ioo hf,← hv t ⟨ht,le_rfl⟩]
  exact hu.equation

#print axioms PulseLaw.congr

end NonLocalLib.Application.H9Continue
