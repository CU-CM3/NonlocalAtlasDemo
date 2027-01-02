module

public import NonLocalLib.Kernel.ProfileProjection
public import NonLocalLib.Kernel.SquareLoad
public import NonLocalLib.Kernel.ProfileGenerator
public import NonLocalLib.Kernel.ProfileDiagonal
public import NonLocalLib.Kernel.ProfileThreshold
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The essential size of the projected row load at a spectral threshold
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ProfileFlow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Semigroup Jump.Square Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {k : Jump.Rate X} {d : X → ℝ} {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

variable {q : Lp ℝ 2 μ} {u : ℝ → Lp ℝ 2 μ} {b : ℝ}

variable {f : X → ℝ} {t ε B : ℝ}

def covers (μ : Measure X) (f : X → ℝ) : Set ℝ :=
  {c | 0 ≤ c ∧ ∀ᵐ x ∂μ, |f x| ≤ c}

/-- Used for functions with an essential bound. -/
def height (μ : Measure X) (f : X → ℝ) := sInf (covers μ f)

def levels (μ : Measure X) (d f : X → ℝ) : Set ℝ :=
  {c | 0 ≤ c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ x ∂μ, d x ≤ δ → |f x| ≤ c}

/-- Essential height on shrinking sublevel sets, zero for an empty tail. -/
def edge (μ : Measure X) (d f : X → ℝ) := sInf (levels μ d f)

theorem height_le (hb : B ∈ covers μ f) : height μ f ≤ B :=
  csInf_le ⟨0,fun _ h => h.1⟩ hb

theorem edge_le (hb : B ∈ levels μ d f) : edge μ d f ≤ B :=
  csInf_le ⟨0,fun _ h => h.1⟩ hb

theorem edge_nonneg (hb : B ∈ covers μ f) (d : X → ℝ) : 0 ≤ edge μ d f :=
  le_csInf ⟨B,hb.1,1,one_pos,hb.2.mono fun _ hx _ => hx⟩ (fun _ h => h.1)

theorem below_edge (ht : 0 < t) (he : 0 ≤ ε) (hl : ∀ᵐ x ∂μ, 0 ≤ d x)
    (hf : ∀ᵐ x ∂μ, f x = d x*q x)
    (hr : ∀ᵐ x ∂μ, |u t x - (1 - exp (-d x*t))*q x| ≤ ε*t)
    (hB : B ∈ covers μ (⇑(u t))) :
    edge μ d f ≤ B/t + ε := by
  have hb : 0 ≤ B := hB.1
  let L := B/t + ε
  have hn : 0 ≤ L := add_nonneg (div_nonneg hb ht.le) he
  have hlim : Tendsto (fun δ : ℝ => L*(1+δ*t)) (𝓝[>] 0) (𝓝 L) := by
    have hc : Continuous (fun δ : ℝ => L*(1+δ*t)) := by fun_prop
    simpa using (hc.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hp : 0 < δ := hδ
  apply edge_le
  refine ⟨by positivity,δ,hp,?_⟩
  filter_upwards [hr,hB.2,hl,hf] with x hx hy hz hv
  intro h
  have h₁ : |(1-exp (-d x*t))*q x| ≤ t*L := by
    have hi := abs_sub_le ((1-exp (-d x*t))*q x) (u t x) 0
    rw [sub_zero,sub_zero,abs_sub_comm] at hi
    refine hi.trans ((add_le_add hx hy).trans_eq ?_)
    unfold L
    field_simp
    ring
  rw [hv,← mul_le_mul_iff_right₀ ht,← mul_assoc]
  exact (cut_point hz ht.le).2.2.trans
    (mul_le_mul h₁ (by gcongr) (by positivity) (by positivity))

end NonLocalLib.Kernel.ProfileFlow
