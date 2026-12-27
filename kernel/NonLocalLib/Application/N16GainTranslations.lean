module

public import NonLocalLib.Application.N16GainMultiply
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Real one-sided dyadic test functions with constrained support
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ComplexConjugate FourierTransform

variable {s σ r a b c t R A B C : ℝ} {j k m N : ℕ}

open scoped SchwartzMap ContDiff

variable {n : ℕ}
local notation "X" => C9.Space n
variable {x y z v ξ ζ : C9.Space n}


variable {U V F G : C9.Space n → ℂ} {Ω : Set (C9.Space n)}

variable {h g : C9.Space n → ℝ}
local notation "μ₂" => Measure.prod (volume : Measure (C9.Space n)) (volume : Measure (C9.Space n))

variable {κ : C9.Space n → ℂ}

variable {u w f φ ψ : C9.Space n → ℝ}
open E6Continue.Spectral

variable {K S T : Set (C9.Space n)}

def steps (σ : ℝ) (w : X → ℝ) : ℕ → X → X → ℝ
  | 0, v => w - tr v w
  | N+1, v => w - tr v w + factor (2*σ) • steps σ w N ((1/2:ℝ) • v)

theorem Basic.steps (hw : Basic w) (σ : ℝ) (N : ℕ) (v : X) : Basic (steps σ w N v) := by
  induction N generalizing v with
  | zero => exact hw.sub (hw.shift v)
  | succ N ih => exact (hw.sub (hw.shift v)).add ((ih _).scale _)

theorem hat_diff (hw : Basic w) (v x : X) :
    hat (w - tr v w) x = delta ⟪v,x⟫ * hat w x := by
  rw [hat_sub hw (hw.shift v), Pi.sub_apply,hat_shift,delta,sub_mul,one_mul]

theorem hat_steps (hw : Basic w) (σ : ℝ) (N : ℕ) (v : X) :
    hat (steps σ w N v) = trial σ v N (hat w) := by
  induction N generalizing v with
  | zero => exact funext (hat_diff hw v)
  | succ N ih =>
    ext1 x
    rw [steps,hat_add (hw.sub (hw.shift v)) ((hw.steps σ N _).scale _),Pi.add_apply,
      hat_diff hw,hat_scale,ih,trial,trial,D,D,real_inner_smul_left,wave]
    rw [show (1/2:ℝ)*⟪v,x⟫ = ⟪v,x⟫/2 by ring]
    ring

/-- Support is imposed on representatives, so translations can be used pointwise. -/
def Supported (K : Set X) (w : X → ℝ) := ∀ x ∉ K, w x = 0

theorem Supported.mul (hw : Supported K w) (g : X → ℝ) : Supported K (g*w) := by
  intro x hx
  simp [hw x hx]

def Inward (K : Set X) (w : X → ℝ) (v : X) :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → Supported K (tr (t • v) w)

theorem Inward.half (h : Inward K w v) : Inward K w ((1/2:ℝ) • v) := by
  intro t ht ht'
  rw [smul_smul]
  exact h _ (by positivity) (by linarith)

theorem Inward.steps (h : Inward K w v) (hw : Supported K w) (σ : ℝ) (N : ℕ) :
    Supported K (steps σ w N v) := by
  have h₁ : Supported K (tr v w) := by simpa using h 1 one_pos le_rfl
  induction N generalizing v with
  | zero =>
    intro x hx
    simp [steps,hw _ hx,h₁ _ hx]
  | succ N ih =>
    have hp := ih h.half (by simpa using h.half 1 one_pos le_rfl)
    intro x hx
    rw [steps, Pi.add_apply,Pi.sub_apply, Pi.smul_apply,hw _ hx,h₁ _ hx,hp _ hx]
    simp

def Fits (K S : Set X) : Prop :=
  ∃ D : Set X, IsOpen D ∧ D.Nonempty ∧
    ∀ v ∈ D, ‖v‖ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ y ∈ K, y ∈ S → y-t • v ∈ K

theorem fits_support (hw : Supported K u) (hg : Function.support g ⊆ S)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ y ∈ K, y ∈ S → y-t • v ∈ K) :
    Inward K (g*u) v := by
  intro t ht ht' x hx
  rw [tr,Pi.mul_apply]
  by_cases hu : x+t • v ∈ K
  · by_cases he : g (x+t • v) = 0
    · rw [he,zero_mul]
    exact (hx (by simpa using h t ht ht' _ hu (hg he))).elim
  rw [hw _ hu,mul_zero]

end NonLocalLib.Application.N16.Gain
