module

public import NonLocalLib.Kernel.Contact
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Upper and lower exponential barriers

The hypotheses on the pressure enter only at a hypothetical first
contact. The barrier slope and the time comparison are proved here.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Barrier
open Contact Set Real

variable {X : Type*} [TopologicalSpace X] {K : Set X} {u : X → ℝ → ℝ}
    {F : X → ℝ} {C T ε : ℝ}

def wave (F : X → ℝ) (C : ℝ) (x : X) (t : ℝ) := F x * exp (C*t)
def excess (F : X → ℝ) (C ε : ℝ) (u : X → ℝ → ℝ) (x : X) (t : ℝ) :=
  wave (fun y => F y+ε) C x t - u x t
def margin (u : X → ℝ → ℝ) (F : X → ℝ) (C : ℝ) (x : X) (t : ℝ) :=
  u x t - wave F (-C) x t

theorem continuous (hF : Continuous F) (C : ℝ) :
    Continuous (Function.uncurry (wave F C)) :=
  (hF.comp continuous_fst).mul (continuous_const.mul continuous_snd).rexp

omit [TopologicalSpace X] in
theorem speed (F : X → ℝ) (C : ℝ) (x : X) (t : ℝ) :
    HasDerivAt (wave F C x) (C * wave F C x t) t := by
  have h := (((hasDerivAt_id' t).const_mul C).exp).const_mul (F x)
  rw [mul_one] at h
  unfold wave
  rw [show C * (F x * exp (C*t)) = F x * (exp (C*t) * C) by ring]
  exact h

theorem upper (hk : IsCompact K) (hc : Continuous (Function.uncurry u))
    (hF : Continuous F) (initial : ∀ x ∈ K, u x 0 ≤ F x)
    (test : ∀ ε : ℝ, 0 < ε → ∀ x ∈ K, ∀ t ∈ Ioc 0 T, At K (excess F C ε u) x t →
      ∃ d : ℝ, HasDerivAt (u x) d t ∧ d < C * u x t) :
    ∀ x ∈ K, ∀ t ∈ Icc 0 T, u x t ≤ wave F C x t := by
  have strictBound (ε : ℝ) (hε : 0 < ε) :
      ∀ x ∈ K, ∀ t ∈ Icc 0 T, 0 < excess F C ε u x t := by
    apply Contact.strict (F := excess F C ε u) hk ((continuous
      (F := fun x => F x + ε) (hF.add continuous_const) C).sub hc)
    · intro x hx
      simp only [excess,wave,mul_zero,exp_zero,mul_one]
      linarith only [initial x hx,hε]
    · intro x hx t ht h
      obtain ⟨d,hd,hle⟩ := test ε hε x hx t ht h
      refine ⟨_,(speed (fun y => F y+ε) C x t).sub hd,?_⟩
      have eq : wave (fun y => F y+ε) C x t = u x t := sub_eq_zero.mp h.1
      exact sub_pos.mpr (by rw [eq]; exact hle)
  intro x hx t ht
  by_contra! h
  let b := exp (C*t)
  have hb : 0 < b := exp_pos _
  let e := (u x t - wave F C x t) / b
  have he : 0 < e := div_pos (sub_pos.mpr h) hb
  have heq : e * exp (C*t) = u x t - wave F C x t := div_mul_cancel₀ _ hb.ne'
  have h' := strictBound e he x hx t ht
  unfold excess wave at h'
  unfold wave at heq
  linarith only [h',heq]

theorem lower (hk : IsCompact K) (hc : Continuous (Function.uncurry u))
    (hF : Continuous F) (initial : ∀ x ∈ K, F x < u x 0)
    (test : ∀ x ∈ K, ∀ t ∈ Ioc 0 T, At K (margin u F C) x t →
      ∃ d : ℝ, HasDerivAt (u x) d t ∧ -C * u x t < d) :
    ∀ x ∈ K, ∀ t ∈ Icc 0 T, wave F (-C) x t < u x t := by
  have strictBound : ∀ x ∈ K, ∀ t ∈ Icc 0 T, 0 < margin u F C x t := by
    apply Contact.strict (F := margin u F C) hk (hc.sub (continuous hF (-C)))
    · intro x hx
      simpa [margin,wave] using initial x hx
    · intro x hx t ht h
      obtain ⟨d,hd,hle⟩ := test x hx t ht h
      refine ⟨_,hd.sub (speed F (-C) x t),?_⟩
      have eq : u x t = wave F (-C) x t := sub_eq_zero.mp h.1
      exact sub_pos.mpr (by rw [← eq]; exact hle)
  exact fun x hx t ht => sub_pos.mp (strictBound x hx t ht)

end NonLocalLib.Kernel.Barrier
