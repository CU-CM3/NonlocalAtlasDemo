module

public import NonLocalLib.Application.F5LimitAxis
public import NonLocalLib.Application.F5LimitSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A full exterior ball and quadratic contact at the moving maximum
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Passage
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
variable {u : Space n → ℝ}
variable {A : ℕ → Set (Space n)} {v : ℕ → Space n} {k : ℕ → ℕ}
variable {G : ℕ → Set (Space n)} {P Q Z : ℕ → Space n}

theorem bend_simplify (hr : 0 < r) (a : ℝ) : bend r (a*r^2) = a := by
  rw [bend,mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne')]

theorem Oriented.contact (h : Oriented E F e s D d j) (hB : 0 < B)
    (hp : Best E e α j x w B r q) (hr : 0 < r) (hd : ‖x‖+r < D)
    (hs : d < r/16) (hm : amplitude α j * (‖w‖+4*B*r) < 1/2)
    (ht : (2*amplitude α j*B)*r ≤ 1/8) (hx : dist q x < r/8) :
    ∃ u : X, Touch Fᶜ q u r ((2*amplitude α j*B)*r^2) := by
  obtain ⟨u,hu,hv⟩ := normalized_axis h.unit hB hm hx
  have close (z : X) (hz : ‖z‖ < r/4) (hz' : ⟪u,z⟫ < -(2*(2*amplitude α j*B))*‖z‖^2) :
      q+z ∈ Fᶜ := by
    intro hf
    exact (hv z hz').not_ge (h.support hB hp hr hd hs (by linarith) hx hz hf)
  refine ⟨u,hu,?_,?_,?_⟩
  · rw [edge_other,← h.same]
    exact hp.1.1
  · intro y hy
    obtain ⟨hl,hk⟩ := in_tangent hu hr ht hy
    simpa using close (y-q) hl hk
  · rw [bend_simplify hr]
    exact close

theorem Family.touches (h : Family s α A v k e u)
    (hg : ∀ᶠ j in atTop, Oriented (A j) (G j) (v j) s D (C*amplitude α (k j)) (k j))
    (hq : Tendsto Q atTop (𝓝 x))
    (hp : ∀ᶠ j in atTop, Best (A j) (v j) α (k j) x w B r (Q j))
    (hB : 0 < B) (hr : 0 < r) (hd : ‖x‖+r < D) :
    ∀ᶠ j in atTop, ∃ f : X, Touch (G j)ᶜ (Q j) f r ((2*amplitude α (k j)*B)*r^2) := by
  have h₁ := (h.small.const_mul C).eventually
    (eventually_lt_nhds (by linarith : C*0 < r/16))
  have h₂ := (h.small.mul_const (‖w‖+4*B*r)).eventually
    (eventually_lt_nhds (by simp : 0*(‖w‖+4*B*r) < 1/2))
  have h₃ := (((h.small.const_mul 2).mul_const B).mul_const r).eventually
    (eventually_lt_nhds (by norm_num : (2*0*B)*r < 1/8))
  filter_upwards [hg,hp,h₁,h₂,h₃,hq.eventually (ball_mem_nhds _ (by positivity : 0 < r/8))]
    with j hj hu h₁ h₂ h₃ hx
  exact hj.contact hB hu hr hd h₁ h₂ h₃.le hx

end NonLocalLib.Application.F5.Passage
