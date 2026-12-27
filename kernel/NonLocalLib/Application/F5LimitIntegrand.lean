module

public import NonLocalLib.Application.F5LimitPairLimit
public import NonLocalLib.Application.F5LimitKernel
public import NonLocalLib.Application.F5LimitLocalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost-everywhere convergence on each line of the fixed frame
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
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : H →ₗᵢ[ℝ] Space n} {u : Space n → ℝ}
variable {A : ℕ → Set (Space n)} {v : ℕ → Space n} {k : ℕ → ℕ}
variable {G : ℕ → Set (Space n)} {P Q Z : ℕ → Space n}

def layer (s t R : ℝ) (f : H → ℝ) (p y : H) (l : ℝ) :=
  (stepAt (f (p+y)-f p) l - stepAt (-(f (p-y)-f p)) l) *
    (Planar.weight s t y - Planar.weight s R y)

theorem layer_integral (s t R : ℝ) (f : H → ℝ) (p y : H) :
    (∫ l, layer s t R f p y l) =
      2*(Planar.second f p y*Planar.weight s t y - Planar.second f p y*Planar.weight s R y) := by
  unfold layer Planar.second
  rw [integral_mul_const,integral_step]
  ring

variable [FiniteDimensional ℝ H]

theorem Family.line (h : Family s α A v k e u) (m : Frame e L) {p : H}
    (hg : ∀ᶠ j in atTop, Oriented (A j) (G j) (v j) s D (C*amplitude α (k j)) (k j))
    (hq : Tendsto Q atTop (𝓝 (L p))) (hh : Tendsto (fun j => height (v j) α (k j) (Q j))
      atTop (𝓝 (u (L p))))
    (hd : ‖L p‖+R+1 < D) (ht : 0 < t) (hr : t < R) (y : H) :
    ∀ᵐ l : ℝ, Tendsto (fun j => samplePair L e (v j) (amplitude α (k j))
      s t R (G j) (Q j) y l) atTop (𝓝 (layer s t R (u ∘ L) p y l)) := by
  filter_upwards [single_ae (u (L p+L y)-u (L p)),single_ae (-(u (L p-L y)-u (L p)))]
    with l hl hneg
  let z := fun j => probe L e (v j) (amplitude α (k j)) y l
  have hk := m.shell_limit h.axes h.small s ht (ht.trans hr) y l
  by_cases hy : R ≤ ‖y‖
  · have eq : layer s t R (u ∘ L) p y l = 0 := by
      simp [layer,Planar.weight,hy,hr.le.trans hy]
    rw [eq]
    apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
    filter_upwards with j
    have hm := shell_out s hr.le (z j) (hy.trans (m.shorter _ _ _ _))
    exact (mul_eq_zero_of_right _ hm).symm
  have hv : ∀ᶠ j in atTop, ⟪v j,z j⟫ = amplitude α (k j)*l := by
    filter_upwards [(m.axial h.axes).eventually (eventually_gt_nhds zero_lt_one)] with j hj
    exact probe_inner hj _ _ _
  have off : ‖L p‖+‖L y‖+1 < D := by rw [L.norm_map y]; linarith
  have pa := h.symm_step hg hq hh (Z:=z) (m.probe_limit h.axes h.small y l)
    hv off (m.perp p) (m.perp y) hl hneg
  simp only [layer,Function.comp_apply,map_add,map_sub]
  have sb : Tendsto (fun j => FlatScale.symm (G j) (Q j) (z j)) atTop
      (𝓝 (stepAt (u (L p+L y)-u (L p)) l - stepAt (-(u (L p-L y)-u (L p))) l)) :=
    tendsto_const_nhds.congr' (pa.mono fun _ hm => hm.symm)
  exact sb.mul hk

end NonLocalLib.Application.F5.Passage
