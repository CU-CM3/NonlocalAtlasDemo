module

public import NonLocalLib.Kernel.SliceTraces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Intrinsic jump set and the essential derivative away from the atoms -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {t : ℝ}

variable (R : Derivative D u)

open scoped Classical

/-- Points with distinct left and right essential limits, defined without a derivative. -/
def jumps (D : Set ℝ) (u : ℝ → ℝ) := {t ∈ D | ∃ l r : ℝ,
    Tendsto u (leftSide t) (𝓝 l) ∧ Tendsto u (rightSide t) (𝓝 r) ∧ l ≠ r}

theorem Derivative.jumps_eq (hD : IsOpen D) (hu : IntegrableOn u D) :
    jumps D u = ↑R.J := by
  ext x
  have := leftSide_ne x
  have := rightSide_ne x
  constructor
  · rintro ⟨hx,l,r,hl,hr,hn⟩
    obtain ⟨y,hy,hz⟩ := R.traces hD hu hx
    apply R.nonzero.mp
    intro h
    rw [h,add_zero] at hz
    exact hn ((tendsto_nhds_unique hl hy).trans (tendsto_nhds_unique hz hr))
  · intro hx
    have hm := (R.atoms x hx).1
    obtain ⟨y,hy,hz⟩ := R.traces hD hu hm
    exact ⟨hm,y,y+R.size x,hy,hz,fun he => R.nonzero.mpr hx (by linarith)⟩

def EssentialDerivAt (u : ℝ → ℝ) (y x : ℝ) :=
  Tendsto (slope u x) (𝓝[≠] x ⊓ ae (volume : Measure ℝ)) (𝓝 y)

variable {R}

theorem Near.slope (H : Near R t A B) (hu : IntegrableOn u D) (ht : t ∉ R.J) :
    ∀ᵐ x ∂volume.restrict (Ioo A B), EssentialDerivAt u (R.g x) x := by
  obtain ⟨c,hc⟩ := H.representation hu
  have hk : ∀ᵐ x ∂volume.restrict (Ioo A B), u x = primitive R.g A x + c := by
    simpa only [Derivative.size,ht,ite_false,stepAt_value,ite_self,add_zero] using hc
  filter_upwards [ae_restrict_mem measurableSet_Ioo,hk,H.density] with x hx he hd
  have hr := hasDerivAt_iff_tendsto_slope.mp (hd.add_const c)
  refine (hr.mono_left inf_le_left).congr' ?_
  have hq := local_ae (v := fun x => primitive R.g A x+c) (F := 𝓝[≠] x)
    nhdsWithin_le_nhds hx hk
  filter_upwards [hq] with y hy
  simp only [slope_def_field,he,hy]

#print axioms Derivative.jumps_eq
#print axioms Near.slope
end NonLocalLib.Kernel.SliceLimit
