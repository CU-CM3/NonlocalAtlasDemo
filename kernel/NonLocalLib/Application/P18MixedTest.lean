module

public import NonLocalLib.Application.P18Fracture
public import NonLocalLib.Application.P18P19TestBound
public import NonLocalLib.Kernel.PairedLimit

@[expose] public section
noncomputable section

open NonLocalLib.Application.P18P19.BondFlow NonLocalLib.Kernel.Trajectory
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.P18.Antiplane

variable {D : Set Plane} {ρ T C B μ : ℝ} {b u ψ dψ d₂ψ : ℝ → Field D} {x₀ w₀ : Field D}
    {x w : ℕ → ℝ → Field D} {p : Profile}

-- claim: P18-t3-4@1
/-- (3.10) in displacement form. The test may vary jointly in space and time.
From the microscopic equations and a uniform energy bound, derive the force
domination and integrate twice in time. The spatial pairing limit (4.40) and
a quadratic strain bound for the test family are separate inputs. -/
theorem mixedTest (hD : MeasurableSet D) (k : ℕ → Radial) (hρ : 0 < ρ) (hT : 0 ≤ T)
    (l : ConcaveLaw p) (hb : ContinuousOn b (Icc 0 T))
    (sol : ∀ n, Classical ρ T b (gradient hD (k n) p) x₀ w₀ (x n) (w n))
    (he : ∀ n, ∀ r ∈ Icc 0 T, total ρ (potential (k n) p) (x n) (w n) r ≤ C)
    (hx : ∀ r ∈ Icc 0 T, Tendsto (fun n => x n r) atTop (𝓝 (u r)))
    (hd : ContinuousOn d₂ψ (Icc 0 T))
    (hf : ∀ r ∈ Icc 0 T, HasDerivWithinAt ψ (dψ r) (Icc 0 T) r)
    (hg : ∀ r ∈ Icc 0 T, HasDerivWithinAt dψ (d₂ψ r) (Icc 0 T) r)
    (e₀ : ψ 0 = 0) (e₁ : ψ T = 0) (j₀ : dψ 0 = 0) (j₁ : dψ T = 0)
    (test : ∀ n, ∀ t ∈ Icc 0 T, ‖(bonds (k n)).operator hD D (ψ t)‖^2 ≤ B)
    (G : ℝ → ℝ)
    (lim : ∀ᵐ r ∂time T, Tendsto (fun n => ∫ z,
        p.d ((bonds (k n)).strain (x n r) z) * (bonds (k n)).strain (ψ r) z
          ∂(bonds (k n)).measure D) atTop (𝓝 (2*μ * G r))) :
    ρ * (∫ t in Icc 0 T, ⟪u t,d₂ψ t⟫) + 2*μ * (∫ t in Icc 0 T, G t) =
      ∫ t in Icc 0 T, ⟪b t,ψ t⟫ := by
  have hm := fun n => motion hD hρ (sol n)
  apply pairedLimit (M := C + p.M * B) hρ hT hb hm (fun n => (sol n).2.2.2.2)
    he (fun n => (sol n).1) hx hd hf hg e₀ e₁ j₀ j₁
  · intro n s h
    have bound : potential (k n) p (x n s) ≤ C :=
      (le_add_of_nonneg_right (mul_nonneg (half_pos hρ).le (sq_nonneg _))).trans (he n s h)
    have e := l.force ((bonds (k n)).operator hD D) (x n s) (ψ s)
    rw [(bonds (k n)).energy hD D] at e
    exact e.trans (add_le_add bound (mul_le_mul_of_nonneg_left (test n s h) p.pos))
  · simpa only [pairing] using lim

#print axioms mixedTest
end NonLocalLib.Application.P18.Antiplane
