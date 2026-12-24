module

public import NonLocalLib.Application.S15CartesianTaylor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# S15 · Joint convergence to the local Poisson solution

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), 607–625.
https://doi.org/10.1093/imanum/dry011

This is a corrected full-support version of Theorem 3.10, p. 617.
The exterior samples of the smooth extension agree with the prescribed
data wherever a stencil coefficient is nonzero. The constrained sign
and complete interpolation rule are the same as for the inverse bound.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.S15.Cartesian
open MeasureTheory Set NonLocalLib.Kernel NonLocalLib.Kernel.SymmetricMoments
open PairedStencil DiscreteComparison

variable {d : ℕ} {h R M H A K B : ℝ} {ρ : ℝ → ℝ} {S : Finset (Site d)}
    {D : Set (Site d)} {u v f g : Site d → ℝ}

/-- Exterior samples are needed only for nonzero quadrature weights. -/
def Matches (S : Finset (Site d)) (R h : ℝ) (ρ : ℝ → ℝ) (u g : Site d → ℝ) : Prop :=
  ∀ x ∈ S, ∀ p : Stencil d ⌈R/h⌉₊, coefficient R h ρ p ≠ 0 →
    x + offset h p ∉ S → g (x + offset h p) = u (x + offset h p)

def replaceOutside (S : Finset (Site d)) (v g : Site d → ℝ) (x : Site d) :=
  if x ∈ S then v x else g x

lemma replace_solution (P : Profile d R ρ) (hh : 0 < h) (hv : Scheme S R h ρ f u v)
    (hg : Matches S R h ρ u g) :
    Scheme S R h ρ f g (replaceOutside S v g) := by
  refine ⟨?_,fun x hx => ite_eq_right hx⟩
  intro x hx
  rw [← hv.1 x hx]
  simp only [interpolation_integral hh P.horizon (horizon_lower R hh)
    P.monotone P.nonnegative P.moment, discrete_forward P.horizon P.monotone P.nonnegative]
  congr 2
  apply Finset.sum_congr rfl
  intro p _
  by_cases hc : coefficient R h ρ p = 0
  · rw [coefficient_eq P.horizon P.monotone P.nonnegative] at hc
    simp [weights,hc]
  have he : replaceOutside S v g (x + offset h p) = v (x + offset h p) := by
    by_cases hp : x + offset h p ∈ S
    · exact ite_eq_left hp
    · rw [replaceOutside,ite_eq_right hp,hg x hx p hc hp,hv.2 _ hp]
  rw [he, replaceOutside,ite_eq_left hx]

lemma transfer_solution [NeZero d] (P : Profile d R ρ) (hh : 0 < h) (hS : Inside S M)
    (hg : Matches S R h ρ u g) (hv : Scheme S R h ρ f u v)
    (hV : ∀ x ∈ S, |v x - u x| ≤ B) :
    ∃! w, Scheme S R h ρ f g w ∧ ∀ x ∈ S, |w x - u x| ≤ B := by
  have he := replace_solution P hh hv hg
  refine ⟨replaceOutside S v g, ⟨he,?_⟩,?_⟩
  · intro x hx
    rw [replaceOutside,ite_eq_left hx]
    exact hV x hx
  · intro w hw
    exact (solve_scheme P hh hS f g).unique hw.1 he

lemma poisson_bound [NeZero d] (P : Profile d R ρ) (hh : 0 < h) (hS : Inside S M)
    (hD : (S : Set (Site d)) ⊆ D) (hK : R+h ≤ K)
    (hu : SmoothAround D K u) (hb : FourthBound D K u B) (hB : 0 ≤ B)
    (hf : ∀ x ∈ S, -laplacian u x = f x) (hv : Scheme S R h ρ f u v) :
    ∀ x ∈ S, |v x - u x| ≤
      (d * (M + K)^2 + 1) * (B * ((2 * d) * (R^2 + h^2)) * d) := by
  have hd := profile_data P hh hS (show M + (R+h) ≤ M + K by linarith)
  let poly (x : Site d) (p : Stencil d ⌈R/h⌉₊) := -directional 2 u x (offset h p)
  have hal (x : Site d) (hx : x ∈ S) : (lattice S (M+K) R h ρ).apply v x =
      ∑ p, (lattice S (M+K) R h ρ).weight p * poly x p := by
    rw [lattice_action P hh,hv.1 x hx,← hf x hx]
    exact (second_trace P hh u x).symm
  have hrem (x : Site d) (hx : x ∈ S) (p : Stencil d ⌈R/h⌉₊) :
      |poly x p - (2 * u x - u (x + offset h p) - u (x - offset h p))| ≤
        B * lengthSq (offset h p)^2 := by
    have hl := symmetric_remainder hu hb hB (hD hx) ((offset_bound hh P.horizon p).trans hK)
    convert hl using 2
    unfold poly increment
    ring
  have he := S15Stability.poisson_error hd v u poly h R B (2 * d) hB (by positivity)
    hv.2 (offset_square hh P.horizon) hal hrem
  simpa only [Fintype.card_fin,lattice] using he

-- claim: S15-result-5@2
/-- Theorem 3.10 for full (3.2) and the sign −L. The Poisson load uses
the trace of the actual Hessian. A fixed C⁴ extension on the outer
neighborhood supplies the prescribed exterior values, including zero
data when those samples vanish. The bound holds without a mesh ratio
condition and with a single constant for all normalized profiles. -/
theorem poissonLimit [NeZero d] (hd : IsCompact D) (A H : ℝ) (hu : SmoothAround D (A+H) u) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset (Site d), (S : Set (Site d)) ⊆ D →
      ∀ R h : ℝ, R ≤ A → 0 < h → h ≤ H → ∀ ρ : ℝ → ℝ, Profile d R ρ →
      ∀ f g : Site d → ℝ, (∀ x ∈ S, -laplacian u x = f x) → Matches S R h ρ u g →
        ∃! v, Scheme S R h ρ f g v ∧ ∀ x ∈ S, |v x - u x| ≤ C * (h^2 + R^2) := by
  obtain ⟨M,hM⟩ := hd.exists_bound_of_continuousOn (continuous_id.continuousOn)
  obtain ⟨B,hB,hb⟩ := hu.fourth_bound hd
  have hd' : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let C := (d * (M + (A+H))^2 + 1) * (B * (2 * d) * d)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro S hD R h hA hh hH ρ P f g hf hg
  have hs : Inside S M := fun x hx => hM x (hD hx)
  obtain ⟨v,hv,_⟩ := solve_scheme P hh hs f u
  apply transfer_solution P hh hs hg hv
  intro x hx
  apply (poisson_bound P hh hs hD (add_le_add hA hH) hu hb hB.le hf hv x hx).trans_eq
  unfold C
  ring

#print axioms transfer_solution
#print axioms poisson_bound
#print axioms poissonLimit

end NonLocalLib.Application.S15.Cartesian
