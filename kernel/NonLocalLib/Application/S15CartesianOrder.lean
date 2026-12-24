module

public import NonLocalLib.Application.S15CartesianConsistency
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# S15 · Second-order convergence to the nonlocal solution

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), 607–625.
https://doi.org/10.1093/imanum/dry011

This is a corrected full-support version of Theorem 3.8, p. 616.
The exterior samples of the smooth extension agree with the prescribed
data wherever a stencil coefficient is nonzero. The constrained sign
and complete interpolation rule are the same as for the inverse bound.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.S15.Cartesian
open MeasureTheory Set Filter Topology NonLocalLib.Kernel NonLocalLib.Kernel.SymmetricMoments
open PairedStencil DiscreteComparison

variable {d : ℕ} {h R M H A K B : ℝ} {ρ : ℝ → ℝ} {S : Finset (Site d)}
    {D : Set (Site d)} {u v f g : Site d → ℝ}

def ExactLoad (S : Finset (Site d)) (R : ℝ) (ρ : ℝ → ℝ) (u f : Site d → ℝ) : Prop :=
  ∀ x ∈ S, Tendsto (cutIntegral R ρ u x) (𝓝[>] 0) (𝓝 (-f x))

lemma nonlocal_bound [NeZero d] (P : Profile d R ρ) (hh : 0 < h) (hS : Inside S M)
    (hD : (S : Set (Site d)) ⊆ D) (hK : R+h ≤ K)
    (hu : SmoothAround D K u) (hb : FourthBound D K u B) (hB : 0 ≤ B)
    (hf : ExactLoad S R ρ u f) (hv : Scheme S R h ρ f u v) :
    ∀ x ∈ S, |v x - u x| ≤
      (d * (M+K)^2 + 1) * (2 * interpolationConstant d * B * h^2 * d) := by
  have hd := profile_data P hh hS (show M + (R+h) ≤ M + K by linarith)
  let G := lattice S (M+K) R h ρ
  have hkr : R ≤ K := by linarith
  have hi (x : Site d) (hx : x ∈ S) := consistency_integral P hu hb hB (hD hx) hkr hh
  have hr (x : Site d) (hx : x ∈ S) :
      G.apply v x - G.apply u x = ∫ y, residualIntegrand R h u x y ∂radial d R ρ := by
    have hf' : continuum R ρ u x = -f x :=
      tendsto_nhds_unique (smooth_principal_value P hu hb hB (hD hx) hkr) (hf x hx)
    unfold G
    rw [lattice_action P hh,lattice_action P hh,hv.1 x hx,← (hi x hx).2,hf']
    ring
  have hm (x : Site d) (hx : x ∈ S) :
      ∀ᵐ y ∂radial d R ρ, |residualIntegrand R h u x y| ≤
        2 * interpolationConstant d * B * h^2 * lengthSq y := by
    filter_upwards [radial_support (d := d) P.monotone P.horizon] with y hy
    exact weighted_error hu hb hB (hD hx) hK hh P.horizon hy
  have hp := interpolation_pos d
  have he := S15Stability.nonlocal_error hd v u (residualIntegrand R h u)
    h (2 * interpolationConstant d * B) (by positivity) hv.2 (fun x hx => (hi x hx).1) hr hm
  simpa only [lattice,Fintype.card_fin] using he

-- claim: S15-result-4@2
/-- Theorem 3.8 for the full-support operator (3.2), with the sign −L.
For each smooth nonlocal solution with a common fourth derivative bound
and matching exterior samples, the nodal maximum error is at most C h².
The constant is chosen before the horizon, mesh, radial profile and
solution. The exact equation uses the punctured integrals of (1.2). -/
theorem nonlocalSecondOrder [NeZero d] (hd : IsCompact D) (A H : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset (Site d), (S : Set (Site d)) ⊆ D →
      ∀ R h : ℝ, R ≤ A → 0 < h → h ≤ H → ∀ ρ : ℝ → ℝ, Profile d R ρ →
      ∀ u f g : Site d → ℝ, SmoothAround D (A+H) u → FourthBound D (A+H) u B →
        ExactLoad S R ρ u f → Matches S R h ρ u g →
        ∃! v, Scheme S R h ρ f g v ∧ ∀ x ∈ S, |v x - u x| ≤ C * h^2 := by
  obtain ⟨M,hM⟩ := hd.exists_bound_of_continuousOn (continuous_id.continuousOn)
  have hd' : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hp := interpolation_pos d
  let C := (d * (M + (A+H))^2 + 1) * (2 * interpolationConstant d * B * d)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro S hD R h hA hh hH ρ P u f g hu hb hf hg
  have hs : Inside S M := fun x hx => hM x (hD hx)
  obtain ⟨v,hv,_⟩ := solve_scheme P hh hs f u
  apply transfer_solution P hh hs hg hv
  intro x hx
  apply (nonlocal_bound P hh hs hD (add_le_add hA hH) hu hb hB.le hf hv x hx).trans_eq
  unfold C
  ring

-- claim: S15-result-4@2
/-- For a fixed horizon and a fixed smooth extension, compactness supplies
the derivative bound. No separate uniform derivative hypothesis is needed. -/
theorem fixedHorizonOrder [NeZero d] (hd : IsCompact D) (P : Profile d R ρ)
    (H : ℝ) (hu : SmoothAround D (R+H) u) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset (Site d), (S : Set (Site d)) ⊆ D →
      ∀ h : ℝ, 0 < h → h ≤ H → ∀ f g : Site d → ℝ,
        ExactLoad S R ρ u f → Matches S R h ρ u g →
        ∃! v, Scheme S R h ρ f g v ∧ ∀ x ∈ S, |v x - u x| ≤ C * h^2 := by
  obtain ⟨B,hB,hb⟩ := hu.fourth_bound hd
  obtain ⟨C,hC,h⟩ := nonlocalSecondOrder hd R H hB
  exact ⟨C,hC,fun S hD t ht hH f g => h S hD R t le_rfl ht hH ρ P u f g hu hb⟩

#print axioms nonlocalSecondOrder
#print axioms fixedHorizonOrder

end NonLocalLib.Application.S15.Cartesian
