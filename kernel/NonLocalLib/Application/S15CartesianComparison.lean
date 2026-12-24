module

public import NonLocalLib.Application.S15CartesianPoisson
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# S15 · Comparison and the local limit on the full stencil

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), 607–625.
https://doi.org/10.1093/imanum/dry011

Lemma 3.3, p. 612, and Theorem 3.10, p. 617, with the full-support
interpolation rule (3.2). We use the positive diagonal sign for −L.
The M-matrix criterion is a nonsingular Z-matrix with a nonnegative
inverse. Comparison is also proved for nonhomogeneous exterior data.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.S15.Cartesian
open MeasureTheory Set NonLocalLib.Kernel NonLocalLib.Kernel.SymmetricMoments
open PairedStencil DiscreteComparison

variable {d : ℕ} {h R M H A K B : ℝ} {ρ : ℝ → ℝ} {S : Finset (Site d)}
    {D : Set (Site d)} {u v f g : Site d → ℝ}


lemma lattice_comparison [NeZero d] (P : Profile d R ρ) (hh : 0 < h) (hS : Inside S M)
    (hL : ∀ x ∈ S, -oneSided ⌈R/h⌉₊ R h ρ u x ≤ -oneSided ⌈R/h⌉₊ R h ρ v x)
    (he : ∀ x ∉ S, u x ≤ v x) : u ≤ v := by
  let K := M + (R+h)
  let G := lattice S K R h ρ
  have hc : G.Control (d * K^2) := (profile_data P hh hS le_rfl).grid
  have hw : ∀ x ∈ S, Summable (G.row x) := fun _ _ => finiteJump _
  have hp : ∀ x ∈ S, ∀ j, 0 ≤ G.row x j := fun _ _ j => hc.positive j.1
  have hsub : ∀ x ∉ S, 0 ≤ (v - u) x := fun x hx => sub_nonneg.mpr (he x hx)
  have ht : (0 : Site d → ℝ) ≤ v - u := by
    refine DiscreteComparison.compare (b := G.barrier (d*K^2)) (next := G.neighbor)
      (q := fun _ => 0) hw hp (fun x _ => hc.pos x)
      (fun x hx => zero_lt_one.trans_le (hc.restricted_bound x hx)) _ _ ?_ hsub
    intro x hx
    have ho : G.apply u x ≤ G.apply v x := by
      dsimp [G]
      rw [lattice_action P hh, lattice_action P hh]
      exact hL x hx
    have h₀ : G.apply 0 x = 0 := by simp [apply_eq]
    have hr : restricted S G.row G.neighbor (fun _ => 0) 0 x = 0 := by
      unfold restricted
      rw [extend_eq (u := (0 : Site d → ℝ)) (fun _ _ => rfl)]
      exact h₀
    rw [hr]
    refine le_trans ?_ (op_le_extend hx (hw x hx) (hp x hx) (finiteJump _) hsub)
    change 0 ≤ op G.row G.neighbor (fun _ => 0) (fun y => v y - u y) x
    rw [op_sub (finiteJump _) (finiteJump _)]
    exact sub_nonneg.mpr ho
  exact sub_nonneg.mp ht

lemma constant_stencil (P : Profile d R ρ) (hh : 0 < h) (x : Site d) (B : ℝ) :
    -oneSided ⌈R/h⌉₊ R h ρ (fun _ => B) x = 0 := by
  rw [← lattice_action P hh 0 ∅]
  simp only [apply_eq]
  exact Finset.sum_eq_zero fun _ _ => by ring

lemma maximum_principle [NeZero d] (P : Profile d R ρ) (hh : 0 < h) (hS : Inside S M)
    (hu : Scheme S R h ρ f g u) (hf : ∀ x ∈ S, f x ≤ 0) (hg : ∀ x ∉ S, g x ≤ B) :
    ∀ x, u x ≤ B := by
  refine lattice_comparison (v := fun _ => B) P hh hS ?_ ?_
  · intro x hx
    rw [hu.1 x hx, constant_stencil P hh]
    exact hf x hx
  · intro x hx
    rw [hu.2 x hx]
    exact hg x hx

def InversePositive (S : Finset (Site d)) (e : (S → ℝ) ≃L[ℝ] (S → ℝ)) : Prop :=
  (∀ φ : S → ℝ, 0 ≤ φ → ∀ x : S, φ x = 0 → e φ x ≤ 0) ∧
  (∀ φ : S → ℝ, 0 ≤ φ → 0 ≤ e.symm φ)

-- claim: S15-result-1@2
/-- Nonsingular M-matrix criterion. Testing a nonnegative vector
which vanishes at a row includes the off-diagonal basis columns. -/
theorem stencilMatrix [NeZero d] (P : Profile d R ρ) (hh : 0 < h) (hS : Inside S M) :
    ∃ e : (S → ℝ) ≃L[ℝ] (S → ℝ),
      (∀ v : S → ℝ, ∀ x : S, e v x = -oneSided ⌈R/h⌉₊ R h ρ (pad S v) x) ∧
      InversePositive S e := by
  let K := M + (R+h)
  let G := lattice S K R h ρ
  have hc : G.Control (d * K^2) := (profile_data P hh hS le_rfl).grid
  obtain ⟨e,he,_⟩ := lattice_inverse P hh hS le_rfl
  refine ⟨e,he,?_,?_⟩
  · intro φ hφ x hx
    have hn (y) : 0 ≤ pad S φ y := by
      unfold pad
      split
      · exact hφ _
      · exact le_rfl
    have hz : pad S φ x = 0 := by simpa [pad] using hx
    rw [he, ← lattice_action P hh K S, apply_eq]
    refine Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hc.positive i) ?_)
    rw [hz, mul_zero]
    exact sub_nonpos.mpr ((sub_nonpos.mpr (hn _)).trans (hn _))
  · intro φ hφ
    have hl : (fun _ => (0 : ℝ)) ≤ pad S (e.symm φ) := by
      refine lattice_comparison P hh hS ?_ ?_
      · intro x hx
        rw [constant_stencil P hh]
        have ht := he (e.symm φ) ⟨x,hx⟩
        rw [e.apply_symm_apply] at ht
        exact (hφ ⟨x,hx⟩).trans_eq ht
      · intro y hy
        simp [pad,hy]
    intro x
    simpa [pad] using hl x

-- claim: S15-result-1@2
/-- Full-support comparison and asymptotic compatibility. The maximum
principle allows arbitrary exterior upper bounds. The error
estimate uses the Poisson load and the matching exterior extension. -/
theorem maximumAndLimit [NeZero d] (hd : IsCompact D) (A H : ℝ)
    (hu : SmoothAround D (A+H) u) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset (Site d), (S : Set (Site d)) ⊆ D →
      ∀ R h : ℝ, R ≤ A → 0 < h → h ≤ H → ∀ ρ : ℝ → ℝ, Profile d R ρ →
      (∃ e : (S → ℝ) ≃L[ℝ] (S → ℝ),
        (∀ v : S → ℝ, ∀ x : S, e v x = -oneSided ⌈R/h⌉₊ R h ρ (pad S v) x) ∧
        InversePositive S e) ∧
      (∀ f g v : Site d → ℝ, ∀ B : ℝ, Scheme S R h ρ f g v →
        (∀ x ∈ S, f x ≤ 0) → (∀ x ∉ S, g x ≤ B) → ∀ x, v x ≤ B) ∧
      (∀ f g : Site d → ℝ, (∀ x ∈ S, -laplacian u x = f x) → Matches S R h ρ u g →
        ∃! v, Scheme S R h ρ f g v ∧ ∀ x ∈ S, |v x - u x| ≤ C * (h^2 + R^2)) := by
  obtain ⟨M,hM⟩ := hd.exists_bound_of_continuousOn (continuous_id.continuousOn)
  obtain ⟨C,hC,h⟩ := poissonLimit hd A H hu
  refine ⟨C,hC,?_⟩
  intro S hs R r hR hr hH ρ P
  have hS : Inside S M := fun x hx => hM x (hs hx)
  exact ⟨stencilMatrix P hr hS, fun _ _ _ _ => maximum_principle P hr hS,
    h S hs R r hR hr hH ρ P⟩

#print axioms lattice_comparison
#print axioms stencilMatrix
#print axioms maximumAndLimit

end NonLocalLib.Application.S15.Cartesian
