module

public import NonLocalLib.Application.S15CartesianPV
public import NonLocalLib.Application.S15Stability
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# S15 · The full interpolation rule as a constrained operator

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), 607–625.
https://doi.org/10.1093/imanum/dry011

This is the full-support version of Lemma 3.4, pp. 611–612. We use (3.2)
with all overlapping basis functions and the positive diagonal sign for
−L. The index set is a finite collection of physical nodes. In particular
one can take the interior nodes of a translated Cartesian mesh. The bound
is uniform over all such sets in a fixed box.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.S15.Cartesian
open MeasureTheory Set NonLocalLib.Kernel NonLocalLib.Kernel.SymmetricMoments
open PairedStencil DiscreteComparison

abbrev Site (d : ℕ) := Fin d → ℝ

variable {d N : ℕ} {h R M H A K : ℝ} {ρ : ℝ → ℝ} {S : Finset (Site d)}

/-- Coordinate bound on the interior. All offsets from the enclosing
box have coordinate length at most R+h, including partially covered hats. -/
def Inside (S : Finset (Site d)) (M : ℝ) := ∀ x ∈ S, ‖x‖ ≤ M

structure Profile (d : ℕ) (R : ℝ) (ρ : ℝ → ℝ) : Prop where
  horizon : 0 < R
  monotone : AntitoneOn ρ (Ioo 0 R)
  nonnegative : ∀ r ∈ Ioo 0 R, 0 ≤ ρ r
  moment : Normalized d R ρ

lemma horizon_lower (R : ℝ) (hh : 0 < h) :
    R ≤ (⌈R / h⌉₊ : ℝ) * h := (div_le_iff₀ hh).mp (Nat.le_ceil _)

lemma offset_bound (hh : 0 < h) (hr : 0 < R) (p : Stencil d ⌈R/h⌉₊) :
    ‖offset h p‖ ≤ R+h := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ R+h)).mpr
  intro j
  have hi := (p.val j).property
  have ha : |((p.val j : ℤ) : ℝ)| ≤ (⌈R/h⌉₊ : ℝ) := by
    exact_mod_cast (abs_le.mpr (Finset.mem_Icc.mp hi))
  rw [Real.norm_eq_abs,offset,point,abs_mul,abs_of_pos hh]
  apply (mul_le_mul_of_nonneg_left ha hh.le).trans
  apply (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (div_pos hr hh).le).le hh.le).trans
  rw [mul_add,mul_div_cancel₀ _ hh.ne',mul_one]

lemma lengthSq_le_norm (x : Site d) (hx : ‖x‖ ≤ K) : lengthSq x ≤ d * K^2 := by
  calc
    _ ≤ ∑ _j : Fin d, K^2 := Finset.sum_le_sum fun i _ => by
      have hi : |x i| ≤ K := (Real.norm_eq_abs _).ge.trans ((norm_le_pi_norm x i).trans hx)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
    _ = _ := by simp

lemma offset_square (hh : 0 < h) (hr : 0 < R) (p : Stencil d ⌈R/h⌉₊) :
    lengthSq (offset h p) ≤ (2 * d) * (R^2 + h^2) := by
  apply (lengthSq_le_norm _ (offset_bound hh hr p)).trans
  have hc := mul_le_mul_of_nonneg_left (show (R+h)^2 ≤ 2*(R^2+h^2) by
    nlinarith [sq_nonneg (R-h)]) (Nat.cast_nonneg d : 0 ≤ (d : ℝ))
  exact hc.trans_eq (by ring)

/-- Only the barrier coordinates are clipped. The actual neighbors
and the operator values use the original physical nodes. -/
def lattice (S : Finset (Site d)) (K R h : ℝ) (ρ : ℝ → ℝ) :
    Grid (Site d) (Stencil d ⌈R/h⌉₊) (Fin d) where
  inside := S
  point x := if ‖x‖ ≤ K then x else 0
  offset := offset h
  neighbor x p := if p.2 then x + offset h p.1 else x - offset h p.1
  weight := weights (radial d R ρ) (basis h) (offset h)

lemma profile_data (P : Profile d R ρ) (hh : 0 < h) (hS : Inside S M)
    (hK : M + (R+h) ≤ K) :
    S15Stability.Data (lattice S K R h ρ) (radial d R ρ) (basis h) (d * K^2) := by
  have hi := normalized_moment P.horizon P.monotone P.nonnegative P.moment
  have hs := lengthSq_integrable hi
  have hp := reproduce_ae hh P.horizon (horizon_lower R hh) (radial_support (d := d) P.monotone P.horizon)
  refine ⟨hi,fun p => (offset_pos hh p).1.ne',basis_integrable hh hs hp,
    fun p y => basis_nonneg h p y,hp,rfl,?_,?_,?_⟩
  · intro x
    simp only [lattice]
    split
    · exact lengthSq_le_norm _ ‹_›
    · simp [lengthSq]
      positivity
  · intro x hx p
    have h₁ : ‖x‖ ≤ K := (hS x hx).trans (by linarith [P.horizon])
    have h₂ : ‖x + offset h p‖ ≤ K :=
      (norm_add_le _ _).trans ((add_le_add (hS x hx) (offset_bound hh P.horizon p)).trans hK)
    simp only [lattice,ite_true,ite_eq_left h₁,ite_eq_left h₂]
  · intro x hx p
    have h₁ : ‖x‖ ≤ K := (hS x hx).trans (by linarith [P.horizon])
    have h₂ : ‖x - offset h p‖ ≤ K :=
      (norm_sub_le _ _).trans ((add_le_add (hS x hx) (offset_bound hh P.horizon p)).trans hK)
    simp [lattice,h₁,h₂]

lemma lattice_action (P : Profile d R ρ) (hh : 0 < h) (K : ℝ) (S : Finset (Site d))
    (u : Site d → ℝ) (x : Site d) :
    (lattice S K R h ρ).apply u x = -oneSided ⌈R/h⌉₊ R h ρ u x := by
  rw [apply_eq,interpolation_integral hh P.horizon (horizon_lower R hh)
    P.monotone P.nonnegative P.moment, discrete_eq P.horizon P.monotone P.nonnegative,
    Quadrature.eval,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp [lattice,increment]
  ring

lemma finiteJump {I : Type*} [Fintype I] (a : I → ℝ) : Summable a :=
  (hasSum_sum_of_ne_finset_zero (f := a) (s := Finset.univ)
    (fun i hi => (hi (Finset.mem_univ i)).elim)).summable

/-- Full (3.2) with the sign of the Dirichlet operator and prescribed
values on every exterior stencil node. The extension elsewhere is inert. -/
def Scheme (S : Finset (Site d)) (R h : ℝ) (ρ : ℝ → ℝ) (f g u : Site d → ℝ) :=
  (∀ x ∈ S, -oneSided ⌈R/h⌉₊ R h ρ u x = f x) ∧ ∀ x ∉ S, u x = g x

lemma scheme_iff (P : Profile d R ρ) (hh : 0 < h) (S : Finset (Site d)) (K : ℝ)
    (f g u : Site d → ℝ) :
    Scheme S R h ρ f g u ↔ Solves S (lattice S K R h ρ).row
      (lattice S K R h ρ).neighbor (fun _ => 0) f g u := by
  constructor
  · rintro ⟨he,hg⟩
    refine ⟨fun x hx => ⟨finiteJump _,?_⟩,hg⟩
    exact (lattice_action P hh K S u x).trans (he x hx)
  · rintro ⟨he,hg⟩
    exact ⟨fun x hx => (lattice_action P hh K S u x).symm.trans (he x hx).2,hg⟩

lemma solve_scheme [NeZero d] (P : Profile d R ρ) (hh : 0 < h) (hS : Inside S M)
    (f g : Site d → ℝ) : ∃! u, Scheme S R h ρ f g u := by
  have hd := profile_data P hh hS (le_refl (M + (R+h)))
  obtain ⟨u,hu,huniq⟩ := hd.grid.solve f g
  refine ⟨u,(scheme_iff P hh S (M + (R+h)) f g u).mpr hu,?_⟩
  exact fun v hv => huniq v ((scheme_iff P hh S (M + (R+h)) f g v).mp hv)

lemma lattice_inverse [NeZero d] (P : Profile d R ρ) (hh : 0 < h) (hS : Inside S M)
    (hK : M + (R+h) ≤ K) :
    ∃ e : (S → ℝ) ≃L[ℝ] (S → ℝ),
      (∀ v : S → ℝ, ∀ x : S, e v x = -oneSided ⌈R/h⌉₊ R h ρ (pad S v) x) ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ d * K^2 + 1 := by
  let G := lattice S K R h ρ
  have hc : G.Control (d * K^2) := (profile_data P hh hS hK).grid
  have hw : ∀ x ∈ S, Summable (G.row x) := fun _ _ => finiteJump _
  let T := interiorMap G.neighbor (fun _ => 0) hw
  have hi : Function.Injective T := interior_injective hw
    (fun _ _ j => hc.positive j.1) (fun _ _ => hc.pos _)
    (fun x hx => zero_lt_one.trans_le (hc.restricted_bound x hx))
  let e := (LinearEquiv.ofBijective T ⟨hi,LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv
  refine ⟨e,fun v x => lattice_action P hh K S (pad S v) x,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  let v := e.symm f
  have hz (x) : G.apply (fun _ => 0) x = 0 := by simp [apply_eq]
  have hf (x : Site d) (hx : x ∈ S) : G.apply (pad S v) x = f ⟨x,hx⟩ :=
    congrFun (e.apply_symm_apply f) ⟨x,hx⟩
  have hbound := hc.error (pad S v) (fun _ => 0) (norm_nonneg f)
    (fun x hx => by simp [pad,show x ∉ S from hx])
    (fun x hx => by
      rw [hz,sub_zero,hf x hx,← Real.norm_eq_abs]
      exact norm_le_pi_norm f ⟨x,hx⟩)
  change ‖v‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro x
  simpa only [sub_zero, pad, dite_eq_left x.property, Subtype.coe_eta, Real.norm_eq_abs] using
    hbound x x.property

-- claim: S15-result-2@2
/-- Lemma 3.4, corrected full-support interpretation. The operator on
free nodal values is an actual linear isomorphism under zero exterior
data, with an inverse operator norm bound in the maximum norm. The
constant uses only d, the containing box and the two upper bounds on
the horizon and mesh, and stays valid when R is smaller than h. -/
theorem fullStencilInverse [NeZero d] (M A H : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (Site d)), Inside S M →
      ∀ R h : ℝ, R ≤ A → 0 < h → h ≤ H →
      ∀ ρ : ℝ → ℝ, Profile d R ρ →
        ∃ e : (S → ℝ) ≃L[ℝ] (S → ℝ),
          (∀ v : S → ℝ, ∀ x : S, e v x = -oneSided ⌈R/h⌉₊ R h ρ (pad S v) x) ∧
          ‖e.symm.toContinuousLinearMap‖ ≤ C := by
  refine ⟨d * (M + (A+H))^2 + 1,by positivity,?_⟩
  intro S hS R h hA hh hH ρ P
  exact lattice_inverse P hh hS (add_le_add_right (add_le_add hA hH) M)

#print axioms lattice_action
#print axioms solve_scheme
#print axioms fullStencilInverse

end NonLocalLib.Application.S15.Cartesian
