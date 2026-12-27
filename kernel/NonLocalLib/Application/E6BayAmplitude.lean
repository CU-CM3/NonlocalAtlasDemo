module

public import NonLocalLib.Application.E6ChamberResults
public import NonLocalLib.Application.E6ContinueScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact positive scaling of the nonlinear Dirichlet resolvent
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue E6Continue.Spectral Module E6Continue.Entropy
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω


local notation "everywhere" => (univ : Set E)
open E6Mild (Resolver width)
open E6EulerGrid E6EulerContinuity
open E6Continue.Clock (mu mu_pos)
open E6TimePairing (lin)
local notation "State₀" => Lp ℝ 1 (volume.restrict Ω)
variable {R : Flow (bounded (volume.restrict Ω))}
    {U : ℝ → Lp ℝ 1 (volume.restrict Ω)}
    {J : Resolver (volume.restrict Ω)}
    {Z : ℝ → bounded (volume.restrict Ω) → chamber volume Ω hσ}
    {V : ℝ → chamber volume Ω hσ} {a b t ε : ℝ}

variable {P F G W : chamber volume Ω hσ} {u v y g f : Lp ℝ 1 (volume.restrict Ω)}
local notation "H₀" => chamber volume Ω hσ

variable {k : ℝ}

omit [Nontrivial E] in
theorem scaled_response (hb : Bornology.IsBounded Ω) (hm : 0 < m) (ha : 0 ≤ a) (P : H₀) :
    response (tr volume hb hσ) m (a^m • P) =ᵐ[ν₀]
      fun x => a * response (tr volume hb hσ) m P x := by
  filter_upwards [Lp.coeFn_smul (a^m) (tr volume hb hσ P)] with x hx
  rw [response,map_smul,hx,Pi.smul_apply,smul_eq_mul,
    E6Continue.amplitude _ (rpow_nonneg ha _),rpow_rpow_inv ha hm.ne']
  rfl

omit [Nontrivial E] in
theorem scaled_field (hP : Weak hb m (h * mu σ) f P) (hm : 0 < m) (ha : 0 ≤ a)
    (he : k*a^m = a*h) (hg : g = a • f) :
    Weak hb m (k * mu σ) g (a^m • P) := by
  have hx := scaled_response hb hm ha P
  have hf := L1.integrable_coeFn g
  have hi := (hP.finite.const_mul a).congr hx.symm
  refine ⟨hf,hi,hi.sub hf,fun φ => ?_⟩
  have hh : k * mu σ * a^m = a * (h * mu σ) := by rw [mul_right_comm,he,mul_assoc]
  rw [smul_smul,hh,mul_smul,inner_smul_left_eq_smul,smul_eq_mul,← mul_neg,← hP.balance.eqn φ,
    ← integral_const_mul,hg]
  apply integral_congr_ae
  filter_upwards [hx,Lp.coeFn_smul a f] with x ht hs
  simp only [Pi.sub_apply,ht,hs,Pi.smul_apply,smul_eq_mul]
  ring

theorem rescale_grid (ho : IsOpen Ω) (hm : 0 < m) (hJ : Resolves volume hb hσ m J Z)
    (hh : 0 < h) (hk : 0 < k) (ha : 0 ≤ a)
    (he : k*a^m = a*h) (f g : bounded (volume.restrict Ω)) (hg : g.val = a • f.val) (n : ℕ) :
    ((J k)^[n] g).val = a • ((J h)^[n] f).val := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    let u := (J h)^[n] f
    let v := (J k)^[n] g
    obtain ⟨h₁,h₁'⟩ := hJ h hh u
    obtain ⟨h₂,h₂'⟩ := hJ k hk v
    have hx := h₂.unique (scaled_field h₁ hm ha he ih) ho hm (mul_pos hk (mu_pos hσ))
    rw [hx] at h₂'
    apply Lp.ext
    filter_upwards [h₁',h₂',scaled_response hb hm ha (Z h u),Lp.coeFn_smul a (J h u).val]
      with x h₁x h₂x hr hs
    exact h₂x.trans ((hr.trans (congrArg (a * ·) h₁x.symm)).trans hs.symm)

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
