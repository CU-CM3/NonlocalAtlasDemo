module

public import NonLocalLib.Application.F5ScaleHarnack
public import NonLocalLib.Application.F5PlaneAffine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinates adapted to a limiting normal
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

structure Frame (e : X) (L : H →ₗᵢ[ℝ] X) : Prop where
  unit : ‖e‖ = 1
  perp : ∀ y, ⟪e,L y⟫ = 0
  onto : ∀ x : X, ⟪e,x⟫ = 0 → ∃ y, L y = x

theorem Frame.reverse (h : Frame e L) : Frame (-e) L := by
  refine ⟨by simpa using h.unit,fun y => by simp [h.perp],?_⟩
  exact fun x hx => h.onto x (by simpa using hx)

def plane (e : X) := (innerSL ℝ e).toLinearMap.ker

theorem canonical (he : ‖e‖ = 1) : Frame e (plane e).subtypeₗᵢ :=
  ⟨he,fun y => y.property,fun x hx => ⟨⟨x,hx⟩,rfl⟩⟩

def coordinate (e : X) (L : H →ₗᵢ[ℝ] X) : H × ℝ →ₗ[ℝ] X where
  toFun p := L p.1 + p.2 • e
  map_add' p q := by simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul]; abel
  map_smul' r p := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_add,smul_eq_mul,
      RingHom.id_apply,mul_smul]

theorem Frame.last (h : Frame e L) (p : H × ℝ) :
    ⟪e,coordinate e L p⟫ = p.2 := by
  change ⟪e,L p.1+p.2 • e⟫ = _
  rw [inner_add_right,h.perp,real_inner_smul_right,real_inner_self_eq_norm_sq,h.unit]
  ring

theorem Frame.bijective (h : Frame e L) : Function.Bijective (coordinate e L) := by
  constructor
  · intro p q he
    have hs : p.2 = q.2 := by rw [← h.last p,he,h.last]
    change L p.1+p.2 • e = L q.1+q.2 • e at he
    rw [hs] at he
    exact Prod.ext (L.injective (add_right_cancel he)) hs
  · intro x
    obtain ⟨y,hy⟩ := h.onto _ (perpendicular h.unit x)
    refine ⟨(y,⟪e,x⟫),?_⟩
    change L y + ⟪e,x⟫ • e = x
    rw [hy,shadow,sub_add_cancel]

theorem Frame.norm_sq (h : Frame e L) (y : H) (t : ℝ) :
    ‖L y+t • e‖^2 = ‖y‖^2+t^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm,h.perp,L.norm_map,
    norm_smul,h.unit,Real.norm_eq_abs,mul_one,sq_abs]
  ring

variable [FiniteDimensional ℝ H]

def Frame.chart (h : Frame e L) : (H × ℝ) ≃L[ℝ] X :=
  (LinearEquiv.ofBijective _ h.bijective).toContinuousLinearEquiv

theorem Frame.rank (h : Frame e L) : Module.finrank ℝ H + 1 = n := by
  simpa [Module.finrank_prod,Space] using h.chart.toLinearEquiv.finrank_eq

theorem Frame.power (h : Frame e L) (s : ℝ) :
    Curvature.power n s = Planar.exponent H s := by
  unfold Curvature.power Planar.exponent
  have u : (Module.finrank ℝ H : ℝ)+1=n := by exact_mod_cast h.rank
  linarith

end NonLocalLib.Application.F5.Passage
