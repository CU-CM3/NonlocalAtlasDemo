module
public import NonLocalLib.Application.P19Residual
public import NonLocalLib.Kernel.TraceComponents
public import NonLocalLib.Application.P19LineLift
public import NonLocalLib.Kernel.HeightTangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Simultaneous vector traces along tangent planes from the pair-sum sections
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit (Body)
variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {p q : Body d}
  {φ ψ : Body d → ℝ}
open NonLocalLib.Kernel.Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {e ξ : Body d} {r : ℝ}
variable {J A : Set (Body d)} {B : Module.Basis (Fin d) ℝ (Body d)}
variable {h : BD U w}
open NonLocalLib.Kernel.SliceLimit (leftSide rightSide jumps)
variable {k : ℕ}

variable {g : Screen e → ℝ} {a b c s t M K L : ℝ} {y z : Screen e}

theorem ambient_values (J : Set (Body d)) (hd : d = k+1) (ho : IsOpen U)
    (hi : IntegrableOn w U) (hs : BasisData U w B) :
    ∀ᵐ x ∂surface k (Body d), x ∈ J → x ∈ U → ∀ n, ‖n‖ = 1 → flatAt J x n →
      ∃ c, capTrace w x n c := by
  obtain ⟨v,hm,hv,he⟩ := global_reading ho hi
  have hpair (i j : Fin d) : ∀ᵐ x ∂surface k (Body d), x ∈ J → x ∈ U →
      ∀ n, ‖n‖ = 1 → flatAt J x n → ⟪n,B i+B j⟫ ≠ 0 → projectable v x n (B i+B j) := by
    by_cases hh : B i+B j = 0
    · simp [hh]
    obtain ⟨F⟩ := (hs i j hh).fields hh
    have hx := recover_covector J hd ho (normalized_norm hh) F hm hv he
    filter_upwards [hx] with x H hx' hU n hn hf ht
    have hne : ⟪n,unitRay (B i+B j)⟫ ≠ 0 := by
      rw [unitRay,real_inner_smul_right]
      exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hh)) ht
    have hg := (H hx' hU n hn hf hne).scale hv ‖B i+B j‖
    rwa [smul_inv_smul₀ (norm_ne_zero_iff.mpr hh)] at hg
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hpair i))] with x hx hJ hU n hn hf
  obtain ⟨c,hc⟩ := trace_components (EuclideanSpace.basisFun (Fin d) ℝ) hv
    (transverse_span B hv hn (fun i j => hx i j hJ hU n hn hf))
  exact ⟨c,hc.congr_on ho hU he.symm⟩

theorem graph_values (g : Screen e → ℝ) (hd : d = k+1) (he : ‖e‖ = 1)
    {C : ℝ≥0} (hg : LipschitzWith C g)
    (ho : IsOpen U) (hi : IntegrableOn w U) (hs : BasisData U w B) :
    ∀ᵐ z : Screen e ∂volume, point e z (g z) ∈ U →
      ∃ n p m, ‖n‖ = 1 ∧ 0 < ⟪n,e⟫ ∧ capTrace w (point e z (g z)) n p ∧
        capTrace w (point e z (g z)) (-n) m := by
  have hval := ambient_values (levelGraph e g) hd ho hi hs
  have hn := null_slices (by simpa [Body] using hd : Module.finrank ℝ (Body d) = k+1)
    he (ae_iff.mp hval)
  filter_upwards [hn,hg.ae_differentiableAt] with z hz hz' hx
  obtain ⟨n,hn,hne,hf⟩ := level_flat he hz'
  have hh : ∀ n, ‖n‖ = 1 → flatAt (levelGraph e g) (point e z (g z)) n →
      ∃ c, capTrace w (point e z (g z)) n c := by
    by_contra h
    apply (show g z ∉ chord _ e z from hz.symm ▸ notMem_empty _)
    exact fun H => h (H ⟨z,rfl⟩ hx)
  obtain ⟨p,hp⟩ := hh n hn hf
  obtain ⟨m,hm⟩ := hh (-n) (by rw [norm_neg,hn]) hf.neg
  exact ⟨n,p,m,hn,hne,hp,hm⟩

#print axioms ambient_values
#print axioms graph_values

end NonLocalLib.Application.P19.BoundedDeformation
