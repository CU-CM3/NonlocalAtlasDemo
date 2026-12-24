module

public import NonLocalLib.Kernel.RadialEnergy

@[expose] public section
noncomputable section

open Set NonLocalLib.Kernel.RadialEnergy

namespace NonLocalLib.Application.F5

-- claim: F5-t8-1@1
/-- Theorem 8.1, from the compression comparison on p. 25. At each radius
one admissible compression suffices. Integrate its tangential shell and obtain
monotonicity together with the normal-energy remainder of (8.1). The weighted
bulk energy D must be differentiable at every radius, with total surface energy
dD. The angular normal trace V includes the surface weight. Constructing the
extension, justifying polar coordinates and deriving the comparison from
perimeter minimality are outside this step. -/
theorem extensionEnergy {E : Type*} [NormedAddCommGroup E]
    {n a R : ℝ} {D dD : ℝ → ℝ} {V : ℝ → E} (hn : 1 ≤ n) (ha : 0 < a)
    (hd : ∀ r ∈ Ioo 0 R, HasDerivAt D (dD r) r)
    (hc : ∀ r ∈ Ioo 0 R, ∃ t ∈ Ioo 0 1,
      D r ≤ t ^ (n + a - 1) * D r +
        shell (n + a - 1) t * r * (dD r - ‖V r‖ ^ 2)) :
    MonotoneOn (normalized (n + a - 1) D) (Ioo 0 R) ∧
      ∀ r ∈ Ioo 0 R, r ^ (-(n + a - 1)) * ‖V r‖ ^ 2 ≤
        deriv (normalized (n + a - 1) D) r := by
  have hk : 0 < n + a - 1 := sub_pos.mpr (hn.trans_lt (lt_add_of_pos_right n ha))
  refine ⟨monotone (N := fun r => ‖V r‖ ^ 2) hk hd (fun _ _ => sq_nonneg _) hc, ?_⟩
  intro r hr
  exact lower_bound (N := fun t => ‖V t‖ ^ 2) hk hr.1 (hd r hr) (hc r hr)

#print axioms extensionEnergy

end NonLocalLib.Application.F5
