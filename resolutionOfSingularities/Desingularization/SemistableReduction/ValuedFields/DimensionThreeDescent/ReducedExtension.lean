import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.SeparableEquiv
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] {H1 : Subfield K}

theorem norm_sub_map {σ : H1 ≃+* H1} (hσ : ∀ z, ‖(σ z : K)‖ = ‖(z : K)‖) (z w : H1) :
    ‖(σ z : K) - σ w‖ = ‖(z : K) - w‖ := by
  rw [← Subfield.coe_sub, ← map_sub, hσ, Subfield.coe_sub]

theorem residue_representative (u : residueSet H1) : ∃ z : H1, ‖(z : K)‖ ≤ 1 ∧ restriction (z : K) = u := by
  obtain ⟨z, hz, h1, h2⟩ := u.2
  exact ⟨⟨z, hz⟩, h1, h2⟩

noncomputable def residueFun (σ : H1 ≃+* H1) (hσ : ∀ z, ‖(σ z : K)‖ = ‖(z : K)‖) : residueSet H1 → residueSet H1 :=
  fun u => ⟨restriction (σ (Classical.choose (residue_representative u)) : K),
    residue_mem_subring (σ _).2 (by rw [hσ]; exact (Classical.choose_spec (residue_representative u)).1)⟩

theorem reducedFunction_spec (σ : H1 ≃+* H1) (hσ : ∀ z, ‖(σ z : K)‖ = ‖(z : K)‖) (u : residueSet H1) (z : H1)
    (hz : ‖(z : K)‖ ≤ 1) (hu : restriction (z : K) = u) : (residueFun σ hσ u : residue K) = restriction (σ z : K) := by
  obtain ⟨h1, h2⟩ := Classical.choose_spec (residue_representative u)
  set z₀ := Classical.choose (residue_representative u)
  change restriction (σ z₀ : K) = restriction (σ z : K)
  rw [residue_eq_residue_iff (by rw [hσ]; exact h1) (by rw [hσ]; exact hz), norm_sub_map hσ,
    ← residue_eq_residue_iff h1 hz, h2, hu]

theorem isIso_symm {σ : H1 ≃+* H1} (hσ : ∀ z, ‖(σ z : K)‖ = ‖(z : K)‖) :
    ∀ z, ‖(σ.symm z : K)‖ = ‖(z : K)‖ := fun z => by
  rw [← hσ (σ.symm z), RingEquiv.apply_symm_apply]

theorem norm_one {z : H1} (hz : ‖(z : K)‖ ≤ 1) {σ : H1 ≃+* H1} (hσ : ∀ z, ‖(σ z : K)‖ = ‖(z : K)‖) :
    ‖(σ z : K)‖ ≤ 1 := by
  rw [hσ]; exact hz

theorem norm_mul_le_one {z w : H1} (hz : ‖(z : K)‖ ≤ 1) (hw : ‖(w : K)‖ ≤ 1) :
    ‖((z * w : H1) : K)‖ ≤ 1 := by
  rw [Subfield.coe_mul, norm_mul]; exact mul_le_one₀ hz (norm_nonneg _) hw

theorem norm_add_le_one {z w : H1} (hz : ‖(z : K)‖ ≤ 1) (hw : ‖(w : K)‖ ≤ 1) :
    ‖((z + w : H1) : K)‖ ≤ 1 := by
  rw [Subfield.coe_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hz hw)

noncomputable def residueEquiv (σ : H1 ≃+* H1) (hσ : ∀ z, ‖(σ z : K)‖ = ‖(z : K)‖) : residueSet H1 ≃+* residueSet H1 where
  toFun := residueFun σ hσ
  invFun := residueFun σ.symm (isIso_symm hσ)
  left_inv u := by
    obtain ⟨z, hz1, hzu⟩ := residue_representative u
    apply Subtype.ext
    rw [reducedFunction_spec σ.symm (isIso_symm hσ) _ (σ z) (norm_one hz1 hσ) (reducedFunction_spec σ hσ u z hz1 hzu).symm,
      RingEquiv.symm_apply_apply, hzu]
  right_inv u := by
    obtain ⟨z, hz1, hzu⟩ := residue_representative u
    apply Subtype.ext
    rw [reducedFunction_spec σ hσ _ (σ.symm z) (norm_one hz1 (isIso_symm hσ))
      (reducedFunction_spec σ.symm (isIso_symm hσ) u z hz1 hzu).symm, RingEquiv.apply_symm_apply, hzu]
  map_mul' u v := by
    obtain ⟨z, hz1, hzu⟩ := residue_representative u
    obtain ⟨w, hw1, hwv⟩ := residue_representative v
    apply Subtype.ext
    rw [reducedFunction_spec σ hσ (u * v) (z * w) (norm_mul_le_one hz1 hw1)
        (by rw [Subfield.coe_mul, residue_mul hz1 hw1, hzu, hwv]; rfl),
      Subfield.coe_mul, reducedFunction_spec σ hσ u z hz1 hzu, reducedFunction_spec σ hσ v w hw1 hwv, map_mul,
      Subfield.coe_mul, residue_mul (norm_one hz1 hσ) (norm_one hw1 hσ)]
  map_add' u v := by
    obtain ⟨z, hz1, hzu⟩ := residue_representative u
    obtain ⟨w, hw1, hwv⟩ := residue_representative v
    apply Subtype.ext
    rw [reducedFunction_spec σ hσ (u + v) (z + w) (norm_add_le_one hz1 hw1)
        (by rw [Subfield.coe_add, residue_add hz1 hw1, hzu, hwv]; rfl),
      Subfield.coe_add, reducedFunction_spec σ hσ u z hz1 hzu, reducedFunction_spec σ hσ v w hw1 hwv, map_add,
      Subfield.coe_add, residue_add (norm_one hz1 hσ) (norm_one hw1 hσ)]

theorem reducedExtension_spec (σ : H1 ≃+* H1) (hσ : ∀ z, ‖(σ z : K)‖ = ‖(z : K)‖) (u : residueSet H1) (z : H1)
    (hz : ‖(z : K)‖ ≤ 1) (hu : restriction (z : K) = u) : (residueEquiv σ hσ u : residue K) = restriction (σ z : K) :=
  reducedFunction_spec σ hσ u z hz hu

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
