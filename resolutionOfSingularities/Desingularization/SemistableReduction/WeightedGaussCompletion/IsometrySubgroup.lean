import Desingularization.SemistableReduction.WeightedGaussCompletion.SeparableClosureExtension
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] {H1 : Subfield K}

theorem norm_map_sub_map {σ : H1 ≃+* H1} (hσ : ∀ z, ‖(σ z : K)‖ = ‖(z : K)‖) (z w : H1) :
    ‖(σ z : K) - σ w‖ = ‖(z : K) - w‖ := by
  rw [← Subfield.coe_sub, ← map_sub, hσ, Subfield.coe_sub]

theorem exists_norm_le_one_residue_eq (u : residueSubfield H1) : ∃ z : H1, ‖(z : K)‖ ≤ 1 ∧ residue (z : K) = u := by
  obtain ⟨z, hz, h1, h2⟩ := u.2
  exact ⟨⟨z, hz⟩, h1, h2⟩

noncomputable def residueFun (σ : H1 ≃+* H1) (hσ : ∀ z, ‖(σ z : K)‖ = ‖(z : K)‖) : residueSubfield H1 → residueSubfield H1 :=
  fun u => ⟨residue (σ (Classical.choose (exists_norm_le_one_residue_eq u)) : K),
    residue_mem_residueSubfield (σ _).2 (by rw [hσ]; exact (Classical.choose_spec (exists_norm_le_one_residue_eq u)).1)⟩

theorem residueFun_residue (σ : H1 ≃+* H1) (hσ : ∀ z, ‖(σ z : K)‖ = ‖(z : K)‖) (u : residueSubfield H1) (z : H1)
    (hz : ‖(z : K)‖ ≤ 1) (hu : residue (z : K) = u) : (residueFun σ hσ u : Desingularization.NonarchimedeanAnalysis.NormResidueField K) = residue (σ z : K) := by
  obtain ⟨h1, h2⟩ := Classical.choose_spec (exists_norm_le_one_residue_eq u)
  set z₀ := Classical.choose (exists_norm_le_one_residue_eq u)
  change residue (σ z₀ : K) = residue (σ z : K)
  rw [residue_eq_residue_iff (by rw [hσ]; exact h1) (by rw [hσ]; exact hz), norm_map_sub_map hσ,
    ← residue_eq_residue_iff h1 hz, h2, hu]

theorem norm_symm_apply_eq {σ : H1 ≃+* H1} (hσ : ∀ z, ‖(σ z : K)‖ = ‖(z : K)‖) :
    ∀ z, ‖(σ.symm z : K)‖ = ‖(z : K)‖ := fun z => by
  rw [← hσ (σ.symm z), RingEquiv.apply_symm_apply]

theorem norm_apply_le_one {z : H1} (hz : ‖(z : K)‖ ≤ 1) {σ : H1 ≃+* H1} (hσ : ∀ z, ‖(σ z : K)‖ = ‖(z : K)‖) :
    ‖(σ z : K)‖ ≤ 1 := by
  rw [hσ]
  exact hz

theorem norm_mul_le_one {z w : H1} (hz : ‖(z : K)‖ ≤ 1) (hw : ‖(w : K)‖ ≤ 1) :
    ‖((z * w : H1) : K)‖ ≤ 1 := by
  rw [Subfield.coe_mul, norm_mul]
  exact mul_le_one₀ hz (norm_nonneg _) hw

theorem norm_add_le_one {z w : H1} (hz : ‖(z : K)‖ ≤ 1) (hw : ‖(w : K)‖ ≤ 1) :
    ‖((z + w : H1) : K)‖ ≤ 1 := by
  rw [Subfield.coe_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hz hw)

noncomputable def residueEquiv (σ : H1 ≃+* H1) (hσ : ∀ z, ‖(σ z : K)‖ = ‖(z : K)‖) : residueSubfield H1 ≃+* residueSubfield H1 where
  toFun := residueFun σ hσ
  invFun := residueFun σ.symm (norm_symm_apply_eq hσ)
  left_inv u := by
    obtain ⟨z, hz1, hzu⟩ := exists_norm_le_one_residue_eq u
    apply Subtype.ext
    rw [residueFun_residue σ.symm (norm_symm_apply_eq hσ) _ (σ z) (norm_apply_le_one hz1 hσ) (residueFun_residue σ hσ u z hz1 hzu).symm,
      RingEquiv.symm_apply_apply, hzu]
  right_inv u := by
    obtain ⟨z, hz1, hzu⟩ := exists_norm_le_one_residue_eq u
    apply Subtype.ext
    rw [residueFun_residue σ hσ _ (σ.symm z) (norm_apply_le_one hz1 (norm_symm_apply_eq hσ))
      (residueFun_residue σ.symm (norm_symm_apply_eq hσ) u z hz1 hzu).symm, RingEquiv.apply_symm_apply, hzu]
  map_mul' u v := by
    obtain ⟨z, hz1, hzu⟩ := exists_norm_le_one_residue_eq u
    obtain ⟨w, hw1, hwv⟩ := exists_norm_le_one_residue_eq v
    apply Subtype.ext
    rw [residueFun_residue σ hσ (u * v) (z * w) (norm_mul_le_one hz1 hw1)
        (by rw [Subfield.coe_mul, residue_mul hz1 hw1, hzu, hwv]; rfl),
      Subfield.coe_mul, residueFun_residue σ hσ u z hz1 hzu, residueFun_residue σ hσ v w hw1 hwv, map_mul,
      Subfield.coe_mul, residue_mul (norm_apply_le_one hz1 hσ) (norm_apply_le_one hw1 hσ)]
  map_add' u v := by
    obtain ⟨z, hz1, hzu⟩ := exists_norm_le_one_residue_eq u
    obtain ⟨w, hw1, hwv⟩ := exists_norm_le_one_residue_eq v
    apply Subtype.ext
    rw [residueFun_residue σ hσ (u + v) (z + w) (norm_add_le_one hz1 hw1)
        (by rw [Subfield.coe_add, residue_add hz1 hw1, hzu, hwv]; rfl),
      Subfield.coe_add, residueFun_residue σ hσ u z hz1 hzu, residueFun_residue σ hσ v w hw1 hwv, map_add,
      Subfield.coe_add, residue_add (norm_apply_le_one hz1 hσ) (norm_apply_le_one hw1 hσ)]

theorem residueEquiv_residue (σ : H1 ≃+* H1) (hσ : ∀ z, ‖(σ z : K)‖ = ‖(z : K)‖) (u : residueSubfield H1) (z : H1)
    (hz : ‖(z : K)‖ ≤ 1) (hu : residue (z : K) = u) : (residueEquiv σ hσ u : Desingularization.NonarchimedeanAnalysis.NormResidueField K) = residue (σ z : K) :=
  residueFun_residue σ hσ u z hz hu

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
