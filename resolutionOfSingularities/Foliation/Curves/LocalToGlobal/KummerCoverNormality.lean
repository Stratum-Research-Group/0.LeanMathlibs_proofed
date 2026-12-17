import Foliation.Curves.LocalToGlobal.KummerCoverValuationAndMonomials

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem isIntegral_of_subalgebra_le {A R : Subalgebra k E} (h : A ≤ R) {x : E} (hx : IsIntegral A x) : IsIntegral R x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem mem_of_isIntegral_of_isIntegrallyClosed (R : Subalgebra k E) [IsIntegrallyClosed R] {x : E}
    (hx : ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b) (hi : IsIntegral R x) : x ∈ R := by
  letI := algebraToFractionField R
  haveI : IsScalarTower R (IntermediateField.adjoin k (R : Set E)) E :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI := isFractionRing_adjoin R
  have hxF : x ∈ IntermediateField.adjoin k (R : Set E) := by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hx
    exact div_mem (IntermediateField.subset_adjoin _ _ ha) (IntermediateField.subset_adjoin _ _ hb)
  have hiF : IsIntegral R (⟨x, hxF⟩ : IntermediateField.adjoin k (R : Set E)) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom R (IntermediateField.adjoin k (R : Set E)) E)
      Subtype.val_injective).1 hi
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hiF
  have : (y : E) = x := congrArg Subtype.val hy
  rw [← this]; exact y.2

section

variable {S : StrictHenselianSetting k Ω E}

theorem stil_isIntegrallyClosed_and_integralClosure_le {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ}
    [IsDomain (S.chartPolynomialLocalization c M)] [IsRegularLocalRing (S.chartPolynomialLocalization c M)] [IsIntegrallyClosed (S.chartPolynomialLocalization c M)]
    (hPS : S.chartPolynomialLocalization c M ≤ S.chartInterKummer c M)
    (hEss : @Algebra.EssentiallyEtale (S.chartPolynomialLocalization c M) (S.chartInterKummer c M) _ _ (Subalgebra.inclusion hPS).toRingHom.toAlgebra)
    (hE28n : Algebra.EssentiallyEtaleOverNormalIsNormal.{u})
    [IsIntegrallyClosed (S.chartScaledHenselization c M)] (hAR : S.affineRing ≤ S.chartScaledHenselization c M)
    (hfrac : ∀ x ∈ S.kummerExtension c, ∃ a ∈ S.chartScaledHenselization c M, ∃ b ∈ S.chartScaledHenselization c M, b ≠ 0 ∧ x = a / b) :
    IsIntegrallyClosed (S.chartInterKummer c M) ∧ {x | x ∈ S.kummerExtension c ∧ IsIntegral S.affineRing x} ⊆ (S.chartInterKummer c M : Set E) := by
  letI : Algebra (S.chartPolynomialLocalization c M) (S.chartInterKummer c M) := (Subalgebra.inclusion hPS).toRingHom.toAlgebra
  refine ⟨hE28n _ _ hEss, ?_⟩
  rintro x ⟨hK, hI⟩
  exact mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.2 ⟨mem_of_isIntegral_of_isIntegrallyClosed (S.chartScaledHenselization c M) (hfrac x hK) (isIntegral_of_subalgebra_le hAR hI), hK⟩

end

end Foliation.Curves.LocalToGlobal
