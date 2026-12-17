import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ProjectiveDimensionOfRegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.AuslanderBuchsbaum

universe u

open CategoryTheory IsLocalRing

theorem isLocalizedModule_residueField {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime] :
    IsLocalizedModule p.primeCompl
      ((Algebra.linearMap (R ⧸ p) p.ResidueField).restrictScalars R) where
  map_units s := by
    rw [Module.End.isUnit_iff]
    have hs : algebraMap R p.ResidueField (s : R) ≠ 0 := by
      rw [Ne, Ideal.algebraMap_residueField_eq_zero]; exact s.2
    constructor
    · intro y z h
      simp only [Module.algebraMap_end_apply, Algebra.smul_def] at h
      exact mul_left_cancel₀ hs h
    · intro y
      refine ⟨(algebraMap R p.ResidueField (s : R))⁻¹ * y, ?_⟩
      simp only [Module.algebraMap_end_apply, Algebra.smul_def]
      rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  surj y := by
    obtain ⟨ab, hab⟩ := IsLocalization.surj (nonZeroDivisors (R ⧸ p)) y
    obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective ab.1
    obtain ⟨b', hb'e⟩ := Ideal.Quotient.mk_surjective (ab.2 : R ⧸ p)
    have hb0 : Ideal.Quotient.mk p b' ∈ nonZeroDivisors (R ⧸ p) := hb'e ▸ ab.2.2
    rw [← ha', ← hb'e] at hab
    have hb' : b' ∈ p.primeCompl := by
      intro hm
      have h0 : Ideal.Quotient.mk p b' = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
      rw [h0] at hb0
      exact zero_notMem_nonZeroDivisors hb0
    refine ⟨⟨Ideal.Quotient.mk p a', ⟨b', hb'⟩⟩, ?_⟩
    simp only [Submonoid.smul_def, Algebra.smul_def, LinearMap.restrictScalars_apply,
      Algebra.linearMap_apply] at hab ⊢
    rw [mul_comm]
    simpa using hab
  exists_of_eq {x y} e := by
    refine ⟨1, ?_⟩
    simp only [one_smul]
    exact Ideal.injective_algebraMap_quotient_residueField p e

theorem isRegularRing_of_residueField_criterion
    (conv : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (n : ℕ),
      HasProjectiveDimensionLT (ModuleCat.of A (ResidueField A)) n → IsRegularLocalRing A)
    (R : Type u) [CommRing R] [IsRegularLocalRing R] : IsRegularRing R := by
  refine { isRegularLocalRing_localization := fun p _ => ?_ }
  have hM := hasProjectiveDimensionLT_of_isRegularLocalRing R (ModuleCat.of R (R ⧸ p))
  have hL := ModuleCat.localizedModule_hasProjectiveDimensionLE
    ((maximalIdeal R).spanFinrank) p.primeCompl (ModuleCat.of R (R ⧸ p))
  have := ModuleCat.localizedModule_isLocalizedModule (ModuleCat.of R (R ⧸ p)) p.primeCompl
  have := isLocalizedModule_residueField p
  have e1 := IsLocalizedModule.linearEquiv p.primeCompl
    ((ModuleCat.of R (R ⧸ p)).localizedModuleMkLinearMap p.primeCompl)
    ((Algebra.linearMap (R ⧸ p) p.ResidueField).restrictScalars R)
  let e2 : (ModuleCat.of R (R ⧸ p)).localizedModule p.primeCompl ≃ₗ[Localization.AtPrime p]
      p.ResidueField := e1.extendScalarsOfIsLocalization p.primeCompl (Localization.AtPrime p)
  have hL' : HasProjectiveDimensionLT (ModuleCat.of (Localization.AtPrime p)
      ((ModuleCat.of R (R ⧸ p)).localizedModule p.primeCompl))
      ((maximalIdeal R).spanFinrank + 1) := hL
  exact conv (Localization.AtPrime p) _
    (hasProjectiveDimensionLT_of_iso e2.toModuleIso ((maximalIdeal R).spanFinrank + 1))

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.AuslanderBuchsbaum
