import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealOfSheafSupport
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

namespace LogResolutionPrincipalBoundary

theorem isLogResolutionIdealPrincipalBoundary_of_blowup (k : Type u) [CommRing k] [IsNoetherianRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) (h2 : IsSncAtOfIsStrictNormalCrossingsFamilyAt k)
    (hCS : StalkIdealIsPrincipalOfIsEffectiveCartier.{u}) {K : Type u} [Field K] [Algebra k K] (F : EquivariantBoundaryVariety k K 0) {S W : Scheme.{u}} [IsIntegral S] [IsIntegral W]
    (M : FunctionFieldModel S k K) (M' : FunctionFieldModel W k K) (ν : W ⟶ S) (P J : S.IdealSheafData) (hn : Desingularization.LogResolution.ExistenceOfResolution.IsNormalScheme S)
    (hsp : M.pointSpace = F.X) (hπ : ∀ x, M.idealOfSheaf P (M.point x) = F.π (M.point x)) (hJ0 : J ≠ ⊥)
    (hJs : (J.support : Set S) ⊆ P.support) (hC : IsFunctionFieldCompatible M M' ν) (hd : ∀ w, Dominates (M'.point w) (M.point (ν.base w)))
    (hsp' : M'.pointSpace = normalizedBlowup M.pointSpace (M.idealOfSheaf J)) (hoffJ : ∀ w, (ν.base w : S) ∉ (J.support : Set S) → M'.point w = M.point (ν.base w))
    {N : ℕ} (e : Fin N → Subalgebra k K) (hinj : Function.Injective e)
    (he : ∀ j, e j ∈ M.pointSpace ∧ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra (e j) ∧ (1 : K) ∈ M.idealOfSheaf P (e j))
    {m : ℕ} (D : Fin m → Set (Subalgebra k K)) (hDe : (⋃ i, D i) = Set.range e)
    (hlog : IsNormalCrossingsWithStrictTransforms ν (P.support : Set S) (fun j => closureOfPoint M (e j)))
    (hPc : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (P.comap ν))
    {l : ℕ} (I : Fin l → IdealSheaf k K) (II : Fin l → S.IdealSheafData) (hII : ∀ i x, M.idealOfSheaf (II i) (M.point x) = I i (M.point x))
    (hIc : ∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((II i).comap ν))
    (hsep : ∀ a b, a ≠ b → (∃ i, e a ∈ D i ∧ e b ∈ D i) →
      (strictTransforms ν (P.support : Set S) (fun j => closureOfPoint M (e j)) a : Set W) ∩
        strictTransforms ν (P.support : Set S) (fun j => closureOfPoint M (e j)) b = ∅) :
    IsLogResolutionIdealPrincipalBoundary F D I (M.idealOfSheaf J) := by
  have hvar : IsNormalVariety M.pointSpace := hsp ▸ F.var
  have hpπ : pullback F.X F.π = pullback M.pointSpace (M.idealOfSheaf P) := by
    rw [← hsp]
    exact pullback_congr (by rintro _ ⟨x, rfl⟩; exact (hπ x).symm)
  have hpI : ∀ i, pullback F.X (I i) = pullback M.pointSpace (M.idealOfSheaf (II i)) := fun i => by
    rw [← hsp]
    exact pullback_congr (by rintro _ ⟨x, rfl⟩; exact (hII i x).symm)
  have hidl : IsCoherentIdeal M.pointSpace (M.idealOfSheaf J) := isCoherentIdealIdealOfSheaf_of_isNoetherianRing k hB K S M J hJ0 hvar
  have hidl' : IsCoherentIdeal F.X (M.idealOfSheaf J) := hsp ▸ hidl
  refine ⟨⟨hidl', isHomogeneousIdeal_zero_of_isCoherentIdeal F.G hidl', ?_⟩, ?_⟩
  · rw [hpπ, ← hsp]
    rintro _ ⟨x, rfl⟩
    rw [pullback_pointSpace_idealOfSheaf]
    exact idealOfSheaf_subset_radicalIn_of_support_subset M hJs x
  · simp only [hpI]
    rw [hpπ, ← hsp, ← hsp']
    rintro _ ⟨w, rfl⟩
    have hoff : ∀ w, (1 : K) ∈ pullback M.pointSpace (M.idealOfSheaf P) (M'.point w) → M'.point w ∈ M.pointSpace := by
      intro w h1
      have h3 := FunctionFieldModels.NormalizedBlowupModel.PullbackPrincipality.one_mem_idealOfSheaf_of_one_mem_pullback M dominatedPointUnique pointIsLocal M' P (hd w) h1
      have hnP := (one_mem_idealOfSheaf_iff_not_mem_support M P _).1 h3
      exact ⟨ν.base w, (hoffJ w (fun hJ => hnP (hJs hJ))).symm⟩
    obtain ⟨q, V, -, hVu, hls⟩ := hlog
    obtain ⟨hsnc, hmem⟩ := h2 K S W M M' ν P e hC hd hn hinj he hoff m D hDe w ⟨q, V, hVu, hls w⟩
    refine ⟨fun _ => ⟨hsnc, fun i O hO O' hO' => ?_⟩, ?_, fun i => ?_⟩
    · have hOr : O ∈ Set.range e := hDe ▸ Set.mem_iUnion.2 ⟨i, hO.1⟩
      have hOr' : O' ∈ Set.range e := hDe ▸ Set.mem_iUnion.2 ⟨i, hO'.1⟩
      obtain ⟨a, rfl⟩ := hOr
      obtain ⟨b, rfl⟩ := hOr'
      by_contra hne
      have hab : a ≠ b := fun h => hne (h ▸ rfl)
      have h0 := hsep a b hab ⟨i, hO.1, hO'.1⟩
      have hw : w ∈ (strictTransforms ν (P.support : Set S) (fun j => closureOfPoint M (e j)) a : Set W) ∩
          strictTransforms ν (P.support : Set S) (fun j => closureOfPoint M (e j)) b := ⟨hmem a hO.2, hmem b hO'.2⟩
      rw [h0] at hw
      exact hw
    · exact isPrincipalAt_congr (idealOfSheafComapEqPullback_of_specAxioms k hB K S W M M' ν P hC hd w)
        ((isPrincipalAtIffStalkIdealIsPrincipal_of_specAxioms k hB K W M' (P.comap ν) w).2 (hCS W _ hPc w))
    · exact isPrincipalAt_congr (idealOfSheafComapEqPullback_of_specAxioms k hB K S W M M' ν (II i) hC hd w)
        ((isPrincipalAtIffStalkIdealIsPrincipal_of_specAxioms k hB K W M' ((II i).comap ν) w).2 (hCS W _ (hIc i) w))

end LogResolutionPrincipalBoundary

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
