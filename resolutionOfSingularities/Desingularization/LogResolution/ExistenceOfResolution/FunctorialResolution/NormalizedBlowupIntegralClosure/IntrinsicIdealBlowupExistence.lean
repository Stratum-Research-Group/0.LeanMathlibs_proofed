import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.BlowupCompositionOfPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureUnderRingMaps.IntegralClosureUnderRingMaps
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ConductorPow
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ConductorPowSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntrinsicIdealBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntrinsicIdealBlowupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBlowupExistence
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.exists_isBlowup_intrinsic_ideal_of_normalizedBlowup (hNP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.NormalizationBlowupIntegralClosurePow.{u}) (hNC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.NormalizationEquivIntegralClosure.{u})
    {S X : Scheme.{u}} [IsNoetherian S] [IsReduced S] (π : X ⟶ S) (K I₀ : S.IdealSheafData)
    (hK : IsNowhereDense (K.support : Set S)) (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π K)
    (hEC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I₀.comap π))
    (hnn : ∀ x : S, ¬ (IsDomain (S.presheaf.stalk x) ∧ IsIntegrallyClosed (S.presheaf.stalk x)) →
      x ∈ I₀.support)
    (hKI : (K.support : Set S) ⊆ I₀.support)
    (hfin : ∀ U : S.affineOpens,
      Module.Finite Γ(S, U.1) (integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1)))) :
    ∃ (a : S.IdealSheafData) (s d : ℕ), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π a ∧ I₀ ^ s * K ^ d ≤ a ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.IsIntrinsicIdeal a I₀ K s d := by
  obtain ⟨hqc, hqs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.quasiCompact_and_quasiSeparated_of_isNormalizedBlowup hπ
  obtain ⟨d, hd⟩ := hNP S X π K hK hπ
  obtain ⟨J, hJ, hJbl⟩ := hd d le_rfl
  obtain ⟨s, hs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.exists_pow_comap_ideal_sections_mem_range_app hNC S X π K I₀ hK hπ hnn hfin
  let ν := π.fromNormalization
  let P : π.normalization.IdealSheafData := (I₀.comap ν) ^ s * J
  let a : S.IdealSheafData := P.map ν
  let V : S.affineOpens → π.normalization.affineOpens := fun U => ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩
  have hPV : ∀ U, P.ideal (V U) = (I₀.ideal U).map (ν.app U.1).hom ^ s * J.ideal (V U) := by
    intro U
    show ((I₀.comap ν).ideal (V U)) ^ s * J.ideal (V U) = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ideal_comap_preimage_eq_map]
  have hJV : ∀ U, J.ideal (V U) = Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure ((K.ideal U).map (ν.app U.1).hom ^ d)) := by
    intro U
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ideal_comap_preimage_eq_map, ← hJ (V U), Ideal.span_eq]
  have haU : ∀ U, a.ideal U = (P.ideal (V U)).comap (ν.app U.1).hom := fun U =>
    Scheme.IdealSheafData.ideal_map_of_isAffineHom P ν U
  have hPr : ∀ U, ∀ y ∈ P.ideal (V U), ∃ x, (ν.app U.1).hom x = y := by
    intro U y hy
    have hy' : y ∈ ((I₀.comap ν) ^ s).ideal (V U) * J.ideal (V U) := hy
    have hy'' : y ∈ ((I₀.comap ν) ^ s).ideal (V U) :=
      (Submodule.mem_inf.mp (Ideal.mul_le_inf hy')).1
    exact hs U y hy''
  have hprod : a.comap ν = P := by
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top V ?_ ?_
    · show ⨆ U : S.affineOpens, ν ⁻¹ᵁ U.1 = ⊤
      rw [← Scheme.Hom.preimage_iSup, AlgebraicGeometry.iSup_affineOpens_eq_top S, Scheme.Hom.preimage_top]
    · intro U
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ideal_comap_preimage_eq_map, haU]
      refine le_antisymm Ideal.map_comap_le fun y hy => ?_
      obtain ⟨x, rfl⟩ := hPr U y hy
      exact Ideal.mem_map_of_mem _ (Ideal.mem_comap.mpr hy)
  have hmod : ∀ U : S.affineOpens, ∀ y ∈ (a.comap ν).ideal ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩,
      ∃ x ∈ a.ideal U, (ν.app U.1).hom x = y := by
    intro U y hy
    rw [hprod] at hy
    obtain ⟨x, rfl⟩ := hPr U y hy
    exact ⟨x, by rw [haU]; exact Ideal.mem_comap.mpr hy, rfl⟩
  have hinj : ∀ U : S.affineOpens, Function.Injective (ν.app U.1).hom := by
    intro U x y hxy
    obtain ⟨φ, hφ'⟩ := hNC S X π K hK hπ U
    have hφ : ∀ x, φ ((ν.app U.1).hom x) = algebraMap _ _ x := hφ'
    have h := congrArg (fun t => ((φ t : integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1))) :
      FractionRing Γ(S, U.1))) hxy
    rw [hφ, hφ] at h
    exact IsFractionRing.injective Γ(S, U.1) (FractionRing Γ(S, U.1)) h
  have hbl := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.isBlowup_comp_of_comap_eq_pow_mul S π.normalization X ν π.toNormalization J I₀ a s hinj hmod hprod hJbl
    (by rwa [Scheme.Hom.toNormalization_fromNormalization])
  rw [Scheme.Hom.toNormalization_fromNormalization] at hbl
  refine ⟨a, s, d, hbl, ?_, ?_⟩
  · refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
    show I₀.ideal U ^ s * K.ideal U ^ d ≤ a.ideal U
    rw [haU, ← Ideal.map_le_iff_le_comap, Ideal.map_mul, Ideal.map_pow, Ideal.map_pow, hPV]
    refine Ideal.mul_mono_right fun y hy => ?_
    rw [hJV]
    exact Ideal.subset_span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureUnderRingMaps.mem_integralClosure_of_mem _ hy)
  · intro U
    obtain ⟨φ, hφ'⟩ := hNC S X π K hK hπ U
    have hφ : ∀ x, φ ((ν.app U.1).hom x) = algebraMap _ _ x := hφ'
    have hcomp : algebraMap Γ(S, U.1) (integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1))) =
        (φ : _ →+* _).comp (ν.app U.1).hom := RingHom.ext fun x => (hφ x).symm
    have hT : (I₀.ideal U).map (algebraMap Γ(S, U.1) (integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1)))) ^ s *
        Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure ((K.ideal U).map
          (algebraMap Γ(S, U.1) (integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1)))) ^ d)) =
        (P.ideal (V U)).map (φ : _ →+* _) := by
      have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureUnderRingMaps.map_comp_pow_mul_span_integralClosure (ν.app U.1).hom φ (I₀.ideal U) (K.ideal U) s d (J.ideal (V U)) (hJV U)
      rw [← hcomp] at h
      rw [hPV]
      exact h
    ext x
    have e1 : x ∈ (a.ideal U : Set Γ(S, U.1)) ↔ (ν.app U.1).hom x ∈ P.ideal (V U) := by
      rw [haU]; rfl
    have e2 : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.intrinsicSections (I₀.ideal U) (K.ideal U) s d ↔
        algebraMap Γ(S, U.1) (integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1))) x ∈
          (P.ideal (V U)).map (φ : _ →+* _) := by
      rw [← hT]; rfl
    refine e1.trans (Iff.trans ?_ e2.symm)
    rw [Ideal.map_comap_of_equiv, Ideal.mem_comap, ← hφ]
    simp

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBlowupExistence
