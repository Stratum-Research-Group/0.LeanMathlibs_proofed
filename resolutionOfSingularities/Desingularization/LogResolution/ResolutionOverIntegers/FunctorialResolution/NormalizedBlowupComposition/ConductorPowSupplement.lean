import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IdealSectionsFromBase.IdealSectionsFromBase
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureUnderRingMaps.IntegralClosureUnderRingMaps
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ConductorPow
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChangeSupplement
namespace Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ConductorPowSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IdealSectionsFromBase.exists_forall_ge_idealSectionsComeFromBase_pow (hNC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.NormalizationEquivIntegralClosure.{u}) {S X : Scheme.{u}} [IsNoetherian S] [IsReduced S]
    (π : X ⟶ S) [QuasiCompact π] [QuasiSeparated π] (K I₀ : S.IdealSheafData)
    (hK : IsNowhereDense (K.support : Set S)) (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π K)
    (hnn : ∀ x : S, ¬ (IsDomain (S.presheaf.stalk x) ∧ IsIntegrallyClosed (S.presheaf.stalk x)) →
      x ∈ I₀.support)
    (U : S.affineOpens) [Module.Finite Γ(S, U.1) (integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1)))] :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IdealSectionsFromBase.IdealSectionsComeFromBase π.fromNormalization ((I₀.comap π.fromNormalization) ^ s) U := by
  have : IsNoetherianRing Γ(S, U.1) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨φ, hφ⟩ := hNC S X π K hK hπ U
  have hloc : ∀ p : Ideal Γ(S, U.1), p.IsPrime → ¬ I₀.ideal U ≤ p →
      ∀ b : integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1)),
        ∃ t ∉ p, ∃ a, t • b = algebraMap Γ(S, U.1) (integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1))) a := by
    intro p hp hIp b
    let y : PrimeSpectrum Γ(S, U.1) := ⟨p, hp⟩
    have hx : U.2.fromSpec y ∈ U.1 := by
      have h0 : U.2.fromSpec y ∈ Set.range U.2.fromSpec := Set.mem_range_self y
      rw [U.2.range_fromSpec] at h0
      exact h0
    have hxI : U.2.fromSpec y ∉ I₀.support := by
      rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hx, Scheme.mem_zeroLocus_iff]
      obtain ⟨f, hfI, hfp⟩ := Set.not_subset.1 hIp
      intro h
      apply h f hfI
      show y ∈ U.2.fromSpec ⁻¹ᵁ S.basicOpen f
      rw [U.2.fromSpec_preimage_basicOpen]
      exact hfp
    obtain ⟨hdom, hic⟩ : IsDomain (S.presheaf.stalk (U.2.fromSpec y)) ∧
        IsIntegrallyClosed (S.presheaf.stalk (U.2.fromSpec y)) := by
      by_contra hc
      exact hxI (hnn _ hc)
    exact @_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IdealSectionsFromBase.exists_smul_mem_range_of_isIntegrallyClosed _ _ (S.presheaf.stalk (U.2.fromSpec y)) _
      (TopCat.Presheaf.algebra_section_stalk S.presheaf ⟨U.2.fromSpec y, hx⟩) p hp
      (U.2.isLocalization_stalk' y hx) hdom hic b
  obtain ⟨s₀, hs₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IdealSectionsFromBase.exists_pow_le_conductor (I₀.ideal U) hloc
  refine ⟨s₀, fun s hs y hy => ?_⟩
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IdealSectionsFromBase.ideal_comap_preimage_eq_map] at hy
  have hy' : y ∈ ((I₀.ideal U).map (π.fromNormalization.app U.1).hom) ^ s₀ :=
    Ideal.pow_le_pow_right hs hy
  have h1 := Ideal.mem_map_of_mem φ.toRingHom hy'
  rw [Ideal.map_pow, Ideal.map_map] at h1
  have hcomp : φ.toRingHom.comp (π.fromNormalization.app U.1).hom =
      algebraMap Γ(S, U.1) (integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1))) := RingHom.ext hφ
  rw [hcomp] at h1
  obtain ⟨x, hx⟩ := hs₀ _ h1
  refine ⟨x, φ.injective ?_⟩
  rw [hφ, hx]
  rfl

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.exists_pow_comap_ideal_sections_mem_range_app (hNC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.NormalizationEquivIntegralClosure.{u}) (S X : Scheme.{u}) [IsNoetherian S] [IsReduced S]
    (π : X ⟶ S) [QuasiCompact π] [QuasiSeparated π] (K I₀ : S.IdealSheafData)
    (hK : IsNowhereDense (K.support : Set S)) (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π K)
    (hnn : ∀ x : S, ¬ (IsDomain (S.presheaf.stalk x) ∧ IsIntegrallyClosed (S.presheaf.stalk x)) →
      x ∈ I₀.support)
    (hfin : ∀ U : S.affineOpens,
      Module.Finite Γ(S, U.1) (integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1)))) :
    ∃ s : ℕ, ∀ U : S.affineOpens,
      ∀ y ∈ ((I₀.comap π.fromNormalization) ^ s).ideal
          ⟨π.fromNormalization ⁻¹ᵁ U.1, U.2.preimage π.fromNormalization⟩,
        ∃ x, (π.fromNormalization.app U.1).hom x = y := by
  choose s₀ hs₀ using fun U : S.affineOpens => haveI := hfin U; _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IdealSectionsFromBase.exists_forall_ge_idealSectionsComeFromBase_pow hNC π K I₀ hK hπ hnn U
  have hcov : ∀ x : S, ∃ U : S.affineOpens, x ∈ U.1 := fun x => by
    have : x ∈ (⨆ U : S.affineOpens, U.1) := by rw [iSup_affineOpens_eq_top S]; trivial
    exact TopologicalSpace.Opens.mem_iSup.1 this
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun U : S.affineOpens => (U.1 : Set S))
    (fun U => U.1.isOpen) (fun x _ => Set.mem_iUnion.2 (hcov x))
  refine ⟨t.sup s₀, fun U => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IdealSectionsFromBase.idealSectionsComeFromBase_of_local π.fromNormalization
    ((I₀.comap π.fromNormalization) ^ t.sup s₀) U fun x _ => ?_⟩
  obtain ⟨V, hVt, hxV⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact ⟨V, hxV, hs₀ V _ (Finset.le_sup hVt)⟩

end

end Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ConductorPowSupplement
