import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationIsoOverNormalLocus.NormalizationIsoOverNormalLocus
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationIsoOverNormalLocus.bijective_of_isIntegral_of_comp_fractionRing {A B K L : Type*} [CommRing A] [IsDomain A] [CommRing B] [Field K]
    [Field L] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A]
    (φ : A →+* B) (hφ : φ.IsIntegral) (j : B →+* L) (hj : Function.Injective j)
    (θ : K →+* L) (hθ : Function.Surjective θ)
    (h : θ.comp (algebraMap A K) = j.comp φ) : Function.Bijective φ := by
  have hθi : Function.Injective θ := θ.injective
  have hpt : ∀ a, θ (algebraMap A K a) = j (φ a) := fun a => by
    simpa using congrArg (fun f : A →+* L => f a) h
  constructor
  · intro a b hab
    apply IsFractionRing.injective A K
    apply hθi
    rw [hpt, hpt, hab]
  · intro b
    obtain ⟨k, hk⟩ := hθ (j b)
    obtain ⟨p, hpm, hp⟩ := hφ b
    have hint : IsIntegral A k := by
      refine ⟨p, hpm, ?_⟩
      apply hθi
      rw [Polynomial.hom_eval₂, h, hk, ← Polynomial.hom_eval₂, hp, map_zero, map_zero]
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    exact ⟨a, hj (by rw [← hpt, ha, hk])⟩

variable {X' X : Scheme.{u}}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationIsoOverNormalLocus.exists_preimage_of_isIso_restrict (ν : X' ⟶ X) (V : X.Opens) [IsIso (ν ∣_ V)] (x : X)
    (hx : x ∈ V) : ∃ x' : X', ν x' = x := by
  obtain ⟨y, hy⟩ := (ν ∣_ V).surjective ⟨x, hx⟩
  exact ⟨y.1, by rw [← morphismRestrict_base_coe, hy]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationIsoOverNormalLocus.map_genericPoint_of_isBirational [IsIntegral X] [IsIntegral X'] (ν : X' ⟶ X) (hν : _root_.Desingularization.LogResolution.ExistenceOfResolution.IsBirational ν) :
    ν (genericPoint X') = genericPoint X := by
  obtain ⟨V, hVd, -, hiso⟩ := hν
  have hgen : IsGenericPoint (ν (genericPoint X')) (⊤ : Set X) := by
    show closure {ν (genericPoint X')} = ⊤
    apply Set.eq_univ_of_univ_subset
    rw [← hVd.closure_eq]
    apply closure_minimal _ isClosed_closure
    intro x hx
    obtain ⟨x', rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationIsoOverNormalLocus.exists_preimage_of_isIso_restrict ν V x hx
    exact specializes_iff_mem_closure.mp
      (((genericPoint_spec X').specializes (Set.mem_univ x')).map ν.continuous)
  exact hgen.eq (genericPoint_spec X)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationIsoOverNormalLocus.isIso_stalkMap_genericPoint_of_isBirational [IsIntegral X'] (ν : X' ⟶ X) (hν : _root_.Desingularization.LogResolution.ExistenceOfResolution.IsBirational ν) :
    IsIso (ν.stalkMap (genericPoint X')) := by
  obtain ⟨V, -, hVd', hiso⟩ := hν
  obtain ⟨z, hz⟩ := hVd'.nonempty
  have hmem : genericPoint X' ∈ ν ⁻¹ᵁ V :=
    ((genericPoint_spec X').mem_open_set_iff (ν ⁻¹ᵁ V).isOpen).mpr ⟨z, Set.mem_univ _, hz⟩
  have := (MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (morphismRestrictStalkMap ν V ⟨_, hmem⟩)
  exact this.mp (((isIso_iff_isIso_stalkMap _).mp hiso).2 ⟨_, hmem⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationIsoOverNormalLocus.isIntegrallyClosed_sections_of_stalks [IsIntegral X] (W : X.Opens) (hW : IsAffineOpen W) [Nonempty W]
    (hn : ∀ x ∈ W, IsIntegrallyClosed (X.presheaf.stalk x)) : IsIntegrallyClosed Γ(X, W) := by
  refine IsIntegrallyClosed.of_localization_maximal fun P _ hP => ?_
  let y : Spec Γ(X, W) := (⟨P, hP.isPrime⟩ : PrimeSpectrum Γ(X, W))
  have hy : hW.fromSpec y ∈ W := by
    have h1 : hW.fromSpec y ∈ Set.range hW.fromSpec := ⟨y, rfl⟩
    rwa [hW.range_fromSpec] at h1
  letI alg : Algebra Γ(X, W) (X.presheaf.stalk (hW.fromSpec y)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hW.fromSpec y, hy⟩
  haveI hloc : IsLocalization.AtPrime (X.presheaf.stalk (hW.fromSpec y)) y.asIdeal :=
    hW.isLocalization_stalk' y hy
  haveI := hn _ hy
  change IsIntegrallyClosed (Localization.AtPrime y.asIdeal)
  exact IsIntegrallyClosed.of_equiv (IsLocalization.algEquiv y.asIdeal.primeCompl
    (X.presheaf.stalk (hW.fromSpec y)) (Localization.AtPrime y.asIdeal)).toRingEquiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationIsoOverNormalLocus.isIso_app_of_isAffineOpen_of_normal [IsIntegral X] [IsIntegral X'] (ν : X' ⟶ X) [IsIntegralHom ν] (hν : _root_.Desingularization.LogResolution.ExistenceOfResolution.IsBirational ν)
    (W : X.Opens) (hW : IsAffineOpen W) [Nonempty W]
    (hn : ∀ x ∈ W, IsIntegrallyClosed (X.presheaf.stalk x)) : IsIso (ν.app W) := by
  have hgen := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationIsoOverNormalLocus.map_genericPoint_of_isBirational ν hν
  have hηW : genericPoint X' ∈ ν ⁻¹ᵁ W := by
    show ν (genericPoint X') ∈ W
    rw [hgen]
    obtain ⟨w⟩ := ‹Nonempty W›
    exact ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr ⟨w.1, Set.mem_univ _, w.2⟩
  haveI : Nonempty (ν ⁻¹ᵁ W) := ⟨⟨_, hηW⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen X W hW
  haveI : IsIntegrallyClosed Γ(X, W) := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationIsoOverNormalLocus.isIntegrallyClosed_sections_of_stalks W hW hn
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationIsoOverNormalLocus.isIso_stalkMap_genericPoint_of_isBirational ν hν
  let e := X.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)
  have hsp : ν (genericPoint X') ⤳ genericPoint X := (Inseparable.of_eq hgen).specializes
  have he : e.hom = X.presheaf.stalkSpecializes hsp := TopCat.Presheaf.stalkCongr_hom _ _
  let θ : X.functionField ⟶ X'.functionField := e.hom ≫ ν.stalkMap (genericPoint X')
  have hθ : Function.Surjective θ.hom :=
    (ConcreteCategory.isIso_iff_bijective θ).mp inferInstance |>.2
  rw [ConcreteCategory.isIso_iff_bijective]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationIsoOverNormalLocus.bijective_of_isIntegral_of_comp_fractionRing (K := X.functionField) (ν.app W).hom (ν.isIntegral_app W hW)
    (X'.germToFunctionField (ν ⁻¹ᵁ W)).hom (X'.germToFunctionField_injective _) θ.hom hθ ?_
  rw [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
  congr 1
  show X.presheaf.germ W (genericPoint X) _ ≫ e.hom ≫ ν.stalkMap (genericPoint X') =
    ν.app W ≫ X'.presheaf.germ (ν ⁻¹ᵁ W) (genericPoint X') hηW
  rw [he, TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationIsoOverNormalLocus.isIso_restrict_of_isAffineOpen_of_normal [IsIntegral X] [IsIntegral X'] (ν : X' ⟶ X) [IsIntegralHom ν]
    (hν : _root_.Desingularization.LogResolution.ExistenceOfResolution.IsBirational ν) (W : X.Opens) (hW : IsAffineOpen W) [Nonempty W]
    (hn : ∀ x ∈ W, IsIntegrallyClosed (X.presheaf.stalk x)) : IsIso (ν ∣_ W) := by
  haveI : IsAffine W := hW
  haveI : IsAffine (ν ⁻¹ᵁ W) := hW.preimage ν
  have hA : IsIso (ν.app W) := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationIsoOverNormalLocus.isIso_app_of_isAffineOpen_of_normal ν hν W hW hn
  haveI : IsIso (ν ∣_ W).appTop := by
    rw [morphismRestrict_appTop]
    refine IsIso.comp_isIso' ?_ (Functor.map_isIso _ _)
    have hT : W.ι ''ᵁ ⊤ = W := Scheme.Opens.ι_image_top W
    have key : ∀ W' : X.Opens, W' = W → IsIso (ν.app W') := by rintro _ rfl; exact hA
    exact key _ hT
  exact (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms _)
    (arrowIsoSpecΓOfIsAffine (ν ∣_ W))).mpr (inferInstanceAs (IsIso (Spec.map (ν ∣_ W).appTop)))

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.normalizationIsIsoOverNormalLocus : _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationIsIsoOverNormalLocus.{u} := by
  intro X' X _ ν hN U hU
  obtain ⟨hX', -, hI, hB⟩ := hN
  haveI := hX'
  rw [← MorphismProperty.isomorphisms.iff]
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme) fun x => ?_
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
    (U.toScheme).isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  refine ⟨W, hxW, ?_⟩
  refine (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
    (morphismRestrictRestrict ν U W)).mpr ?_
  have hW' : IsAffineOpen (U.ι ''ᵁ W) := hW.image_of_isOpenImmersion U.ι
  haveI : Nonempty (U.ι ''ᵁ W) := ⟨⟨U.ι x, ⟨x, hxW, rfl⟩⟩⟩
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationIsoOverNormalLocus.isIso_restrict_of_isAffineOpen_of_normal ν hB _ hW' (fun y hy => by
    obtain ⟨z, -, rfl⟩ := hy
    exact hU _ z.2)

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationIsoOverNormalLocus.NormalizationIsoOverNormalLocus
