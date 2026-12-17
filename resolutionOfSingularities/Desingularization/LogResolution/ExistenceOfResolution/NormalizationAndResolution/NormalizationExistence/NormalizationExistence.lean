import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimesSupplement
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.NormalizationExistence
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.isDomain_and_isIntegrallyClosed_integralClosure (A C : Type u) [CommRing A] [IsDomain A] [CommRing C] [Algebra A C]
    [IsFractionRing A C] :
    IsDomain (integralClosure A C) ∧ IsIntegrallyClosed (integralClosure A C) := by
  let _ : Field C := IsFractionRing.toField A
  have : Algebra.IsAlgebraic A C := IsLocalization.isAlgebraic C (nonZeroDivisors A)
  have hfr : IsFractionRing (integralClosure A C) C :=
    integralClosure.isFractionRing_of_algebraic (A := A) (L := C)
      (fun x hx => (IsFractionRing.injective A C) (by rw [hx, map_zero]))
  refine ⟨inferInstance, ?_⟩
  exact (isIntegrallyClosed_iff_isIntegrallyClosedIn C).mpr inferInstance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.bijective_algebraMap_integralClosure_of_isIntegrallyClosed (A C : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing C] [Algebra A C] [IsFractionRing A C] :
    Function.Bijective (algebraMap A (integralClosure A C)) := by
  let _ : Field C := IsFractionRing.toField A
  constructor
  · intro a b h
    apply IsFractionRing.injective A C
    exact congrArg Subtype.val h
  · intro x
    have hx : (x : C) ∈ (⊥ : Subalgebra A C) := by
      rw [← (IsIntegrallyClosed.integralClosure_eq_bot_iff (R := A) (K := C)).mpr ‹_›]
      exact x.2
    obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hx
    exact ⟨a, Subtype.ext ha⟩

variable (X : Scheme.{u}) [IsIntegral X]

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism : Spec X.functionField ⟶ X := X.fromSpecStalk (genericPoint X)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism_apply (p : Spec X.functionField) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).base p = genericPoint X := by
  have : p = IsLocalRing.closedPoint X.functionField := by
    apply PrimeSpectrum.ext
    have := p.isPrime
    exact (Ideal.eq_bot_of_prime _).trans (Ideal.eq_bot_of_prime _).symm
  subst this
  exact Scheme.fromSpecStalk_closedPoint

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPoint_mem_of_nonempty (U : X.Opens) (hne : (U : Set X).Nonempty) : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using hne)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.preimage_genericPointMorphism_eq_top (U : X.Opens) (hne : (U : Set X).Nonempty) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X) ⁻¹ᵁ U = ⊤ := by
  ext p
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPoint_mem_of_nonempty X U hne]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.isFractionRing_sections_functionField (U : X.Opens) (hU : IsAffineOpen U) (hne : (U : Set X).Nonempty) :
    letI := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).app U).hom.toAlgebra
    IsFractionRing Γ(X, U) Γ(Spec X.functionField, (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X) ⁻¹ᵁ U) := by
  have hξ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPoint_mem_of_nonempty X U hne
  have hpre := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.preimage_genericPointMorphism_eq_top X U hne
  have : Nonempty U := ⟨⟨_, hξ⟩⟩
  have h1 := functionField_isFractionRing_of_isAffineOpen X U hU
  let g : X.functionField ⟶ Γ(Spec X.functionField, (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X) ⁻¹ᵁ U) :=
    (Scheme.ΓSpecIso X.functionField).inv ≫
      (Spec X.functionField).presheaf.map (homOfLE le_top).op
  have : IsIso g := by
    have e : (homOfLE le_top : (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X) ⁻¹ᵁ U ⟶ ⊤) = eqToHom hpre := Subsingleton.elim _ _
    simp only [g, e]
    infer_instance
  have happ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).app U = X.presheaf.germ U _ hξ ≫ g := Scheme.fromSpecStalk_app hξ
  have h2 := (IsLocalization.isLocalization_iff_of_ringEquiv (nonZeroDivisors Γ(X, U))
    (asIso g).commRingCatIsoToRingEquiv).mp h1
  have key : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).app U).hom =
      (asIso g).commRingCatIsoToRingEquiv.toRingHom.comp (algebraMap Γ(X, U) X.functionField) := by
    rw [happ]; rfl
  rw [← key] at h2
  exact h2

variable [QuasiCompact (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X)] [QuasiSeparated (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.isDomain_and_isIntegrallyClosed_stalk_normalization (U : X.Opens) (hU : IsAffineOpen U) (x : (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).normalization)
    (hx : (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).fromNormalization.base x ∈ U) :
    IsDomain ((_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).normalization.presheaf.stalk x) ∧
      IsIntegrallyClosed ((_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).normalization.presheaf.stalk x) := by
  have hne : (U : Set X).Nonempty := ⟨_, hx⟩
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  have hV : IsAffineOpen ((_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).fromNormalization ⁻¹ᵁ U) := hU.preimage _
  let _ := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).app U).hom.toAlgebra
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.isFractionRing_sections_functionField X U hU hne
  obtain ⟨hd, hic⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.isDomain_and_isIntegrallyClosed_integralClosure Γ(X, U) Γ(Spec X.functionField, (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X) ⁻¹ᵁ U)
  let e := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).normalizationObjIso hU).commRingCatIsoToRingEquiv
  have : IsDomain Γ((_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).normalization, (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).fromNormalization ⁻¹ᵁ U) :=
    Function.Injective.isDomain e.toRingHom e.injective
  have : IsIntegrallyClosed Γ((_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).normalization, (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).fromNormalization ⁻¹ᵁ U) :=
    IsIntegrallyClosed.of_equiv e.symm
  let _alg := TopCat.Presheaf.algebra_section_stalk (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).normalization.presheaf
    (U := (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).fromNormalization ⁻¹ᵁ U) ⟨x, hx⟩
  have hloc := hV.isLocalization_stalk ⟨x, hx⟩
  refine ⟨inferInstance, ?_⟩
  exact isIntegrallyClosed_of_isLocalization
    (R := Γ((_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).normalization, (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).fromNormalization ⁻¹ᵁ U))
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).normalization.presheaf.stalk x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.isIntegrallyClosed_sections_of_stalks {Y : Scheme.{u}} [IsIntegral Y] (V : Y.Opens) (hV : IsAffineOpen V)
    (hne : (V : Set Y).Nonempty) (h : ∀ x ∈ V, IsIntegrallyClosed (Y.presheaf.stalk x)) :
    IsIntegrallyClosed Γ(Y, V) := by
  have : Nonempty V := ⟨⟨_, hne.some_mem⟩⟩
  refine IsIntegrallyClosed.of_localization_maximal fun p _ hp => ?_
  let y : PrimeSpectrum Γ(Y, V) := ⟨p, hp.isPrime⟩
  have hy : hV.fromSpec y ∈ V := by
    have hr : hV.fromSpec y ∈ Set.range hV.fromSpec := ⟨y, rfl⟩
    rwa [hV.range_fromSpec] at hr
  let _alg := TopCat.Presheaf.algebra_section_stalk Y.presheaf (U := V) ⟨hV.fromSpec y, hy⟩
  have hloc : IsLocalization.AtPrime (Y.presheaf.stalk (hV.fromSpec y)) p :=
    hV.isLocalization_stalk' y hy
  have := h _ hy
  exact IsIntegrallyClosed.of_equiv (IsLocalization.algEquiv p.primeCompl
    (Y.presheaf.stalk (hV.fromSpec y)) (Localization.AtPrime p)).toRingEquiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.isIso_fromNormalization_restrict_of_isIntegrallyClosed (V : X.Opens) (hV : IsAffineOpen V) (hne : (V : Set X).Nonempty)
    (hic : IsIntegrallyClosed Γ(X, V)) : IsIso ((_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).fromNormalization ∣_ V) := by
  have : Nonempty V := ⟨⟨_, hne.some_mem⟩⟩
  let _ := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).app V).hom.toAlgebra
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.isFractionRing_sections_functionField X V hV hne
  have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.bijective_algebraMap_integralClosure_of_isIntegrallyClosed Γ(X, V) Γ(Spec X.functionField, (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X) ⁻¹ᵁ V)
  have happ : IsIso ((_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).fromNormalization.app V) := by
    rw [(_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).fromNormalization_app hV]
    have : IsIso (CommRingCat.ofHom (algebraMap Γ(X, V)
        (integralClosure Γ(X, V) Γ(Spec X.functionField, (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X) ⁻¹ᵁ V)))) := by
      rw [ConcreteCategory.isIso_iff_bijective]; exact hb
    infer_instance
  have : IsAffine ((_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).fromNormalization ⁻¹ᵁ V) := hV.preimage _
  have : IsAffine V := hV
  have htop : IsIso ((_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).fromNormalization ∣_ V).appTop := by
    rw [morphismRestrict_appTop]
    have h' : ∀ W, W = V → IsIso ((_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).fromNormalization.app W) := by
      rintro W rfl; exact happ
    have := h' _ V.ι_image_top
    refine @IsIso.comp_isIso _ _ _ _ _ _ _ this ?_
    exact ((Scheme.Hom.normalization (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X)).presheaf.mapIso
      (eqToIso (image_morphismRestrict_preimage _ _ _)).op).isIso_hom
  have e := Scheme.isoSpec_hom_naturality ((_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).fromNormalization ∣_ V)
  have : IsIso (((_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).fromNormalization ∣_ V) ≫ (V : Scheme.{u}).isoSpec.hom) := by
    rw [← e]; infer_instance
  exact IsIso.of_isIso_comp_right _ (V : Scheme.{u}).isoSpec.hom

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.normalizationExists : _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExists.{u} := by
  intro X _ _ _ hU
  obtain ⟨U₀, ⟨x₀, hx₀⟩, hU₀⟩ := hU
  have : QuasiCompact (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X) := by
    refine MorphismProperty.of_postcomp (W := @QuasiCompact) (W' := @QuasiSeparated) (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X)
      (terminal.from X) ((quasiSeparatedSpace_iff_quasiSeparated X).mp inferInstance) ?_
    rw [terminal.comp_from]
    exact (compactSpace_iff_quasiCompact _).mp inferInstance
  have : QuasiSeparated (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X) := by
    have : QuasiSeparated (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X ≫ terminal.from X) := by
      rw [terminal.comp_from]
      exact (quasiSeparatedSpace_iff_quasiSeparated _).mp inferInstance
    exact QuasiSeparated.of_comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X) (terminal.from X)
  obtain ⟨_, ⟨V, hV, rfl⟩, hx₀V, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx₀ U₀.isOpen
  have hne : (V : Set X).Nonempty := ⟨x₀, hx₀V⟩
  refine ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).normalization, (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).fromNormalization, inferInstance, ?_, inferInstance, ?_⟩
  · intro x
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).fromNormalization.base x)) isOpen_univ
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.isDomain_and_isIntegrallyClosed_stalk_normalization X W hW x hxW
  · refine ⟨V, V.isOpen.dense hne, ?_,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.isIso_fromNormalization_restrict_of_isIntegrallyClosed X V hV hne (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.isIntegrallyClosed_sections_of_stalks V hV hne fun x hx => hU₀ x (hVU hx))⟩
    let p : Spec X.functionField := IsLocalRing.closedPoint _
    refine ((_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).fromNormalization ⁻¹ᵁ V).isOpen.dense ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).toNormalization.base p, ?_⟩
    show (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).fromNormalization.base ((_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism X).toNormalization.base p) ∈ V
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPointMorphism_apply]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.genericPoint_mem_of_nonempty X V hne

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.NormalizationExistence
