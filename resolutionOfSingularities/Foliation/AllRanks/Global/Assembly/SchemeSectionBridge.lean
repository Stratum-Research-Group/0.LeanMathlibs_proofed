import Foliation.AllRanks.Global.Assembly.TangentTransferFromStalk
import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank

open AlgebraicGeometry CategoryTheory Foliation.Statement RationalCharts Foliation.AllRanks.Local.GoodLocus

set_option linter.style.haveILetI false

universe u

namespace Foliation.AllRanks.Global.Assembly

variable {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k))

noncomputable def sectionSubalgebra (U : X.Opens) [Nonempty U] :
    letI := functionFieldAlgebra f; Subalgebra k X.functionField :=
  letI := functionFieldAlgebra f
  { toSubsemiring := (X.germToFunctionField U).hom.rangeS
    algebraMap_mem' := by
      intro c
      refine ⟨X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op (globalSectionsHom f c), ?_⟩
      show (X.presheaf.germ U (genericPoint X) _) (X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op
        (globalSectionsHom f c)) = (X.presheaf.germ ⊤ (genericPoint X) _) (globalSectionsHom f c)
      exact TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE le_top : U ⟶ ⊤) _ _ _ }

theorem mem_sectionSubalgebra (U : X.Opens) [Nonempty U] (z : X.functionField) :
    z ∈ (letI := functionFieldAlgebra f; sectionSubalgebra f U) ↔ ∃ s : Γ(X, U), X.germToFunctionField U s = z :=
  Iff.rfl

noncomputable def sectionToSubalgebra (U : X.Opens) [Nonempty U] (s : Γ(X, U)) :
    (letI := functionFieldAlgebra f; sectionSubalgebra f U) :=
  ⟨X.germToFunctionField U s, s, rfl⟩

theorem sectionToSubalgebra_surjective (U : X.Opens) [Nonempty U] (z : (letI := functionFieldAlgebra f; sectionSubalgebra f U)) :
    ∃ s, sectionToSubalgebra f U s = z := by
  obtain ⟨s, hs⟩ := z.2
  exact ⟨s, Subtype.ext hs⟩

theorem sectionSubalgebra_exists_div (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] (z : X.functionField) :
    letI := functionFieldAlgebra f
    ∃ a ∈ sectionSubalgebra f U, ∃ b ∈ sectionSubalgebra f U, b ≠ 0 ∧ z = a / b := by
  letI := functionFieldAlgebra f
  haveI := functionField_isFractionRing_of_isAffineOpen X U hU
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Γ(X, U)) z
  refine ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, ?_, rfl⟩
  intro h
  have h0 : b = 0 := (X.germToFunctionField_injective U) (by
    rw [map_zero]; exact h)
  exact nonZeroDivisors.ne_zero hb h0

theorem sectionSubalgebra_fg [LocallyOfFiniteType f] (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    letI := functionFieldAlgebra f; (sectionSubalgebra f U).FG := by
  letI := functionFieldAlgebra f
  have H := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f ‹_› ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩
    (by simp)
  let φ : k →+* Γ(X, U) := (f.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  have hφ : φ.FiniteType := RingHom.FiniteType.comp H (RingHom.FiniteType.of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2)
  letI : Algebra k Γ(X, U) := φ.toAlgebra
  haveI : Algebra.FiniteType k Γ(X, U) := hφ
  let ι : Γ(X, U) →ₐ[k] X.functionField :=
    { (X.germToFunctionField U).hom with
      commutes' := by
        intro c
        show (X.presheaf.germ U (genericPoint X) _) ((f.appLE ⊤ U (by simp)).hom
          ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)) =
          (X.presheaf.germ ⊤ (genericPoint X) _) (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))
        show (X.presheaf.germ U (genericPoint X) _) (X.presheaf.map (homOfLE (by simp : U ≤ f ⁻¹ᵁ ⊤)).op
          (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))) = _
        exact TopCat.Presheaf.germ_res_apply X.presheaf _ _ _ _ }
  have hrange : (sectionSubalgebra f U) = ι.range := by
    ext z
    rw [AlgHom.mem_range]
    exact Iff.rfl
  rw [hrange, ← Algebra.map_top]
  exact (Algebra.FiniteType.out).map ι

theorem sectionSubalgebra_le_stalkSubalgebra (U : X.Opens) [Nonempty U] (y : X) (hy : y ∈ U) :
    letI := functionFieldAlgebra f
    sectionSubalgebra f U ≤ Curves.GaloisCharts.stalkSubalgebra f y := by
  letI := functionFieldAlgebra f
  rintro _ ⟨s, rfl⟩
  exact ⟨X.presheaf.germ U y hy s, Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hy s⟩

noncomputable def stalkEquivLocalSubalgebra (y : X) :
    letI := functionFieldAlgebra f
    letI := stalkAlgebra f y
    X.presheaf.stalk y ≃ₐ[k] Curves.GaloisCharts.stalkSubalgebra f y :=
  letI := functionFieldAlgebra f
  letI := stalkAlgebra f y
  have hcomm : ∀ c : k, algebraMap (X.presheaf.stalk y) X.functionField (algebraMap k _ c) =
      algebraMap k X.functionField c := by
    intro c
    have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    exact Scheme.algebraMap_germ_eq_germToFunctionField (X := X) (U := ⊤) trivial _
  let g : X.presheaf.stalk y →ₐ[k] X.functionField :=
    { (algebraMap (X.presheaf.stalk y) X.functionField) with commutes' := hcomm }
  let g' : X.presheaf.stalk y →ₐ[k] Curves.GaloisCharts.stalkSubalgebra f y :=
    g.codRestrict (Curves.GaloisCharts.stalkSubalgebra f y) (fun a => ⟨a, rfl⟩)
  AlgEquiv.ofBijective g' ⟨fun a b h =>
    IsFractionRing.injective (X.presheaf.stalk y) X.functionField (congrArg Subtype.val h),
    by rintro ⟨_, a, rfl⟩; exact ⟨a, rfl⟩⟩

theorem stalkEquivLocalSubalgebra_apply (y : X) (a : X.presheaf.stalk y) :
    letI := functionFieldAlgebra f
    letI := stalkAlgebra f y
    ((stalkEquivLocalSubalgebra f y a : Curves.GaloisCharts.stalkSubalgebra f y) : X.functionField) =
      algebraMap (X.presheaf.stalk y) X.functionField a := rfl

instance instIsLocalRingStalkLocalSubalgebra (y : X) :
    IsLocalRing (letI := functionFieldAlgebra f; Curves.GaloisCharts.stalkSubalgebra f y) := by
  letI := functionFieldAlgebra f
  letI := stalkAlgebra f y
  exact IsLocalRing.of_surjective' ((stalkEquivLocalSubalgebra f y : X.presheaf.stalk y →+* Curves.GaloisCharts.stalkSubalgebra f y))
    (stalkEquivLocalSubalgebra f y).surjective

noncomputable def vanishingPrimeOfPoint (U : X.Opens) [Nonempty U] (y : X) (hy : y ∈ U) :
    Ideal (letI := functionFieldAlgebra f; sectionSubalgebra f U) :=
  letI := functionFieldAlgebra f
  (IsLocalRing.maximalIdeal (Curves.GaloisCharts.stalkSubalgebra f y)).comap (Subalgebra.inclusion (sectionSubalgebra_le_stalkSubalgebra f U y hy))

instance instIsPrimeVanishingPrimeOfPoint (U : X.Opens) [Nonempty U] (y : X) (hy : y ∈ U) : (vanishingPrimeOfPoint f U y hy).IsPrime := by
  letI := functionFieldAlgebra f
  unfold vanishingPrimeOfPoint
  exact Ideal.comap_isPrime _ _

theorem sectionToSubalgebra_mem_vanishingPrimeOfPoint_iff (U : X.Opens) [Nonempty U] (y : X) (hy : y ∈ U) (s : Γ(X, U)) :
    sectionToSubalgebra f U s ∈ vanishingPrimeOfPoint f U y hy ↔ y ∉ X.basicOpen s := by
  letI := functionFieldAlgebra f
  letI := stalkAlgebra f y
  rw [Scheme.mem_basicOpen X s y hy]
  unfold vanishingPrimeOfPoint
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have : Subalgebra.inclusion (sectionSubalgebra_le_stalkSubalgebra f U y hy) (sectionToSubalgebra f U s) =
      stalkEquivLocalSubalgebra f y (X.presheaf.germ U y hy s) := by
    apply Subtype.ext
    rw [stalkEquivLocalSubalgebra_apply, Scheme.algebraMap_germ_eq_germToFunctionField]
    rfl
  rw [this]
  exact not_congr (MulEquiv.isUnit_map (stalkEquivLocalSubalgebra f y).toMulEquiv)

theorem stalkSubalgebra_eq_subalgebraLocalization_vanishingPrime (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] (y : X) (hy : y ∈ U) :
    letI := functionFieldAlgebra f
    Curves.GaloisCharts.stalkSubalgebra f y = localizationAt (sectionSubalgebra f U) (vanishingPrimeOfPoint f U y hy) := by
  letI := functionFieldAlgebra f
  letI := stalkAlgebra f y
  apply le_antisymm
  · rintro z ⟨w, rfl⟩
    letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨y, hy⟩ : U)
    haveI := hU.isLocalization_stalk ⟨y, hy⟩
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl w
    have hab : w * X.presheaf.germ U y hy (b : Γ(X, U)) = X.presheaf.germ U y hy a := hab
    have hbu : IsUnit (X.presheaf.germ U y hy (b : Γ(X, U))) :=
      IsLocalization.map_units (X.presheaf.stalk y) b
    have hbQ : sectionToSubalgebra f U b ∉ vanishingPrimeOfPoint f U y hy := by
      rw [sectionToSubalgebra_mem_vanishingPrimeOfPoint_iff, not_not, Scheme.mem_basicOpen X _ y hy]
      exact hbu
    have hb0 : X.germToFunctionField U (b : Γ(X, U)) ≠ 0 := by
      intro h0
      have : (b : Γ(X, U)) = 0 := X.germToFunctionField_injective U (by rw [h0, map_zero])
      have hb := b.2
      rw [this] at hb
      exact hb (Ideal.zero_mem _)
    refine Algebra.subset_adjoin ⟨sectionToSubalgebra f U a, sectionToSubalgebra f U b, hbQ, ?_⟩
    show algebraMap (X.presheaf.stalk y) X.functionField w =
      X.germToFunctionField U a / X.germToFunctionField U b
    rw [eq_div_iff hb0, ← Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hy,
      ← Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hy, ← map_mul, hab]
  · apply Algebra.adjoin_le
    rintro z ⟨a, b, hb, rfl⟩
    have hbu : IsUnit (Subalgebra.inclusion (sectionSubalgebra_le_stalkSubalgebra f U y hy) b) := by
      by_contra h
      exact hb (by unfold vanishingPrimeOfPoint; rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; exact h)
    obtain ⟨c, hc⟩ := hbu.exists_right_inv
    have hc' : ((b : X.functionField)) * (c : X.functionField) = 1 := congrArg Subtype.val hc
    have hb0 : (b : X.functionField) ≠ 0 := left_ne_zero_of_mul_eq_one hc'
    have : (a : X.functionField) / (b : X.functionField) = (a : X.functionField) * (c : X.functionField) := by
      rw [div_eq_iff hb0, mul_assoc, mul_comm (c : X.functionField), hc', mul_one]
    rw [this]
    exact (Curves.GaloisCharts.stalkSubalgebra f y).mul_mem (sectionSubalgebra_le_stalkSubalgebra f U y hy a.2) c.2

section GG

variable (F : letI := functionFieldAlgebra f; Submodule X.functionField (Derivation k X.functionField X.functionField))

theorem conj_foliationStalk_mem_subringTangent (y : X) :
    letI := functionFieldAlgebra f
    letI := stalkAlgebra f y
    ∀ δ ∈ foliationStalk f F y, conjDerivation (stalkEquivLocalSubalgebra f y) δ ∈ foliationTangentSubmodule F (Curves.GaloisCharts.stalkSubalgebra f y) := by
  letI := functionFieldAlgebra f
  letI := stalkAlgebra f y
  rintro δ ⟨D, hD, hδ⟩
  refine ⟨D, hD, fun a => ?_⟩
  obtain ⟨b, rfl⟩ := (stalkEquivLocalSubalgebra f y).surjective a
  rw [conjDerivation_apply_map, stalkEquivLocalSubalgebra_apply, stalkEquivLocalSubalgebra_apply]
  exact hδ b

theorem conj_subringTangent_mem_foliationStalk (y : X) :
    letI := functionFieldAlgebra f
    letI := stalkAlgebra f y
    ∀ δ' ∈ foliationTangentSubmodule F (Curves.GaloisCharts.stalkSubalgebra f y), conjDerivation (stalkEquivLocalSubalgebra f y).symm δ' ∈ foliationStalk f F y := by
  letI := functionFieldAlgebra f
  letI := stalkAlgebra f y
  rintro δ' ⟨D, hD, hδ'⟩
  refine ⟨D, hD, fun b => ?_⟩
  rw [conjDerivation_apply, AlgEquiv.symm_symm, ← stalkEquivLocalSubalgebra_apply f y, AlgEquiv.apply_symm_apply,
    ← stalkEquivLocalSubalgebra_apply f y]
  exact hδ' (stalkEquivLocalSubalgebra f y b)

theorem isFreeStronglyGoodStalk_iff_isFreeStronglyGoodAtSubring_stalkSubalgebra (y : X) :
    letI := functionFieldAlgebra f
    IsFreeStronglyGoodStalk f F y ↔ IsFreeStronglyGoodAtSubring F (Curves.GaloisCharts.stalkSubalgebra f y) := by
  letI := functionFieldAlgebra f
  letI := stalkAlgebra f y
  have h1 := conj_foliationStalk_mem_subringTangent f F y
  have h2 := conj_subringTangent_mem_foliationStalk f F y
  have h2' : ∀ δ' ∈ foliationTangentSubmodule F (Curves.GaloisCharts.stalkSubalgebra f y),
      conjDerivation (stalkEquivLocalSubalgebra f y).symm δ' ∈ foliationStalk f F y := h2
  have h1' : ∀ δ ∈ foliationStalk f F y, conjDerivation (stalkEquivLocalSubalgebra f y).symm.symm δ ∈
      foliationTangentSubmodule F (Curves.GaloisCharts.stalkSubalgebra f y) := by
    intro δ hδ; rw [AlgEquiv.symm_symm]; exact h1 δ hδ
  constructor
  · rintro ⟨hfr, hfi, hsg⟩
    exact ⟨inferInstance, (free_finite_of_conjDerivation _ h1 h2).1 hfr,
      (free_finite_of_conjDerivation _ h1 h2).2 hfi, isStronglyGood_of_conjDerivation _ h1 h2 hsg⟩
  · rintro ⟨_, hfr, hfi, hsg⟩
    exact ⟨(free_finite_of_conjDerivation _ h2' h1').1 hfr, (free_finite_of_conjDerivation _ h2' h1').2 hfi,
      isStronglyGood_of_conjDerivation _ h2' h1' hsg⟩

theorem isRegularLocalRing_stalk_iff_stalkSubalgebra (y : X) :
    letI := functionFieldAlgebra f
    IsRegularLocalRing (X.presheaf.stalk y) ↔ IsRegularLocalRing (Curves.GaloisCharts.stalkSubalgebra f y) := by
  letI := functionFieldAlgebra f
  letI := stalkAlgebra f y
  constructor
  · intro h; exact IsRegularLocalRing.of_ringEquiv (stalkEquivLocalSubalgebra f y).toRingEquiv
  · intro h; exact IsRegularLocalRing.of_ringEquiv (stalkEquivLocalSubalgebra f y).toRingEquiv.symm

end GG

end Foliation.AllRanks.Global.Assembly
