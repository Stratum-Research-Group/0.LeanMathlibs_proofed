import Mathlib
import Desingularization.Statements

open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization

section

variable {X : Scheme.{u}}

lemma mem_singularLocus {x : X} : x ∈ singularLocus X ↔ ¬ IsRegularLocalRing (X.presheaf.stalk x) :=
  Iff.rfl

lemma primeIdealOf_fromSpec_eq {U : X.Opens} (hU : IsAffineOpen U) (y : PrimeSpectrum Γ(X, U))
    (hy : hU.fromSpec y ∈ U) : hU.primeIdealOf ⟨hU.fromSpec y, hy⟩ = y :=
  hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf _)

lemma isRegularLocalRing_stalk_iff {U : X.Opens} (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    IsRegularLocalRing (X.presheaf.stalk x) ↔
      IsRegularLocalRing (Localization.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal) := by
  have := hU.isLocalization_stalk ⟨x, hx⟩
  let := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  let e := IsLocalization.algEquiv (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (Localization.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal) (X.presheaf.stalk x)
  exact ⟨fun _ => IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv,
    fun _ => IsRegularLocalRing.of_ringEquiv e.toRingEquiv⟩

lemma isRegularLocalRing_stalk_fromSpec_iff {U : X.Opens} (hU : IsAffineOpen U)
    (y : PrimeSpectrum Γ(X, U)) :
    IsRegularLocalRing (X.presheaf.stalk (hU.fromSpec y)) ↔
      IsRegularLocalRing (Localization.AtPrime y.asIdeal) := by
  have hy : hU.fromSpec y ∈ U := hU.range_fromSpec.subset ⟨y, rfl⟩
  rw [isRegularLocalRing_stalk_iff hU _ hy, primeIdealOf_fromSpec_eq hU y hy]

lemma isClosed_singularLocus (hX : IsQuasiExcellent X) : IsClosed (singularLocus X) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨⟨U, hUa⟩, hxU, hq⟩ := hX x
  have hU : IsAffineOpen U := hUa
  have hO := hq.2.2 Γ(X, U)
  refine ⟨hU.fromSpec ''
    {Q : PrimeSpectrum Γ(X, U) | IsRegularLocalRing (Localization.AtPrime Q.asIdeal)}, ?_, ?_, ?_⟩
  · rintro _ ⟨Q, hQ, rfl⟩ hs
    exact hs ((isRegularLocalRing_stalk_fromSpec_iff hU Q).2 hQ)
  · exact hU.fromSpec.isOpenEmbedding.isOpenMap _ hO
  · obtain ⟨Q, rfl⟩ : x ∈ Set.range hU.fromSpec := by rwa [hU.range_fromSpec]
    exact ⟨Q, (isRegularLocalRing_stalk_fromSpec_iff hU Q).1 (not_not.1 hx), rfl⟩

lemma exists_isRegularLocalRing_stalk_mem [IsReduced X] (O : X.Opens) (hO : (O : Set X).Nonempty) :
    ∃ x ∈ O, IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨x, hx⟩ := hO
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVO⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx O.2
  obtain ⟨p, hp, -⟩ := Ideal.exists_minimalPrimes_le
    (J := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal) bot_le
  have := hp.1.1
  have : Ring.KrullDimLE 0 (Localization.AtPrime p) := .of_isLocalization p hp _
  let : Field (Localization.AtPrime p) := Ring.KrullDimLE.isField_of_isReduced.toField
  refine ⟨hV.fromSpec ⟨p, hp.1.1⟩, hVO (hV.range_fromSpec ▸ ⟨_, rfl⟩), ?_⟩
  exact (isRegularLocalRing_stalk_fromSpec_iff hV ⟨p, hp.1.1⟩).2 inferInstance

lemma interior_singularLocus [IsReduced X] : interior (singularLocus X) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨y, hy, hreg⟩ := exists_isRegularLocalRing_stalk_mem ⟨_, isOpen_interior⟩ ⟨x, hx⟩
  exact interior_subset hy hreg

lemma isRegularLocalRing_stalk_genericPoint (X : Scheme.{u}) [IsIntegral X] :
    IsRegularLocalRing (X.presheaf.stalk (genericPoint X)) :=
  inferInstanceAs (IsRegularLocalRing X.functionField)

end

section

private lemma isEffectiveCartier_top (T : Scheme.{u}) : IsEffectiveCartier (⊤ : T.IdealSheafData) := by
  intro t
  obtain ⟨_, ⟨V, hV, rfl⟩, htV, -⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ t) isOpen_univ
  exact ⟨⟨V, hV⟩, 1, htV, one_mem _, by simp⟩

lemma comap_eq_top_of_notMem_support {T X : Scheme.{u}} (J : X.IdealSheafData) (g : T ⟶ X)
    (h : ∀ t, g t ∉ J.support) : J.comap g = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff]
  apply TopologicalSpace.Closeds.ext
  ext t
  simpa using h t

lemma isIso_morphismRestrict_of_isBlowup {W X : Scheme.{u}} {π : W ⟶ X} {J : X.IdealSheafData}
    (hπ : IsBlowup π J) (U : X.Opens) (hU : ∀ x ∈ U, x ∉ J.support) : IsIso (π ∣_ U) := by
  have hι : IsEffectiveCartier (J.comap U.ι) := by
    rw [comap_eq_top_of_notMem_support J U.ι (fun t => hU _ t.2)]
    exact isEffectiveCartier_top _
  obtain ⟨s, hs, -⟩ := hπ.2 U U.ι hι
  have hrange : Set.range s ⊆ Set.range (π ⁻¹ᵁ U).ι := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Opens.range_ι]
    show π (s t) ∈ U
    rw [← Scheme.Hom.comp_apply, hs]
    exact t.2
  let t := IsOpenImmersion.lift (π ⁻¹ᵁ U).ι s hrange
  have ht : t ≫ (π ⁻¹ᵁ U).ι = s := IsOpenImmersion.lift_fac _ _ _
  have hg : IsEffectiveCartier (J.comap ((π ⁻¹ᵁ U).ι ≫ π)) := by
    rw [comap_eq_top_of_notMem_support J _ (fun w => by
      rw [Scheme.Hom.comp_apply]; exact hU _ w.2)]
    exact isEffectiveCartier_top _
  obtain ⟨h₀, -, huniq⟩ := hπ.2 _ ((π ⁻¹ᵁ U).ι ≫ π) hg
  refine ⟨⟨t, ?_, ?_⟩⟩
  · rw [← cancel_mono (π ⁻¹ᵁ U).ι, Category.assoc, ht, Category.id_comp]
    have h1 : ((π ∣_ U) ≫ s) ≫ π = (π ⁻¹ᵁ U).ι ≫ π := by
      rw [Category.assoc, hs, morphismRestrict_ι]
    exact (huniq _ h1).trans (huniq _ rfl).symm
  · rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, ht, hs,
      Category.id_comp]

end

theorem resolutionTheorem_of (h : StrictLogResolutionTheorem.{u}) :
    ResolutionTheorem.{u} := by
  intro X _ hQE hR hF
  have := hR
  have hcl := isClosed_singularLocus hQE
  have hint : interior (singularLocus X) = ∅ := interior_singularLocus
  obtain ⟨J, W, π, hJ, hbl, hprop, hreg, hsnc, -, -⟩ :=
    h X hQE hR ⟨singularLocus X, hcl⟩ le_rfl hint hF
  let U : X.Opens := ⟨(singularLocus X)ᶜ, hcl.isOpen_compl⟩
  refine ⟨U, rfl, interior_eq_empty_iff_dense_compl.1 hint, J, W, π, hJ, hbl, hprop, hreg,
    isIso_morphismRestrict_of_isBlowup hbl U (fun x hx hxJ => hx (hJ hxJ)), ?_⟩
  convert hsnc using 3
  ext1
  simp [U]

theorem localUniformization_of (h : StrictLogResolutionTheorem.{u}) :
    LocalUniformizationTheorem.{u} := by
  intro X _ _ hQE hF V x hdom
  obtain ⟨U, hU, -, J, W, π, hJ, hbl, hprop, hreg, hiso, -⟩ :=
    resolutionTheorem_of h X hQE inferInstance hF
  have hη : genericPoint X ∈ U := by
    show genericPoint X ∈ (U : Set X)
    rw [hU]
    exact fun hs => hs (isRegularLocalRing_stalk_genericPoint X)
  let i₁ : Spec (X.presheaf.stalk (genericPoint X)) ⟶ W :=
    U.fromSpecStalkOfMem (genericPoint X) hη ≫ inv (π ∣_ U) ≫ (π ⁻¹ᵁ U).ι
  have hi₁ : i₁ ≫ π = X.fromSpecStalk (genericPoint X) := by
    simp only [i₁, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
      Scheme.Opens.fromSpecStalkOfMem_ι]
  let f := (X.presheaf.stalkSpecializes (genericPoint_specializes x)).hom.codRestrict
    V.toSubring (fun a => (hdom a).1)
  have : IsLocalHom f := by
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have h1 := (hdom a).2 ((IsLocalRing.mem_maximalIdeal a).2 (mem_nonunits_iff.2 hna))
    exact (ne_of_lt h1) ((V.valuation_eq_one_iff (f a)).1 ha)
  let φ : X.presheaf.stalk x ⟶ CommRingCat.of V := CommRingCat.ofHom f
  have hφ : φ ≫ CommRingCat.ofHom (algebraMap V X.functionField) =
      X.presheaf.stalkSpecializes (genericPoint_specializes x) := by
    ext a; rfl
  have hsq : i₁ ≫ π = Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫
      (Spec.map φ ≫ X.fromSpecStalk x) := by
    rw [hi₁, ← Spec.map_comp_assoc, hφ, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have hv : ValuativeCriterion π :=
    (IsProper.eq_valuativeCriterion ▸ hprop :
      (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) π).1.1.1
  obtain ⟨⟨l, hl₁, hl₂⟩⟩ := hv.existence
    { R := V, K := X.functionField, i₁ := i₁, i₂ := Spec.map φ ≫ X.fromSpecStalk x,
      commSq := ⟨hsq⟩ }
  dsimp only at hl₁ hl₂
  refine ⟨J, W, π, l (IsLocalRing.closedPoint V), hJ, hbl, ⟨l, ?_, rfl⟩, ?_, hreg _⟩
  · rw [← Category.assoc, hl₁, hi₁]
  · change (l ≫ π) (IsLocalRing.closedPoint V) = x
    rw [hl₂]
    change X.fromSpecStalk x (Spec.map φ (IsLocalRing.closedPoint V)) = x
    have : Spec.map φ (IsLocalRing.closedPoint V) = IsLocalRing.closedPoint (X.presheaf.stalk x) :=
      IsLocalRing.comap_closedPoint (S := V) f
    rw [this, Scheme.fromSpecStalk_closedPoint]

end Desingularization
