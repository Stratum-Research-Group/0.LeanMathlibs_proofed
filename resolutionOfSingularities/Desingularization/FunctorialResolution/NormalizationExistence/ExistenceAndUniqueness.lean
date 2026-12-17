import Desingularization.FunctorialResolution.NormalizationExistence.SectionsOfNormalization
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution.NormalizationExistence

open Desingularization.FunctorialResolution.Ingredients

private theorem finiteType_appLE_sections (k : Type u) [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType s] (V : X.affineOpens) :
    ((s.appLE ⊤ V.1 le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).FiniteType := by
  have h1 : (s.appLE ⊤ V.1 le_top).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType s ‹LocallyOfFiniteType s› ⟨⊤, isAffineOpen_top _⟩ V le_top
  refine h1.comp (RingHom.FiniteType.of_surjective _ ?_)
  exact ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (CommRingCat.of k)).inv).mp
    inferInstance).2

private theorem isLocallyNoetherian_of_locallyOfFiniteType (k : Type u) [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType s] : IsLocallyNoetherian X := by
  refine ⟨fun V => ?_⟩
  let : Algebra k Γ(X, V.1) :=
    ((s.appLE ⊤ V.1 le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra
  have : Algebra.FiniteType k Γ(X, V.1) := finiteType_appLE_sections k s V
  exact Algebra.FiniteType.isNoetherianRing k _

private theorem isDomain_isIntegrallyClosed_of_conductor {A : Type u} [CommRing A] [IsReduced A]
    [IsNoetherianRing A] (b : A)
    (hb : ∀ c : integralClosure A (FractionRing A), ∃ r : A, algebraMap A _ r = b • c)
    (p : Ideal A) [p.IsPrime] (hbp : b ∉ p) (S : Type u) [CommRing S] [Algebra A S]
    [IsLocalization.AtPrime S p] : IsDomain S ∧ IsIntegrallyClosed S := by
  have hinj : Function.Injective (algebraMap A (integralClosure A (FractionRing A))) :=
    fun a a' h => IsFractionRing.injective A (FractionRing A) (congrArg Subtype.val h)
  obtain ⟨P, -, hP, hPp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (S := integralClosure A (FractionRing A)) p ⊥ (fun a ha => by
      have h0 : algebraMap A (integralClosure A (FractionRing A)) a = 0 :=
        Ideal.mem_bot.mp (Ideal.mem_comap.mp ha)
      rw [hinj (h0.trans (map_zero _).symm)]
      exact Ideal.zero_mem _)
  have hmem : ∀ a : A, algebraMap A (integralClosure A (FractionRing A)) a ∈ P ↔ a ∈ p :=
    fun a => by rw [← hPp, Ideal.mem_comap]
  have hbP : algebraMap A (integralClosure A (FractionRing A)) b ∉ P := fun h => hbp ((hmem _).mp h)
  have hnot : ∀ t : integralClosure A (FractionRing A), t ∉ P → ∀ r : A,
      algebraMap A _ r = b • t → r ∈ p.primeCompl := by
    intro t ht r hr hrp
    have h := (hmem r).mpr hrp
    rw [hr, Algebra.smul_def] at h
    exact (hP.mem_or_mem h).elim hbP ht
  have : IsLocalization p.primeCompl (Localization.AtPrime P) := by
    refine ⟨fun s => ?_, fun z => ?_, fun {u v} huv => ?_⟩
    · rw [IsScalarTower.algebraMap_apply A (integralClosure A (FractionRing A)) (Localization.AtPrime P)]
      exact IsLocalization.map_units (Localization.AtPrime P)
        (⟨_, fun h => s.2 ((hmem _).mp h)⟩ : P.primeCompl)
    · obtain ⟨⟨c, t⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
      obtain ⟨r₁, hr₁⟩ := hb c
      obtain ⟨r₂, hr₂⟩ := hb t.1
      refine ⟨⟨r₁, ⟨r₂, hnot t.1 t.2 r₂ hr₂⟩⟩, ?_⟩
      simp only [IsScalarTower.algebraMap_apply A (integralClosure A (FractionRing A))
        (Localization.AtPrime P), hr₁, hr₂, Algebra.smul_def, map_mul]
      rw [← IsLocalization.mk'_spec (Localization.AtPrime P) c t]
      ring
    · rw [IsScalarTower.algebraMap_apply A (integralClosure A (FractionRing A)) (Localization.AtPrime P),
        IsScalarTower.algebraMap_apply A (integralClosure A (FractionRing A)) (Localization.AtPrime P)] at huv
      obtain ⟨w, hw⟩ := IsLocalization.exists_of_eq (M := P.primeCompl) huv
      obtain ⟨r, hr⟩ := hb w.1
      refine ⟨⟨r, hnot w.1 w.2 r hr⟩, hinj ?_⟩
      simp only [map_mul, hr, Algebra.smul_def, mul_assoc, hw]
  have := hP
  obtain ⟨hdom, hic⟩ := normalization_isNormal A P
  let e := IsLocalization.algEquiv p.primeCompl S (Localization.AtPrime P)
  have e' : Localization.AtPrime P ≃+* S := e.symm.toRingEquiv
  exact ⟨Function.Injective.isDomain e e.injective, @IsIntegrallyClosed.of_equiv (Localization.AtPrime P) S _ _ e' hic⟩

theorem exists_normal_open_of_perfectField (k : Type u) [Field k] [PerfectField k] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType s] [IsReduced X] (V : X.affineOpens)
    (hne : (V.1 : Set X).Nonempty) :
    ∃ O : Set X, IsOpen O ∧ O ⊆ V.1 ∧ O.Nonempty ∧
      ∀ x ∈ O, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) := by
  classical
  let : Algebra k Γ(X, V.1) :=
    ((s.appLE ⊤ V.1 le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra
  have : Algebra.FiniteType k Γ(X, V.1) := finiteType_appLE_sections k s V
  have : IsNoetherianRing Γ(X, V.1) := Algebra.FiniteType.isNoetherianRing k _
  have : Module.Finite Γ(X, V.1) (integralClosure Γ(X, V.1) (FractionRing Γ(X, V.1))) :=
    FiniteNormalization.finite_integralClosure_of_finiteType k Γ(X, V.1)
  obtain ⟨b, hb⟩ : ∃ b : nonZeroDivisors Γ(X, V.1),
      ∀ c : integralClosure Γ(X, V.1) (FractionRing Γ(X, V.1)),
        ∃ r : Γ(X, V.1), algebraMap Γ(X, V.1) _ r = (b : Γ(X, V.1)) • c := by
    obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := Γ(X, V.1))
      (M := integralClosure Γ(X, V.1) (FractionRing Γ(X, V.1)))
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors Γ(X, V.1))
      (T.image (fun c : integralClosure Γ(X, V.1) (FractionRing Γ(X, V.1)) => (c : FractionRing Γ(X, V.1))))
    refine ⟨b, fun c => ?_⟩
    have hc : c ∈ Submodule.span Γ(X, V.1) (T : Set _) := hT ▸ Submodule.mem_top
    induction hc using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, hr⟩ := hb _ (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hx))
      exact ⟨r, Subtype.ext hr⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨r, hr⟩ := hx
      obtain ⟨r', hr'⟩ := hy
      exact ⟨r + r', by rw [map_add, hr, hr', smul_add]⟩
    | smul a x _ hx =>
      obtain ⟨r, hr⟩ := hx
      exact ⟨a * r, by rw [map_mul, hr, ← Algebra.smul_def, smul_comm]⟩
  refine ⟨X.basicOpen (b : Γ(X, V.1)), (X.basicOpen _).isOpen, X.basicOpen_le _, ?_, ?_⟩
  · by_contra hemp
    have h0 : X.basicOpen (b : Γ(X, V.1)) = ⊥ := by
      ext1
      exact Set.not_nonempty_iff_eq_empty.mp hemp
    rw [basicOpen_eq_bot_iff] at h0
    have hz : (0 : Γ(X, V.1)) ∈ nonZeroDivisors Γ(X, V.1) := h0 ▸ b.2
    have h10 : (1 : Γ(X, V.1)) = 0 := (mem_nonZeroDivisors_iff.mp hz).2 1 (mul_zero 1)
    obtain ⟨x, hx⟩ := hne
    have : (1 : X.presheaf.stalk x) = 0 := by
      rw [← map_one (X.presheaf.germ V.1 x hx).hom, ← map_zero (X.presheaf.germ V.1 x hx).hom, h10]
    exact one_ne_zero this
  · intro x hx
    have hxV : x ∈ V.1 := X.basicOpen_le _ hx
    let y : V.1 := ⟨x, hxV⟩
    let _ : Algebra Γ(X, V.1) (X.presheaf.stalk x) := TopCat.Presheaf.algebra_section_stalk X.presheaf y
    have : IsLocalization.AtPrime (X.presheaf.stalk x) (V.2.primeIdealOf y).asIdeal :=
      V.2.isLocalization_stalk y
    have : (V.2.primeIdealOf y).asIdeal.IsPrime := (V.2.primeIdealOf y).isPrime
    have hbp : (b : Γ(X, V.1)) ∈ (V.2.primeIdealOf y).asIdeal.primeCompl :=
      (IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x) _ _).mp
        (show IsUnit (algebraMap Γ(X, V.1) (X.presheaf.stalk x) b) from (X.mem_basicOpen _ x hxV).mp hx)
    exact isDomain_isIntegrallyClosed_of_conductor (b : Γ(X, V.1)) hb _ hbp (X.presheaf.stalk x)

theorem bijective_algebraMap_integralClosure {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (h : Function.Bijective (algebraMap A B)) : Function.Bijective (algebraMap A (integralClosure A B)) := by
  constructor
  · intro a b hab
    exact h.1 (congrArg Subtype.val hab)
  · intro x
    obtain ⟨a, ha⟩ := h.2 x.1
    exact ⟨a, Subtype.ext ha⟩

set_option backward.isDefEq.respectTransparency false in
theorem isIso_of_integralClosure {X M N : Scheme.{u}} (q : M ⟶ X) (ν : N ⟶ X) [IsAffineHom ν] (φ : M ⟶ N)
    [IsAffineHom φ] (hφ : φ ≫ ν = q)
    (hM : ∀ V : X.affineOpens, letI := (q.app V.1).hom.toAlgebra
      Nonempty (Γ(M, q ⁻¹ᵁ V.1) ≃ₐ[Γ(X, V.1)] integralClosure Γ(X, V.1) (FractionRing Γ(X, V.1))))
    (hN : ∀ V : X.affineOpens, letI := (ν.app V.1).hom.toAlgebra
      Nonempty (Γ(N, ν ⁻¹ᵁ V.1) ≃ₐ[Γ(X, V.1)] integralClosure Γ(X, V.1) (FractionRing Γ(X, V.1)))) :
    IsIso φ := by
  subst hφ
  have hcover : ⨆ V : X.affineOpens, ν ⁻¹ᵁ V.1 = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    have hx : ν x ∈ (⨆ V : X.affineOpens, (V : X.Opens)) := by
      rw [iSup_affineOpens_eq_top]; trivial
    obtain ⟨V, hV⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨V, hV⟩
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    (fun V : X.affineOpens => ν ⁻¹ᵁ V.1) hcover fun V => ?_
  change IsIso (φ ∣_ ν ⁻¹ᵁ V.1)
  rw [isIso_morphismRestrict_iff_isIso_app φ (V.2.preimage ν), ConcreteCategory.isIso_iff_bijective]
  let : Algebra Γ(X, V.1) Γ(N, ν ⁻¹ᵁ V.1) := (ν.app V.1).hom.toAlgebra
  let : Algebra Γ(X, V.1) Γ(M, (φ ≫ ν) ⁻¹ᵁ V.1) := ((φ ≫ ν).app V.1).hom.toAlgebra
  have eB := (hN V).some
  have eC := (hM V).some
  let g : Γ(N, ν ⁻¹ᵁ V.1) →ₐ[Γ(X, V.1)] Γ(M, (φ ≫ ν) ⁻¹ᵁ V.1) :=
    { (φ.app (ν ⁻¹ᵁ V.1)).hom with
      commutes' := fun r => by
        change (φ.app (ν ⁻¹ᵁ V.1)).hom ((ν.app V.1).hom r) = ((φ ≫ ν).app V.1).hom r
        rw [Scheme.Hom.comp_app]; rfl }
  exact bijective_of_algEquiv_integralClosure eB eC g

end Desingularization.FunctorialResolution.NormalizationExistence

namespace Desingularization.FunctorialResolution

open Desingularization.FunctorialResolution.Ingredients Desingularization.FunctorialResolution.NormalizationExistence

private theorem stalk_normal_of_isLocallyNormal {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (hn : AffineCharts.IsLocallyNormal Γ(X, U)) (x : U) :
    IsDomain (X.presheaf.stalk (x : X)) ∧ IsIntegrallyClosed (X.presheaf.stalk (x : X)) := by
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (x : X)) := TopCat.Presheaf.algebra_section_stalk X.presheaf x
  have : IsLocalization.AtPrime (X.presheaf.stalk (x : X)) (hU.primeIdealOf x).asIdeal :=
    hU.isLocalization_stalk x
  obtain ⟨h1, h2⟩ := hn (hU.primeIdealOf x).asIdeal
  let e := IsLocalization.algEquiv (hU.primeIdealOf x).asIdeal.primeCompl
    (X.presheaf.stalk (x : X)) (Localization.AtPrime (hU.primeIdealOf x).asIdeal)
  have e' : Localization.AtPrime (hU.primeIdealOf x).asIdeal ≃+* X.presheaf.stalk (x : X) :=
    e.symm.toRingEquiv
  exact ⟨Function.Injective.isDomain e e.injective,
    @IsIntegrallyClosed.of_equiv (Localization.AtPrime (hU.primeIdealOf x).asIdeal) _ _ _ e' h2⟩

theorem normalization_exists : NormalizationExists.{u} := by
  intro k _ _ X s hred hloft hqc
  have : IsLocallyNoetherian X := isLocallyNoetherian_of_locallyOfFiniteType k s
  let S' : X.Opens := ⟨{x | ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
      ∀ y ∈ O, IsDomain (X.presheaf.stalk y) ∧ IsIntegrallyClosed (X.presheaf.stalk y)}, by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨O, hO, hxO, hN⟩
    exact ⟨O, fun y hy => ⟨O, hO, hy, hN⟩, hO, hxO⟩⟩
  have hS'n : ∀ x ∈ S', IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) := by
    rintro x ⟨O, _, hxO, hN⟩
    exact hN x hxO
  have hS'd : Dense (S' : Set X) := by
    rw [dense_iff_inter_open]
    rintro W hW ⟨x, hxW⟩
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hxW hW
    obtain ⟨O, hO, hOV, ⟨z, hz⟩, hN⟩ := exists_normal_open_of_perfectField k s ⟨V, hV⟩ ⟨x, hxV⟩
    exact ⟨z, hVW (hOV hz), show z ∈ (S' : Set X) from ⟨O, hO, hz, hN⟩⟩
  have hnorm : IsNormalScheme S' := isNormalScheme_opens S' hS'n
  have hpre : Dense ((S'.ι ⁻¹ᵁ S' : S'.toScheme.Opens) : Set S') := by
    rw [Scheme.Opens.ι_preimage_self]
    exact dense_univ
  have : IsIso (S'.ι ∣_ S') := isIso_ι_restrict S'
  have hsec : ∀ U : X.affineOpens, Nonempty (Γ(S'.ι.normalization, S'.ι.fromNormalization ⁻¹ᵁ U.1) ≃+*
      integralClosure Γ(X, U.1) (FractionRing Γ(X, U.1))) := fun U => by
    let _ : Algebra Γ(X, U.1) Γ(S'.ι.normalization, S'.ι.fromNormalization ⁻¹ᵁ U.1) :=
      (S'.ι.fromNormalization.app U.1).hom.toAlgebra
    exact ⟨(normalization_sections S'.ι hnorm S' hS'd hpre U _ rfl).some.toRingEquiv⟩
  have hNn : IsNormalScheme S'.ι.normalization := by
    intro n
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (S'.ι.fromNormalization n)) isOpen_univ
    obtain ⟨e⟩ := hsec ⟨U, hU⟩
    have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    have hC : AffineCharts.IsLocallyNormal (integralClosure Γ(X, U) (FractionRing Γ(X, U))) :=
      AffineCharts.isLocallyNormal_integralClosure_of_ringEquiv normalization_isNormal (RingEquiv.refl _)
    exact stalk_normal_of_isLocallyNormal (hU.preimage _)
      (AffineCharts.IsLocallyNormal.of_ringEquiv e.symm hC) ⟨n, hxU⟩
  refine ⟨S'.ι.normalization, S'.ι.fromNormalization, ?_, hNn, S', hS'd, ?_, ?_⟩
  · refine AffineCharts.isFinite_fromNormalization_of_cover S'.ι (fun U : X.affineOpens => U.1)
      (fun U => U.2) (iSup_affineOpens_eq_top X) fun U => ?_
    obtain ⟨e⟩ := normalization_canonical_general S'.ι hnorm S' hS'd hpre U
    let _ : Algebra k Γ(X, U.1) :=
      ((s.appLE ⊤ U.1 le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra
    have : Algebra.FiniteType k Γ(X, U.1) := finiteType_appLE_sections k s U
    have := FiniteNormalization.finite_integralClosure_of_finiteType k Γ(X, U.1)
    exact Module.Finite.equiv e.symm.toLinearEquiv
  · refine isIso_restrict_of_affineOpens _ S' fun W hW => ?_
    refine AffineCharts.isIso_fromNormalization_restrict S'.ι W.2 ?_
    let _ : Algebra Γ(X, W.1) Γ(S', S'.ι ⁻¹ᵁ W.1) := (S'.ι.app W.1).hom.toAlgebra
    apply bijective_algebraMap_integralClosure
    have : IsIso (S'.ι.app W.1) :=
      CanonicalNormalization.isIso_app_of_le_of_isIso_restrict S'.ι S' W.1 hW
    exact (ConcreteCategory.isIso_iff_bijective _).mp this
  · have : IsReduced S'.ι.normalization := IntegralClosurePowers.isReduced_of_isNormalScheme hNn
    rw [dense_iff_inter_open]
    rintro O hO ⟨n, hnO⟩
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (S'.ι.fromNormalization n)) isOpen_univ
    obtain ⟨f, hfO, hnf⟩ := (hU.preimage S'.ι.fromNormalization).exists_basicOpen_le
      (V := ⟨O, hO⟩) ⟨n, hnO⟩ hxU
    obtain ⟨a, ha, haS⟩ := exists_nonZeroDivisor_basicOpen_le_of_locallyNoetherian ⟨U, hU⟩ S' hS'd
    let _ : Algebra Γ(X, U) Γ(S'.ι.normalization, S'.ι.fromNormalization ⁻¹ᵁ U) :=
      (S'.ι.fromNormalization.app U).hom.toAlgebra
    obtain ⟨e⟩ := normalization_sections S'.ι hnorm S' hS'd hpre ⟨U, hU⟩ _ rfl
    have hea : ((e ((S'.ι.fromNormalization.app U).hom a) : integralClosure Γ(X, U) _) :
        FractionRing Γ(X, U)) = algebraMap Γ(X, U) (FractionRing Γ(X, U)) a :=
      congrArg Subtype.val (e.commutes a)
    have hu : IsUnit (algebraMap Γ(X, U) (FractionRing Γ(X, U)) a) :=
      IsLocalization.map_units (FractionRing Γ(X, U)) (⟨a, ha⟩ : nonZeroDivisors Γ(X, U))
    have ha' : (S'.ι.fromNormalization.app U).hom a ∈
        nonZeroDivisors Γ(S'.ι.normalization, S'.ι.fromNormalization ⁻¹ᵁ U) := by
      have key : ∀ y, y * (S'.ι.fromNormalization.app U).hom a = 0 → y = 0 := by
        intro y hy
        have h1 := congrArg (fun z => ((e z : integralClosure Γ(X, U) _) : FractionRing Γ(X, U))) hy
        simp only [map_mul, Subalgebra.coe_mul, hea, map_zero, ZeroMemClass.coe_zero] at h1
        have h2 : ((e y : integralClosure Γ(X, U) _) : FractionRing Γ(X, U)) = 0 :=
          hu.mul_left_eq_zero.mp h1
        have h3 : e y = 0 := Subtype.ext h2
        simpa using congrArg e.symm h3
      exact mem_nonZeroDivisors_iff.mpr ⟨fun y hy => key y (by rwa [mul_comm] at hy), key⟩
    by_cases h0 : S'.ι.normalization.basicOpen (f * (S'.ι.fromNormalization.app U).hom a) = ⊥
    · exfalso
      rw [basicOpen_eq_bot_iff, mul_right_mem_nonZeroDivisors_eq_zero_iff ha'] at h0
      rw [h0, Scheme.basicOpen_zero] at hnf
      exact hnf
    · obtain ⟨m, hm⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp h0
      rw [Scheme.basicOpen_mul] at hm
      refine ⟨m, hfO hm.1, ?_⟩
      have hm2 : m ∈ S'.ι.fromNormalization ⁻¹ᵁ X.basicOpen a := by
        rw [Scheme.preimage_basicOpen]
        exact hm.2
      exact haS hm2

theorem normalization_unique : NormalizationUnique.{u} := by
  intro X N₁ N₂ _ _ ν₁ ν₂ h₁ h₂
  obtain ⟨hf₁, hn₁, U₁, hU₁, hi₁, hd₁⟩ := h₁
  obtain ⟨hf₂, hn₂, U₂, hU₂, hi₂, hd₂⟩ := h₂
  have hres : ∀ {N : Scheme.{u}} (ν : N ⟶ X) [IsAffineHom ν] (U U' : X.Opens),
      IsIso (ν ∣_ U') → U ≤ U' → IsIso (ν ∣_ U) := by
    intro N ν _ U U' h hUU'
    refine isIso_restrict_of_affineOpens ν U fun W hW => ?_
    rw [isIso_morphismRestrict_iff_isIso_app ν W.2]
    exact CanonicalNormalization.isIso_app_of_le_of_isIso_restrict ν U' W.1 (hW.trans hUU')
  obtain ⟨U, hUdef⟩ : ∃ U : X.Opens, U = U₁ ⊓ U₂ := ⟨_, rfl⟩
  have hUd : Dense (U : Set X) := hUdef ▸ hU₁.inter_of_isOpen_left hU₂ U₁.isOpen
  have hI₁ : IsIso (ν₁ ∣_ U) := hres ν₁ U U₁ hi₁ (hUdef ▸ inf_le_left)
  have hI₂ : IsIso (ν₂ ∣_ U) := hres ν₂ U U₂ hi₂ (hUdef ▸ inf_le_right)
  let g : (ν₁ ⁻¹ᵁ U : N₁.Opens).toScheme ⟶ X := (ν₁ ∣_ U) ≫ U.ι
  have hg₁ : g = (ν₁ ⁻¹ᵁ U).ι ≫ ν₁ := morphismRestrict_ι ν₁ U
  have hg₂ : g = ((ν₁ ∣_ U) ≫ inv (ν₂ ∣_ U) ≫ (ν₂ ⁻¹ᵁ U).ι) ≫ ν₂ := by
    simp only [g, Category.assoc, ← morphismRestrict_ι ν₂ U, IsIso.inv_hom_id_assoc]
  have : QuasiCompact g := by dsimp only [g]; infer_instance
  have : QuasiSeparated g := by dsimp only [g]; infer_instance
  have hW : IsNormalScheme (ν₁ ⁻¹ᵁ U) := isNormalScheme_opens _ fun x _ => hn₁ x
  have hgd : Dense ((g ⁻¹ᵁ U : (ν₁ ⁻¹ᵁ U : N₁.Opens).toScheme.Opens) : Set (ν₁ ⁻¹ᵁ U)) := by
    have : g ⁻¹ᵁ U = ⊤ := by
      dsimp only [g]
      rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self, Scheme.Hom.preimage_top]
    rw [this]
    exact dense_univ
  have : IsIso (g ∣_ U) := by
    dsimp only [g]
    rw [morphismRestrict_comp]
    have h1 : IsIso ((ν₁ ∣_ U) ∣_ U.ι ⁻¹ᵁ U) :=
      IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme) hI₁ (U.ι ⁻¹ᵁ U)
    have h2 : IsIso (U.ι ∣_ U) := isIso_ι_restrict U
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2
  have : IsIso (ν₁ ∣_ U₁) := hi₁
  have : IsIso (ν₂ ∣_ U₂) := hi₂
  let ψ := g.normalizationDesc (ν₁ ⁻¹ᵁ U).ι ν₁ hg₁
  let φ₂ := g.normalizationDesc _ ν₂ hg₂
  have hψ : ψ ≫ ν₁ = g.fromNormalization := Scheme.Hom.normalizationDesc_comp _ _ _ _
  have hφ₂ : φ₂ ≫ ν₂ = g.fromNormalization := Scheme.Hom.normalizationDesc_comp _ _ _ _
  have : IsAffineHom (ψ ≫ ν₁) := by rw [hψ]; infer_instance
  have : IsAffineHom ψ := IsAffineHom.of_comp ψ ν₁
  have : IsAffineHom (φ₂ ≫ ν₂) := by rw [hφ₂]; infer_instance
  have : IsAffineHom φ₂ := IsAffineHom.of_comp φ₂ ν₂
  have hM := fun V => normalization_sections g hW U hUd hgd V _ rfl
  have : IsIso ψ := isIso_of_integralClosure g.fromNormalization ν₁ ψ hψ hM
    (normalization_sections_of_isFinite ν₁ hn₁ U₁ hU₁ hd₁)
  have : IsIso φ₂ := isIso_of_integralClosure g.fromNormalization ν₂ φ₂ hφ₂ hM
    (normalization_sections_of_isFinite ν₂ hn₂ U₂ hU₂ hd₂)
  refine ⟨asIso (inv ψ ≫ φ₂), ?_⟩
  rw [asIso_hom, Category.assoc, hφ₂, ← hψ, IsIso.inv_hom_id_assoc]

end Desingularization.FunctorialResolution
