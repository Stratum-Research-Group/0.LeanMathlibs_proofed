import Foliation.AllRanks.Global.Assembly.LiftMemberAlongEtale

open AlgebraicGeometry CategoryTheory Limits Foliation.Statement CompleteModels Desingularization.SemistableReduction.SchemeModels Foliation.Compat.Regularity

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

open Assembly

private theorem formallyEtale_of_bijective {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Bijective f) : f.FormallyEtale := by
  have h := RingHom.Etale.of_bijective hf
  algebraize [f]
  exact Algebra.Etale.formallyEtale

private theorem formallyEtale_respectsIso : RingHom.RespectsIso @RingHom.FormallyEtale := by
  refine ⟨fun f e hf => ?_, fun f e hf => ?_⟩
  · exact RingHom.FormallyEtale.comp hf (formallyEtale_of_bijective e.bijective)
  · exact RingHom.FormallyEtale.comp (formallyEtale_of_bijective e.bijective) hf

private theorem formallyEtale_localRingHom_of_etale {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (hf : f.Etale)
    (J : Ideal S) (hJ : J.IsPrime) :
    (Localization.localRingHom (J.comap f) J f rfl).FormallyEtale := by
  have hfe : f.FormallyEtale := by
    algebraize [f]
    exact Algebra.Etale.formallyEtale
  have h2 : (algebraMap S (Localization.AtPrime J)).FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr (Algebra.FormallyEtale.of_isLocalization J.primeCompl)
  have h3 := RingHom.FormallyEtale.comp hfe h2
  set g := Localization.localRingHom (J.comap f) J f rfl
  have hc : g.comp (algebraMap R (Localization.AtPrime (J.comap f))) =
      (algebraMap S (Localization.AtPrime J)).comp f := by
    ext x; exact Localization.localRingHom_to_map _ _ _ rfl x
  rw [← hc] at h3
  letI : Algebra (Localization.AtPrime (J.comap f)) (Localization.AtPrime J) := g.toAlgebra
  letI : Algebra R (Localization.AtPrime J) := (g.comp (algebraMap R _)).toAlgebra
  haveI : IsScalarTower R (Localization.AtPrime (J.comap f)) (Localization.AtPrime J) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FormallyEtale R (Localization.AtPrime J) := h3
  exact Algebra.FormallyEtale.localization_base (J.comap f).primeCompl

private theorem iso_hom_inv_apply {X Y : Scheme.{u}} (e : X ≅ Y) (w : Y) : e.hom (e.inv w) = w := by
  rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
  rfl

theorem stalkMap_formallyEtale_of_etale {X Y : Scheme.{u}} (q : X ⟶ Y) [Etale q] (x : X) :
    (q.stalkMap x).hom.FormallyEtale :=
  HasRingHomProperty.stalkMap_of_respectsIso (P := @Etale) (Q := RingHom.Etale) formallyEtale_respectsIso
    (fun f hf J hJ => formallyEtale_localRingHom_of_etale f hf J hJ) ‹Etale q› x

theorem formallyEtale_of_commSq_injective {k : Type u} [Field k] {E : Type u} [Field E] [Algebra k E]
    {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A') (hφ : φ.FormallyEtale)
    (ι : A →+* E) (ι' : A' →+* E) (hι : Function.Injective ι) (hι' : Function.Injective ι')
    (hc : ∀ a, ι' (φ a) = ι a) (O O' : Subalgebra k E) (hO : (O : Set E) = Set.range ι)
    (hO' : (O' : Set E) = Set.range ι') (hle : O ≤ O') :
    (Subalgebra.inclusion hle).toRingHom.FormallyEtale := by
  have mO : ∀ a, ι a ∈ O := fun a => by
    have : ι a ∈ (O : Set E) := hO ▸ ⟨a, rfl⟩
    exact this
  have mO' : ∀ a, ι' a ∈ O' := fun a => by
    have : ι' a ∈ (O' : Set E) := hO' ▸ ⟨a, rfl⟩
    exact this
  let g : A →+* O := ι.codRestrict O.toSubring mO
  let g' : A' →+* O' := ι'.codRestrict O'.toSubring mO'
  have hg : Function.Bijective g := by
    refine ⟨fun a b h => hι (congrArg Subtype.val h), fun x => ?_⟩
    have : (x : E) ∈ Set.range ι := hO ▸ x.2
    obtain ⟨a, ha⟩ := this
    exact ⟨a, Subtype.ext ha⟩
  have hg' : Function.Bijective g' := by
    refine ⟨fun a b h => hι' (congrArg Subtype.val h), fun x => ?_⟩
    have : (x : E) ∈ Set.range ι' := hO' ▸ x.2
    obtain ⟨a, ha⟩ := this
    exact ⟨a, Subtype.ext ha⟩
  let eA := RingEquiv.ofBijective g hg
  have key : (Subalgebra.inclusion hle).toRingHom = (g'.comp φ).comp eA.symm.toRingHom := by
    ext x
    obtain ⟨a, rfl⟩ := eA.surjective x
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply]
    change (g a : E) = (g' (φ a) : E)
    exact (hc a).symm
  rw [key]
  exact RingHom.FormallyEtale.comp (formallyEtale_of_bijective eA.symm.bijective)
    (RingHom.FormallyEtale.comp hφ (formallyEtale_of_bijective hg'))

theorem formallyEtale_stalkImages_of_etale {k : Type u} [Field k] {S S' : Scheme.{u}} [AlgebraicGeometry.IsIntegral S] [AlgebraicGeometry.IsIntegral S'] {E : Type u}
    [Field E] [Algebra k E] (q : S' ⟶ S) [Etale q] (hη : q (genericPoint S') = genericPoint S)
    (e : S.functionField →+* E) (e' : S'.functionField →+* E)
    (he : e'.comp (Curves.GaloisCharts.functionFieldMapOfGenericPoint q hη).hom = e) (y' : S') (O O' : Subalgebra k E)
    (hO : (O : Set E) = e '' Curves.GaloisCharts.stalkImage (q y')) (hO' : (O' : Set E) = e' '' Curves.GaloisCharts.stalkImage y')
    (hle : O ≤ O') : (Subalgebra.inclusion hle).toRingHom.FormallyEtale := by
  refine formallyEtale_of_commSq_injective (q.stalkMap y').hom (stalkMap_formallyEtale_of_etale q y')
    (e.comp (stalkToFunctionField (q y')).hom) (e'.comp (stalkToFunctionField y').hom) ?_ ?_ ?_ O O' ?_ ?_ hle
  · exact e.injective.comp (IsFractionRing.injective (S.presheaf.stalk (q y')) S.functionField)
  · exact e'.injective.comp (IsFractionRing.injective (S'.presheaf.stalk y') S'.functionField)
  · intro a
    have h2 := congrArg (fun φ => (CommRingCat.Hom.hom φ) a) (Curves.GaloisCharts.stalkToFunctionField_comp_functionFieldMapOfGenericPoint_eq_stalkMap q hη y')
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
    rw [← he]
    simp only [RingHom.comp_apply]
    rw [h2]
  · rw [hO, RingHom.coe_comp, Set.range_comp]
    rfl
  · rw [hO', RingHom.coe_comp, Set.range_comp]
    rfl

section
variable (R : Hironaka.ResolutionRule.{u}) (hR : Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R) (P : PrincipalizationRule.{u})
  (hP : IsGoodPrincipalizationRule P) (k : Type u) [Field k] [CharZero k] {E : Type u} [Field E] [Algebra k E]
  (D D' : Subalgebra k E) (hD : D.FG) (hD' : D'.FG) (hle : D ≤ D') (f : D) (hf : f ≠ 0)
  (hf' : Subalgebra.inclusion hle f ≠ 0)
  [AlgebraicGeometry.IsIntegral (specResolutionSeq R k D hD).top] [AlgebraicGeometry.IsIntegral (specResolutionSeq R k D' hD').top]
  [AlgebraicGeometry.IsIntegral (principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.top] [AlgebraicGeometry.IsIntegral (principalizationOfResolvedSpec R hR.1 P k D' hD' _ hf').seq.top]
include hR hP

theorem exists_etale_comparison_map (het : (Subalgebra.inclusion hle).toRingHom.Etale) :
    ∃ q2 : (principalizationOfResolvedSpec R hR.1 P k D' hD' _ hf').seq.top ⟶ (principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.top,
      q2 ≫ principalizedSpecToSpec R hR.1 P k D hD f hf = principalizedSpecToSpec R hR.1 P k D' hD' _ hf' ≫ specInclusion k D D' hle ∧
      (∀ (y : (principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.top) (Q : Spec (.of D')),
        specInclusion k D D' hle Q = principalizedSpecToSpec R hR.1 P k D hD f hf y → ∃ y', q2 y' = y) ∧ Etale q2 := by
  haveI := Curves.GaloisCharts.locallyOfFiniteType_specStructureMap k D hD
  haveI := Curves.GaloisCharts.locallyOfFiniteType_specStructureMap k D' hD'
  haveI hψ : Etale (specInclusion k D D' hle) := by
    rw [specInclusion, HasRingHomProperty.Spec_iff (P := @Etale)]
    exact het
  have h1 : Hironaka.IsPullbackSeq (specInclusion k D D' hle) (specResolutionSeq R k D' hD') (specResolutionSeq R k D hD) :=
    resolutionRule_etale_functorial R hR.2.1 k (Spec (.of D)) (Spec (.of D')) (Curves.GaloisCharts.specStructureMap k D)
      (Curves.GaloisCharts.specStructureMap k D') (specInclusion k D D' hle) (specInclusion_comp k D D' hle)
  obtain ⟨E1, hE1⟩ := Curves.GaloisCharts.exists_pullbackSeq_top_iso_pullback _ _ _ h1
  set q1 := E1.hom ≫ pullback.snd (specInclusion k D D' hle) (specResolutionSeq R k D hD).topMap with hq1def
  have hq1 : q1 ≫ (specResolutionSeq R k D hD).topMap = (specResolutionSeq R k D' hD').topMap ≫ specInclusion k D D' hle := by
    rw [hq1def, Category.assoc, ← pullback.condition, ← Category.assoc, hE1]
  haveI : Etale q1 := by rw [hq1def]; infer_instance
  haveI := specResolutionSeq_smooth R hR.1 k D hD
  haveI := specResolutionSeq_isProper R hR.1 k D hD
  haveI := specResolutionSeq_smooth R hR.1 k D' hD'
  haveI := specResolutionSeq_isProper R hR.1 k D' hD'
  have hcomm : q1 ≫ ((specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D) =
      (specResolutionSeq R k D' hD').topMap ≫ Curves.GaloisCharts.specStructureMap k D' := by
    rw [← Category.assoc, hq1, Category.assoc, specInclusion_comp]
  have hIeq : ((principalIdealSheaf k D f).comap (specResolutionSeq R k D hD).topMap).comap q1 =
      (principalIdealSheaf k D' (Subalgebra.inclusion hle f)).comap (specResolutionSeq R k D' hD').topMap := by
    rw [← Scheme.IdealSheafData.comap_comp, hq1, Scheme.IdealSheafData.comap_comp, iof_comap_specInclusion]
  have h2 : IsPullbackOutput q1 (principalizationOfResolvedSpec R hR.1 P k D' hD' _ hf') (principalizationOfResolvedSpec R hR.1 P k D hD f hf) := by
    have key := hP.pullback_etale k _ _ _ _ q1 hcomm _ (specResolutionSeq_principalIdealSheaf_isEffectiveCartier R hR.1 k D hD f hf) (hIeq ▸ specResolutionSeq_principalIdealSheaf_isEffectiveCartier R hR.1 k D' hD' _ hf')
    have e : ∀ (J : (specResolutionSeq R k D' hD').top.IdealSheafData) (hJ : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor J),
        J = (principalIdealSheaf k D' (Subalgebra.inclusion hle f)).comap (specResolutionSeq R k D' hD').topMap →
        P k _ ((specResolutionSeq R k D' hD').topMap ≫ Curves.GaloisCharts.specStructureMap k D') J hJ = principalizationOfResolvedSpec R hR.1 P k D' hD' _ hf' := by
      rintro J hJ rfl
      rfl
    rw [e _ _ hIeq] at key
    exact key
  obtain ⟨E2, hE2⟩ := Curves.GaloisCharts.exists_pullbackSeq_top_iso_pullback _ _ _ h2.toIsPullbackSeq
  refine ⟨E2.hom ≫ pullback.snd q1 (principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.topMap, ?_, ?_, ?_⟩
  · simp only [principalizedSpecToSpec, Category.assoc]
    rw [← pullback.condition_assoc, ← Category.assoc E2.hom, hE2, hq1]
  · intro y Q hQ
    have hQ' : specInclusion k D D' hle Q = (specResolutionSeq R k D hD).topMap ((principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.topMap y) := by
      rw [hQ, principalizedSpecToSpec, Scheme.Hom.comp_apply]
    obtain ⟨w, hw1, hw2⟩ := Scheme.Pullback.exists_preimage_pullback (f := specInclusion k D D' hle)
      (g := (specResolutionSeq R k D hD).topMap) Q _ hQ'
    have hq1w : q1 (E1.inv w) = (principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.topMap y := by
      rw [hq1def, Scheme.Hom.comp_apply, iso_hom_inv_apply, hw2]
    obtain ⟨w2, -, hw22⟩ := Scheme.Pullback.exists_preimage_pullback (f := q1)
      (g := (principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.topMap) (E1.inv w) y hq1w
    exact ⟨E2.inv w2, by rw [Scheme.Hom.comp_apply, iso_hom_inv_apply, hw22]⟩
  · infer_instance

include hf hf' in

theorem exists_formallyEtale_lift_member (het : (Subalgebra.inclusion hle).toRingHom.Etale)
    (O : Subalgebra k E) (hO : O ∈ principalizedResolutionLocalRings R P k D hD f)
    (Q : Ideal D') (hQ : Q.IsPrime)
    (hQc : ∀ a : D, Subalgebra.inclusion hle a ∈ Q ↔ IsNonunitIn (O : Set E) (a : E)) :
    ∃ O' ∈ principalizedResolutionLocalRings R P k D' hD' (Subalgebra.inclusion hle f), ∃ hOO' : O ≤ O',
      (Subalgebra.inclusion hOO').toRingHom.FormallyEtale ∧
      ∀ a ∈ D, ∀ b ∈ D, b ≠ 0 → a / b ∈ O' → a / b ∈ O := by
  obtain ⟨q2, hq, hsurj, hq2et⟩ := exists_etale_comparison_map R hR P hP k D D' hD hD' hle f hf hf' het
  obtain ⟨y, hy⟩ := (mem_principalizedResolutionLocalRings_iff_stalkImage (R := R) (hR := hR.1) (P := P) (k := k) (D := D) (hD := hD) (f := f) (hf := hf)
    (hP := hP) O).mp hO
  have hψQ : specInclusion k D D' hle ⟨Q, hQ⟩ = principalizedSpecToSpec R hR.1 P k D hD f hf y := by
    apply PrimeSpectrum.ext
    ext a
    rw [mem_centre_iff_isNonunitIn (R := R) (hR := hR.1) (P := P) (k := k) (D := D) (hD := hD) (f := f) (hf := hf) (hP := hP),
      ← hy, ← hQc a]
    exact Iff.rfl
  obtain ⟨y', hy'⟩ := hsurj y ⟨Q, hQ⟩ hψQ
  have hη : q2 (genericPoint _) = genericPoint _ := Curves.GaloisCharts.flat_map_genericPoint q2
  have hcomp := principalizedSpecFunctionFieldEmbedding_comp_blowupComparison R hR P hP k D D' hD hD' hle f hf hf' q2 hq hη
  obtain ⟨O', hO'mem, hO'⟩ := exists_principalizedResolutionLocalRings_mem_stalk (R := R) (hR := hR.1) (P := P) (k := k) (D := D') (hD := hD')
    (f := Subalgebra.inclusion hle f) (hf := hf') (hP := hP) y'
  have hdom := ringDominates_of_map q2 hη _ _ hcomp y'
  rw [hy'] at hdom
  have hOO' : O ≤ O' := fun z hz => by
    have h1 : z ∈ (O : Set E) := hz
    rw [hy] at h1
    have h2 := hdom.1 h1
    rw [← hO'] at h2
    exact h2
  have hyO : (O : Set E) = principalizedSpecFunctionFieldEmbedding R hR.1 P k D hD f hf hP '' Curves.GaloisCharts.stalkImage (q2 y') := by rw [hy']; exact hy
  refine ⟨O', hO'mem, hOO', ?_, ?_⟩
  · exact formallyEtale_stalkImages_of_etale q2 hη _ _ hcomp y' O O' hyO hO' hOO'
  · intro a ha b hb hb0 hab
    have hDO := base_le_of_mem_principalizedResolutionLocalRings (R := R) (hR := hR.1) (P := P) (k := k) (D := D) (hD := hD) (f := f) (hf := hf) (hP := hP) O hO
    have haO : a ∈ (O : Set E) := hDO ha
    have hbO : b ∈ (O : Set E) := hDO hb
    rw [hyO] at haO hbO
    have habO' : a / b ∈ (O' : Set E) := hab
    rw [hO'] at habO'
    have := div_mem_of_flat q2 hη _ _ hcomp y' haO hbO hb0 habO'
    rw [← hyO] at this
    exact this

end

theorem etaleAt_prime_of_formallyEtale_localization {k : Type u} [Field k] {E : Type u} [Field E] [Algebra k E] {B C O O1 : Subalgebra k E}
    (hBC : B ≤ C) (hBO : B ≤ O) (hCO1 : C ≤ O1) (hle : O ≤ O1) (M : Submonoid B)
    (hloc : letI := (Subalgebra.inclusion hBO).toRingHom.toAlgebra; IsLocalization M O)
    (m : Ideal C) [hm : m.IsPrime]
    (hloc1 : letI := (Subalgebra.inclusion hCO1).toRingHom.toAlgebra; IsLocalization.AtPrime O1 m)
    (hfe : (Subalgebra.inclusion hle).toRingHom.FormallyEtale) :
    letI := (Subalgebra.inclusion hBC).toRingHom.toAlgebra
    Algebra.IsEtaleAt B m := by
  letI : Algebra B C := (Subalgebra.inclusion hBC).toRingHom.toAlgebra
  have h1 : (Subalgebra.inclusion hBO).toRingHom.FormallyEtale := by
    letI : Algebra B O := (Subalgebra.inclusion hBO).toRingHom.toAlgebra
    haveI : IsLocalization M O := hloc
    exact Algebra.FormallyEtale.of_isLocalization (Rₘ := O) M
  have h2 := RingHom.FormallyEtale.comp h1 hfe
  letI iCO1 : Algebra C O1 := (Subalgebra.inclusion hCO1).toRingHom.toAlgebra
  haveI : IsLocalization.AtPrime O1 m := hloc1
  let eq : Localization.AtPrime m ≃ₐ[C] O1 := IsLocalization.algEquiv m.primeCompl _ _
  have key : algebraMap B (Localization.AtPrime m) = eq.symm.toRingHom.comp
      ((Subalgebra.inclusion hle).toRingHom.comp (Subalgebra.inclusion hBO).toRingHom) := by
    ext b
    rw [IsScalarTower.algebraMap_apply B C (Localization.AtPrime m)]
    have hB : (Subalgebra.inclusion hle) ((Subalgebra.inclusion hBO) b) =
        algebraMap C O1 (algebraMap B C b) := rfl
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hB]
    exact (eq.symm.commutes _).symm
  have h4 : (algebraMap B (Localization.AtPrime m)).FormallyEtale := by
    rw [key]
    exact RingHom.FormallyEtale.comp h2 (formallyEtale_of_bijective (f := eq.symm.toRingEquiv.toRingHom) eq.symm.bijective)
  exact RingHom.formallyEtale_algebraMap.mp h4

end Foliation.AllRanks.Global.Assembly
