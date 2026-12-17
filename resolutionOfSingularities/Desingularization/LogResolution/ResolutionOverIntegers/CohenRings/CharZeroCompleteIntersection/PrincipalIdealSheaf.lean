import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.ResolutionCharZero
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionNoetherianComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.BlowupComp
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.NonRegularLocusBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.IdealSheafDescentAlongCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.AffineBlowupChartPreimages
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.StalkIsoRegularity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.LocalResolvability

section
open MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.RegularityUnderCompletion
theorem isNoetherianRing_adicCompletion (A : Type u) [CommRing A] [IsNoetherianRing A] (I : Ideal A) :
    IsNoetherianRing (AdicCompletion I A) := by
  obtain ⟨t, a, ha⟩ := (Submodule.fg_iff_exists_fin_generating_family).mp
    (IsNoetherian.noetherian I)
  have hmem : ∀ i, a i ∈ I := fun i => ha ▸ Ideal.subset_span ⟨i, rfl⟩
  have hfg : I.FG := IsNoetherian.noetherian _
  have hPre : IsPrecomplete (Ideal.span (Set.range (MvPowerSeries.X : Fin t → MvPowerSeries (Fin t) A)))
      (MvPowerSeries (Fin t) A) := inferInstance
  set J : Ideal (MvPowerSeries (Fin t) A) := Ideal.span (Set.range MvPowerSeries.X) with hJ
  let ψ : MvPowerSeries (Fin t) A →+* AdicCompletion I A :=
    AdicCompletion.liftRingHom I (truncEvalQuotientPow I a hmem) (fun hle => factorPow_comp_truncEvalQuotientPow I a hmem hle)
  have hψ : ∀ p : MvPolynomial (Fin t) A, ψ p = algebraMap A _ (MvPolynomial.eval a p) := by
    intro p
    refine AdicCompletion.ext_evalₐ (fun n => ?_)
    rw [AdicCompletion.evalₐ_liftRingHom, truncEvalQuotientPow_coe]
    simp [AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]
  have hmap : J.map ψ = I.map (algebraMap A (AdicCompletion I A)) := by
    have hI' : Ideal.map (algebraMap A (AdicCompletion I A)) I =
        Ideal.span ((algebraMap A (AdicCompletion I A)) '' Set.range a) := by
      rw [← Ideal.map_span]; congr 1; exact ha.symm
    rw [hI', hJ, Ideal.map_span, ← Set.range_comp, ← Set.range_comp]
    congr 2
    funext i
    simp only [Function.comp_apply]
    rw [← MvPolynomial.coe_X, hψ, MvPolynomial.eval_X]
  let : Algebra (MvPowerSeries (Fin t) A) (AdicCompletion I A) := ψ.toAlgebra
  have hsmul : ∀ n, ((J ^ n • ⊤ : Submodule (MvPowerSeries (Fin t) A) (AdicCompletion I A)) :
      Set (AdicCompletion I A)) = ((I ^ n • ⊤ : Submodule A (AdicCompletion I A)) : Set _) := by
    intro n
    rw [Ideal.smul_top_eq_map, Ideal.smul_top_eq_map, Submodule.coe_restrictScalars,
      Submodule.coe_restrictScalars, Ideal.map_pow, Ideal.map_pow, RingHom.algebraMap_toAlgebra, hmap]
  have hHaus : IsHausdorff I (AdicCompletion I A) :=
    (AdicCompletion.isAdicComplete (I := I) (M := A) hfg).toIsHausdorff
  have : IsHausdorff J (AdicCompletion I A) := ⟨fun x hx => hHaus.haus x fun n => by
    have := hx n
    rw [SModEq.zero] at this ⊢
    rw [← SetLike.mem_coe, ← hsmul n]
    exact this⟩
  have hC : ∀ c : A, ψ (MvPowerSeries.C c) = algebraMap A _ c := by
    intro c
    rw [← MvPolynomial.coe_C, hψ, MvPolynomial.eval_C]
  have hsurjQ : Function.Surjective ((J • ⊤ : Submodule _ (AdicCompletion I A)).mkQ ∘ₗ
      Algebra.linearMap (MvPowerSeries (Fin t) A) (AdicCompletion I A)) := by
    intro y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ I y)
    refine ⟨MvPowerSeries.C c, ?_⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Algebra.linearMap_apply, Submodule.mkQ_apply]
    rw [RingHom.algebraMap_toAlgebra, hC, Submodule.Quotient.eq]
    have hmemk : algebraMap A _ c - y ∈ RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom := by
      rw [RingHom.mem_ker]
      simp [hc]
    rw [AdicCompletion.ker_evalOneₐ_eq_map _ hfg] at hmemk
    have h1 := hsmul 1
    rw [pow_one, pow_one] at h1
    rw [← SetLike.mem_coe, h1, SetLike.mem_coe, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
    exact hmemk
  have hsurj : Function.Surjective ψ := by
    have := surjective_of_mkQ_comp_surjective (I := J) (M := MvPowerSeries (Fin t) A)
      (N := AdicCompletion I A) hsurjQ
    intro y
    obtain ⟨x, hx⟩ := this y
    exact ⟨x, by simpa [RingHom.algebraMap_toAlgebra] using hx⟩
  exact isNoetherianRing_of_surjective _ _ ψ hsurj

end

variable {B : Type u} [CommRing B]

noncomputable def idealSheafSpanSingleton (π : B) : (Spec (CommRingCat.of B)).IdealSheafData := Desingularization.Blowup.specIdealSheaf (Ideal.span {π})

noncomputable def toSections {T : Scheme.{u}} (g : T ⟶ Spec (CommRingCat.of B)) (U : T.Opens) : B →+* Γ(T, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ g.appLE ⊤ U le_top).hom

theorem support_principalIdealSheaf (π : B) : ((idealSheafSpanSingleton π).support : Set _) = zeroLocus π := by
  rw [idealSheafSpanSingleton, Desingularization.Blowup.specIdealSheaf_eq_ofIdealTop, Scheme.IdealSheafData.coe_support_ofIdealTop, Spec_zeroLocus]
  have hb : Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom := ConcreteCategory.bijective_of_isIso _
  ext x
  rw [← Ideal.coe_comap, Ideal.comap_map_of_bijective _ hb]
  show x ∈ PrimeSpectrum.zeroLocus _ ↔ _
  rw [PrimeSpectrum.zeroLocus_span, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  rfl

theorem isClosed_zeroLocus (π : B) : IsClosed (zeroLocus π) := support_principalIdealSheaf π ▸ (idealSheafSpanSingleton π).support.isClosed

theorem principalIdealSheaf_comap_ideal {T : Scheme.{u}} (g : T ⟶ Spec (CommRingCat.of B)) (π : B) (U : T.affineOpens) :
    ((idealSheafSpanSingleton π).comap g).ideal U = Ideal.span {toSections g U.1 π} := by
  rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE (idealSheafSpanSingleton π) g ⟨⊤, isAffineOpen_top _⟩ U le_top, idealSheafSpanSingleton,
    Desingularization.Blowup.specIdealSheaf_ideal_top, Ideal.map_map, Ideal.map_span, Set.image_singleton]
  rfl

theorem support_principalIdealSheaf_comap {T : Scheme.{u}} (g : T ⟶ Spec (CommRingCat.of B)) (π : B) :
    (((idealSheafSpanSingleton π).comap g).support : Set T) = g.base ⁻¹' zeroLocus π := by
  rw [Scheme.IdealSheafData.support_comap, ← support_principalIdealSheaf]; rfl

theorem le_radical_of_support_subset {T : Scheme.{u}} {I J : T.IdealSheafData} (h : (J.support : Set T) ⊆ I.support)
    (U : T.affineOpens) : I.ideal U ≤ (J.ideal U).radical := by
  have hle := Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp (show J.support ≤ I.support from h)
  rw [Scheme.IdealSheafData.vanishingIdeal_support] at hle
  have := hle U
  rwa [Scheme.IdealSheafData.radical_ideal] at this

theorem exists_mem_nonZeroDivisors_of_isEffectiveCartier {T : Scheme.{u}} (g : T ⟶ Spec (CommRingCat.of B)) (π : B) {I : T.IdealSheafData}
    (hI : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I) (h : g.base ⁻¹' zeroLocus π ⊆ I.support) (x : T) :
    ∃ U : T.affineOpens, x ∈ U.1 ∧ toSections g U.1 π ∈ nonZeroDivisors Γ(T, U.1) := by
  obtain ⟨U, f, hx, hf, hU⟩ := hI x
  refine ⟨U, hx, ?_⟩
  have h1 := le_radical_of_support_subset (I := I) (J := (idealSheafSpanSingleton π).comap g) (by rw [support_principalIdealSheaf_comap]; exact h) U
  rw [hU, principalIdealSheaf_comap_ideal] at h1
  obtain ⟨n, hn⟩ := h1 (Ideal.mem_span_singleton_self f)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hn
  have := pow_mem hf n
  rw [← hc] at this
  exact (mul_mem_nonZeroDivisors.1 this).2

theorem isEffectiveCartier_principalIdealSheaf_comap {T : Scheme.{u}} (g : T ⟶ Spec (CommRingCat.of B)) (π : B) {I : T.IdealSheafData}
    (hI : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I) (h : g.base ⁻¹' zeroLocus π ⊆ I.support) : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((idealSheafSpanSingleton π).comap g) := by
  intro x
  obtain ⟨U, hx, hU⟩ := exists_mem_nonZeroDivisors_of_isEffectiveCartier g π hI h x
  exact ⟨U, _, hx, hU, principalIdealSheaf_comap_ideal g π U⟩

theorem isBlowup_mul_of_isEffectiveCartier_comap {X X' : Scheme.{u}} {b : X' ⟶ X} {J E : X.IdealSheafData} (h : Desingularization.Blowup.IsBlowupAlongIdealSheaf b J)
    (hE : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (E.comap b)) : Desingularization.Blowup.IsBlowupAlongIdealSheaf b (E * J) := by
  refine ⟨?_, fun W g hg => h.2 W g ?_⟩
  · rw [Scheme.IdealSheafData.comap_mul]; exact Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_mul hE h.1
  · rw [Scheme.IdealSheafData.comap_mul] at hg; exact Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_right_of_mul hg

theorem support_mul {X : Scheme.{u}} (E J : X.IdealSheafData) :
    ((E * J).support : Set X) = (E.support : Set X) ∪ J.support := by
  rw [Scheme.IdealSheafData.support_mul]; rfl

theorem isEffectiveCartier_principalIdealSheaf {π : B} (h : π ∈ nonZeroDivisors B) : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (idealSheafSpanSingleton π) := by
  intro x
  refine ⟨⟨⊤, isAffineOpen_top _⟩, (Scheme.ΓSpecIso (CommRingCat.of B)).inv π, trivial, ?_, ?_⟩
  · exact Desingularization.Blowup.map_mem_nonZeroDivisors_of_iso (Scheme.ΓSpecIso (CommRingCat.of B)).symm h
  · rw [idealSheafSpanSingleton, Desingularization.Blowup.specIdealSheaf_ideal_top, Ideal.map_span, Set.image_singleton]

theorem resolvesOverZeroLocusOfCentered : ResolvesOverZeroLocusOfCentered.{u} := by
  intro B _ _ π hπ h S' b J hb hJ
  refine h S' b (idealSheafSpanSingleton π * J) (isBlowup_mul_of_isEffectiveCartier_comap hb (BlowupCompIsBlowup.isLocallyGeneratedByNonZeroDivisor_comap_of_isBlowupAlongIdealSheaf hb (isEffectiveCartier_principalIdealSheaf hπ))) ?_
  rw [support_mul, support_principalIdealSheaf]; exact Set.union_eq_left.2 hJ

theorem zeroLocus_eq_of_associated {π π' : B} (h : Associated π π') : zeroLocus π = zeroLocus π' := by
  ext x
  obtain ⟨u, rfl⟩ := h
  exact (Ideal.mul_unit_mem_iff_mem _ u.isUnit).symm

theorem preimage_zeroLocus {C : Type u} [CommRing C] (φ : B →+* C) (π : B) :
    (Spec.map (CommRingCat.ofHom φ)).base ⁻¹' zeroLocus π = zeroLocus (φ π) := rfl

theorem invariance_under_isIso : CenteredResolutionOfRingEquivAssociated.{u} := by
  intro R R' _ _ e π π' hπ h S' b J hb hJ
  let E : Spec (CommRingCat.of R') ≅ Spec (CommRingCat.of R) := Scheme.Spec.mapIso e.toCommRingCatIso.op
  have hE : E.hom.base ⁻¹' zeroLocus π = zeroLocus π' := (preimage_zeroLocus (e : R →+* R') π).trans (zeroLocus_eq_of_associated hπ)
  have hJ' : ((J.comap E.inv).support : Set _) = zeroLocus π := by
    rw [Scheme.IdealSheafData.support_comap]
    show E.inv.base ⁻¹' (J.support : Set _) = _
    rw [hJ, ← hE]
    ext x
    show E.hom.base (E.inv.base x) ∈ zeroLocus π ↔ _
    rw [← Scheme.Hom.comp_apply, E.inv_hom_id]; rfl
  obtain ⟨a, W, ρ, h1, h2, h3⟩ := h S' (b ≫ E.hom) _ (hb.comp_iso_hom E) hJ'
  refine ⟨a, W, ρ, h1, fun x hx => ⟨(h2 hx).1, ?_⟩, fun w hw => h3 w ?_⟩
  · have := (h2 hx).2
    rw [← hE]; simpa using this
  · rw [← hE] at hw; simpa using hw

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.LocalResolvability
