import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SchemeLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.SurjectivePresentationCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.RegularPowerSeriesRings
open AlgebraicGeometry CategoryTheory Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

open Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution Desingularization.LogResolution.JacobianResolution.IntermediateLocalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

namespace SpanSingletonComap

theorem idealSheafSpanSingleton_comap_specMap {B B₂ : Type u} [CommRing B] [CommRing B₂] (ψ : B →+* B₂) (π : B) :
    (idealSheafSpanSingleton π).comap (Spec.map (CommRingCat.ofHom ψ)) = idealSheafSpanSingleton (ψ π) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [idealSheafSpanSingleton_comap_ideal, ← Scheme.IdealSheafData.comap_id (idealSheafSpanSingleton (ψ π)), idealSheafSpanSingleton_comap_ideal]
  congr 2
  have e1 : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), f.appLE ⊤ ⊤ le_top = f.appTop :=
    fun f => f.appLE_eq_app (U := ⊤)
  have e2 := congrArg (fun k => k.hom π) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at e2
  simp only [Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution.sectionsRingHom, CommRingCat.hom_comp, RingHom.comp_apply, e1]
  exact e2.symm

end SpanSingletonComap

theorem hasLogResolutionNearOfBlowupProdElkik (hD : ExistsJacobianDvdOfSpanEq.{u}) (hR : SpecHasLogResolutionOfLocalizationSub.{u}) (hDr : SpecHasLogResolutionOfDvdPow.{u}) (hO : HasLogResolutionAfterBlowupOfSpec.{u}) : HasLogResolutionNearOfBlowupProdElkik.{u} := by
  intro hSpecLogResJacobian p _ κ _ _ hκ m N B _ φ hφ c col hcol π M j' ht hM Y₁ b hb hπ y _
  have := (JacobianCriterion.ambientRingsRegularWithPBasis (p := p) κ hκ m N).1
  have : IsNoetherianRing B := isNoetherianRing_of_surjective _ _ φ hφ
  set I := prodElkikIdealWithVars φ (fun i => MvPolynomial.X (col i)) * j' with hIdef
  obtain ⟨e, he⟩ := hb.exists_iso (Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec I)
  obtain ⟨g, Q, hQ⟩ : ∃ g : I, e.hom.base y ∈ Set.range (Desingularization.Blowup.affineBlowupChart I g).base :=
    ⟨(Desingularization.Blowup.affineBlowupAffineOpenCover I).idx _, (Desingularization.Blowup.affineBlowupAffineOpenCover I).covers _⟩
  let β := Desingularization.Blowup.chartRingHom I g
  have hL : IsIntermediateLocalizationAway β (g : B) := isIntermediateLocalizationAway_chartRingHom I g
  have hmul : I.map β = Ideal.span {β g} := Desingularization.Blowup.map_chartRingHom_eq_span_singleton I g
  have := PrimeSpectrum.isPrime Q
  obtain ⟨S, a, haQ, hal, l, F, D, h, hF, hh, hDk, hdv⟩ :=
    hD _ _ _ φ β c (fun i => MvPolynomial.X (col i)) j' (β g) hL.nzd hmul (PrimeSpectrum.asIdeal Q)
  obtain ⟨n, a', ha', hL₂⟩ := hL.exists_comp_localizationAway a
  let lam : HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I g) →+* Localization.Away a :=
    algebraMap _ _
  have hu : IsUnit (lam a) := IsLocalization.Away.algebraMap_isUnit a
  have hg : β g ∣ β π ^ M := by
    have : β (π ^ M) ∈ I.map β := Ideal.mem_map_of_mem _ hM
    rw [hmul, Ideal.mem_span_singleton, map_pow] at this
    exact this
  have hg' : lam (β g) ∣ lam (β π) ^ M := by rw [← map_pow]; exact map_dvd lam hg
  have hc : (lam.comp β) (g * a') ∣ (lam.comp β) π ^ (M + M * n) := by
    rw [RingHom.comp_apply, RingHom.comp_apply, map_mul, ← ha', map_mul, map_mul, map_pow, pow_add,
      pow_mul]
    exact mul_dvd_mul hg' ((hu.mul_right_dvd).2 (pow_dvd_pow_of_dvd hg' n))
  have hx : (lam.comp β) (φ (h * jacobianDet D F)) ∣ (lam.comp β) π ^ (M + M * n) := by
    have h1 := map_dvd lam hdv
    rw [map_mul lam (β g) a, hu.dvd_mul_right] at h1
    rw [pow_add]
    exact (h1.trans hg').trans (dvd_mul_right _ _)
  have hZ := hR hSpecLogResJacobian p κ hκ m N B (Localization.Away a) φ hφ (lam.comp β) _ π hL₂ _ l F D h
    (fun i => (RingHom.mem_ker).1 (hF i)) (fun f hf => hh f ((RingHom.mem_ker).2 hf)) hc hx ht
    (S : Set (Fin c)) (fun i => col i.1) (fun i k hik => Subtype.ext (hcol hik))
    (fun j i => hDk j i.1 i.2)
  have hZ₁ := hDr (Localization.Away a) ((lam.comp β) π) (Fin c)
    (fun i => (lam.comp β) (φ (MvPolynomial.X (col i)))) (S : Set (Fin c)) (fun i hi => by
      refine ⟨M, ?_⟩
      have h1 := map_dvd lam (hal i hi)
      rw [map_mul lam (β g) a, hu.dvd_mul_right] at h1
      rw [RingHom.comp_apply, RingHom.comp_apply, ← map_pow]
      exact h1.trans (by rw [map_pow]; exact hg')) hZ
  have : IsNoetherianRing (Localization.Away a) := by
    letI := (lam.comp β).toAlgebra
    exact Algebra.FiniteType.isNoetherianRing B _ (h := hL₂.ft)
  have hZ' := hO _ _ (Fin c) _ (hL₂.map_mem_nonZeroDivisors_of_mem_nonZeroDivisors hπ) hZ₁
  let j : Spec (CommRingCat.of (Localization.Away a)) ⟶ Y₁ :=
    Spec.map (CommRingCat.ofHom lam) ≫ Desingularization.Blowup.affineBlowupChart I g ≫ e.inv
  have hjb : j ≫ b = Spec.map (CommRingCat.ofHom (lam.comp β)) := by
    simp only [j, Category.assoc, ← he, Iso.inv_hom_id_assoc, Desingularization.Blowup.affineBlowupChart_comp_toSpec]
    rw [← Spec.map_comp]
    rfl
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom lam)) := IsOpenImmersion.of_isLocalization a
  have hpb : ∀ z : B, ((idealSheafSpanSingleton z).comap b).comap j = idealSheafSpanSingleton ((lam.comp β) z) := fun z => by
    rw [← Scheme.IdealSheafData.comap_comp, hjb, SpanSingletonComap.idealSheafSpanSingleton_comap_specMap]
  refine ⟨Spec (CommRingCat.of (Localization.Away a)), j, inferInstance, ?_, ?_⟩
  · have hr : Q ∈ Set.range (PrimeSpectrum.comap lam) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away a) a]
      exact haQ
    obtain ⟨Q', hQ'⟩ := hr
    refine ⟨Q', ?_⟩
    have : (Spec.map (CommRingCat.ofHom lam)).base Q' = Q := hQ'
    show e.inv.base ((Desingularization.Blowup.affineBlowupChart I g).base ((Spec.map (CommRingCat.ofHom lam)).base Q')) = y
    rw [this, hQ]
    exact congrArg (fun f : Y₁ ⟶ Y₁ => f.base y) e.hom_inv_id
  · have hdd : comapFamily (comapFamily (fun i => idealSheafSpanSingleton (φ (MvPolynomial.X (col i)))) b) j =
        fun i => idealSheafSpanSingleton ((lam.comp β) (φ (MvPolynomial.X (col i)))) := funext fun i => hpb _
    rw [hpb, hdd]
    exact hZ'

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
