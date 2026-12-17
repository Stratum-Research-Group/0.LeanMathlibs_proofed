import Desingularization.FunctorialResolution.PluckerQuotient.UniversalSubstitution
import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientFromSeparatingFamily
import Desingularization.FunctorialResolution.OrbitSeparation.ExistenceOfSeparatingFamilies
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.PluckerQuotient

open Matrix Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable section

variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] {r : ℕ}

lemma baseIdeal_le_saturatedIdeal {L : ℕ} (f : R) (κ : Fin L → MvPolynomial (Fin r × Fin r) R) (N : ℕ) :
    baseIdeal (k := k) f κ N ≤ saturatedIdeal (k := k) f κ N := by
  intro a ha
  rw [saturatedIdeal, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  exact Submodule.zero_mem _

lemma isRadical_saturatedIdeal {L : ℕ} (f : R) (κ : Fin L → MvPolynomial (Fin r × Fin r) R) (N : ℕ) :
    (saturatedIdeal (k := k) f κ N).IsRadical := by
  exact (PrimeSpectrum.isRadical_vanishingIdeal _).comap _

namespace OrbitSeparatingFamily

variable {e' : Fin r → ℕ} {I : Ideal (FrameGroupoidRing k R r)} {f₀ : R} (d : OrbitSeparatingFamily k R r e' I f₀)

theorem baseIdeal_stable_of_point {f : R} (hff : d.pluckerUnitElement ∣ f) {D : Type u} [CommRing D] [Algebra k D] (g₀ : GL (Fin r) D)
    (u v : Dˣ) (b : Fin d.pluckerDim → D) (hb : ∀ a ∈ baseIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent, MvPolynomial.aeval b a = 0)
    (a : MvPolynomial (Fin d.pluckerDim) k) (ha : a ∈ baseIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent) :
    MvPolynomial.aeval ((_root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval d.pluckerRepresentation g₀ u v).mulVec b) a = 0 := by
  have hker : Ideal.map (MvPolynomial.map (algebraMap k D))
      (baseIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent) ≤
      RingHom.ker (MvPolynomial.aeval (R := D) b).toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_map_algebraMap]
    exact hb x hx
  have hmem := hker (d.baseIdeal_stable hff g₀ u v a ha)
  rw [RingHom.mem_ker] at hmem
  rw [← hmem]
  have hcomp : ((MvPolynomial.aeval (R := D) b).restrictScalars k).comp
      (substituteRepresentation d.pluckerRepresentation g₀ u v) =
      MvPolynomial.aeval ((_root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval
        d.pluckerRepresentation g₀ u v).mulVec b) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [substituteRepresentation, Matrix.mulVec, dotProduct]
  exact (congrArg (fun φ => φ a) hcomp).symm

theorem universalSubstitution_mem {f : R} (hff : d.pluckerUnitElement ∣ f) (hflat : (quotientAlgebraMap (k := k) f d.pluckerPolynomial d.pluckerDetExponent).Flat) (h : MvPolynomial (Fin d.pluckerDim) k)
    (hh : h ∈ saturatedIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent) :
    universalSubstitution d.pluckerRepresentation h ∈ Ideal.map (algebraMap (MvPolynomial (Fin d.pluckerDim) k) (UniversalRing k r d.pluckerDim)) (saturatedIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent) := by
  have hrad : (Ideal.map (algebraMap (MvPolynomial (Fin d.pluckerDim) k) (UniversalRing k r d.pluckerDim))
      (saturatedIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent)).IsRadical := by
    have h₁ : (Ideal.map (MvPolynomial.C : MvPolynomial (Fin d.pluckerDim) k →+* UniversalPolynomialRing k r d.pluckerDim)
        (saturatedIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent)).IsRadical :=
      isRadical_map_C _ (isRadical_saturatedIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent)
    have h₂ := isRadical_map_algebraMap_of_isLocalization (S := UniversalRing k r d.pluckerDim)
      (Submonoid.powers (universalDenominator k r d.pluckerDim)) h₁
    rwa [Ideal.map_map, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_eq] at h₂
  rw [← hrad.radical, Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨hJP, hP⟩
  let K := FractionRing (UniversalRing k r d.pluckerDim ⧸ P)
  let ψ : UniversalRing k r d.pluckerDim →ₐ[k] K :=
    (IsScalarTower.toAlgHom k (UniversalRing k r d.pluckerDim ⧸ P) K).comp (Ideal.Quotient.mkₐ k P)
  have hψ : ∀ x, ψ x = 0 ↔ x ∈ P := by
    intro x
    simp only [ψ, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk]
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  rw [← hψ, map_universalSubstitution]
  set c : Fin d.pluckerDim → K := fun j => ψ (universalCoordinate k r d.pluckerDim j) with hc
  have hcJ : ∀ a ∈ saturatedIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent,
      MvPolynomial.aeval c a = 0 := by
    intro a ha
    have hval : ψ (algebraMap (MvPolynomial (Fin d.pluckerDim) k) (UniversalRing k r d.pluckerDim) a) =
        MvPolynomial.aeval c a := by
      have hφ : (ψ.comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin d.pluckerDim) k)
          (UniversalRing k r d.pluckerDim))) = MvPolynomial.aeval c := by
        apply MvPolynomial.algHom_ext
        intro j
        simp [hc, universalCoordinate]
      exact congrArg (fun φ => φ a) hφ
    rw [← hval, hψ]
    exact hJP (Ideal.mem_map_of_mem _ ha)
  set g := (Matrix.GeneralLinearGroup.map ψ.toRingHom) (universalGL k r d.pluckerDim) with hg
  set u' := (Units.map (ψ.toRingHom : UniversalRing k r d.pluckerDim →* K)) (universalFirstUnit k r d.pluckerDim) with hu'
  set v' := (Units.map (ψ.toRingHom : UniversalRing k r d.pluckerDim →* K)) (universalSecondUnit k r d.pluckerDim) with hv'
  by_contra hne
  have hpt : GroupoidQuotient.PointOfIdeals (baseIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent)
      (saturatedIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent)
      ((GroupoidQuotient.representationEval d.pluckerRepresentation g u' v').mulVec c) := by
    refine ⟨d.baseIdeal_stable_of_point hff g u' v' c
      (fun a ha => hcJ a (baseIdeal_le_saturatedIdeal (k := k) f _ _ ha)), ?_⟩
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hh) (isUnit_iff_ne_zero.mpr hne)
  have hback := d.mem_image_representationEval_mulVec hff hflat _ g⁻¹ u'⁻¹ v'⁻¹ hpt
  have hrep := (d.isRepresentation_pluckerRepresentation K).1 g⁻¹ g u'⁻¹ u' v'⁻¹ v'
  rw [inv_mul_cancel, inv_mul_cancel, inv_mul_cancel,
    (d.isRepresentation_pluckerRepresentation K).2.1 1] at hrep
  rw [Matrix.mulVec_mulVec, ← hrep] at hback
  simp only [Units.val_one, one_smul, Matrix.one_mulVec] at hback
  have hbot : Ideal.map (MvPolynomial.aeval c).toRingHom
      (saturatedIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent) = ⊥ := by
    rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
    intro a ha
    simp [Ideal.mem_comap, hcJ a ha]
  exact bot_ne_top (hbot.symm.trans hback.2)

theorem saturatedIdeal_stable {f : R} (hff : d.pluckerUnitElement ∣ f) (hflat : (quotientAlgebraMap (k := k) f d.pluckerPolynomial d.pluckerDetExponent).Flat) {D : Type u} [CommRing D]
    [Algebra k D] (g₀ : GL (Fin r) D) (u v : Dˣ) (h : MvPolynomial (Fin d.pluckerDim) k)
    (hh : h ∈ saturatedIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent) :
    substituteRepresentation d.pluckerRepresentation g₀ u v h ∈ Ideal.map (MvPolynomial.map (algebraMap k D)) (saturatedIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent) := by
  have h₄ := d.universalSubstitution_mem hff hflat h hh
  have h₅ := Ideal.mem_map_of_mem
    (universalSpecialization (k := k) (r := r) (L := d.pluckerDim) g₀ u v :
      UniversalRing k r d.pluckerDim →+* MvPolynomial (Fin d.pluckerDim) D) h₄
  have hc : (universalSpecialization (k := k) (r := r) (L := d.pluckerDim) g₀ u v :
      UniversalRing k r d.pluckerDim →+* MvPolynomial (Fin d.pluckerDim) D).comp
        (algebraMap (MvPolynomial (Fin d.pluckerDim) k) (UniversalRing k r d.pluckerDim)) =
      MvPolynomial.map (algebraMap k D) :=
    universalSpecialization_comp g₀ u v
  rw [Ideal.map_map, hc] at h₅
  simpa [universalSpecialization_universalSubstitution] using h₅

end OrbitSeparatingFamily

end

end Desingularization.FunctorialResolution.PluckerQuotient

namespace Desingularization.FunctorialResolution.GroupoidQuotient

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.PluckerQuotient

theorem stable_group_quotient : Desingularization.FunctorialResolution.GroupoidQuotient.StableGroupQuotient.{u} := by
  intro k R _ _ _ _ _ _ _ r e e' I f₀ hf₀ hsrc htgt hsub htor hcomm
  obtain ⟨a, n, dl, N, ρW, Kmat, ha0, hfa, hdiag, hinv, hspan, hequi, hweight⟩ :=
    OrbitSeparation.exists_orbit_separating_family k R r e e' I f₀ hf₀ hsrc htgt hsub htor hcomm
  let d : OrbitSeparatingFamily k R r e' I f₀ :=
    ⟨a, n, dl, N, ρW, Kmat, ha0, hfa, hdiag, hinv, hspan, hequi, hweight⟩
  obtain ⟨f, hf0, hdf, hflatAll⟩ := flat_orbit_map_over_dense_open k R r d.pluckerDim
    d.pluckerDetExponent d.pluckerPolynomial d.pluckerRepresentation d.pluckerUnitElement
    d.pluckerUnitElement_ne_zero d.isRepresentation_pluckerRepresentation
    (fun D _ _ σ g g₀ _ => d.coordinateEval_mul_inv σ g g₀)
  have hflat : (quotientAlgebraMap (k := k) f d.pluckerPolynomial d.pluckerDetExponent).Flat :=
    hflatAll (coordinateMap f d.pluckerPolynomial d.pluckerDetExponent) (coordinateMap_X f _ _)
  have hf₀f : f₀ ∣ f := (d.dvd_baseUnitElement.trans (dvd_mul_right _ _)).trans hdf
  refine ⟨f, d.pluckerDim, d.pluckerDetExponent, 0, d.pluckerRepresentation,
    baseIdeal f d.pluckerPolynomial d.pluckerDetExponent,
    saturatedIdeal f d.pluckerPolynomial d.pluckerDetExponent, d.pluckerPolynomial,
    coordinateMap f d.pluckerPolynomial d.pluckerDetExponent, ?_, ?_⟩
  · unfold QuotientConditions
    refine ⟨hf0, hf₀f, d.isRepresentation_pluckerRepresentation, coordinateMap_X f _ _,
      fun h hh => d.smooth_imageChart hsrc hf0 hdf hflat h hh,
      fun D _ _ b g₀ u v hb => d.mem_image_representationEval_mulVec hdf hflat b g₀ u v hb,
      fun D _ _ σ g l hσ => coordinatePoint_mem_image f _ _ hflat σ g l hσ,
      ⟨fun a ha => ha, fun h hh => d.smooth_chartMap hsrc hdf hflat h hh⟩,
      fun P hB hJ => surjectivity_on_primes f _ _ P hB hJ,
      fun D _ _ σ σ' g g' l l' hσ hσ' heq =>
        d.exists_arrow_of_coordinateEval_proportional hdf σ σ' g g' l l' hσ hσ' heq,
      fun D _ _ σ σ' g g' x hσ hσ' hx hs ht hm =>
        d.coordinateEval_proportional_of_arrow hdf σ σ' g g' x hσ hσ' hx hs ht hm,
      fun D _ _ σ g g₀ _ => d.coordinateEval_mul_inv σ g g₀, ?_⟩
    intro D _ _ σ g g' u hσ hg
    rw [d.coordinateEval_weightTorus hdf σ g g' u hσ hg]
  · intro D _ _ g₀ u v
    exact ⟨fun h hh => d.baseIdeal_stable hdf g₀ u v h hh,
      fun h hh => d.saturatedIdeal_stable hdf hflat g₀ u v h hh⟩

end Desingularization.FunctorialResolution.GroupoidQuotient
