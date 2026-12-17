import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousInvolutionAndDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.InvolutionOfAdditivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LocalTranslations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses MvPolynomial

namespace ChartProjection

variable (p : ℕ) [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S]

noncomputable abbrev torsorDenominator (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C) :=
  (∏ i ∈ C.xs, X (Sum.inl i)) * ∏ e : Fin r', X (Sum.inr e)

noncomputable def varImage (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) : Fin n ⊕ Fin r' → TorsorAlgebra p C C.xs r'
  | Sum.inl i => if hi : i ∈ C.xs then torsorVar p C C.xs r' (Sum.inl ⟨i, hi⟩) else 0
  | Sum.inr e => torsorVar p C C.xs r' (Sum.inr e)

noncomputable def projectionPolyHom (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C) →+* TorsorAlgebra p C C.xs r' :=
  eval₂Hom ((algebraMap (MvPolynomial (↥C.xs ⊕ Fin r') (QuotientPMonomial p C)) (TorsorAlgebra p C C.xs r')).comp MvPolynomial.C) (varImage p C r')

theorem chartProjectionPoly_denominator (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) :
    projectionPolyHom p C r' (torsorDenominator p C r') = algebraMap _ (TorsorAlgebra p C C.xs r') (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorDenominator p C C.xs r') := by
  simp only [torsorDenominator, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorDenominator, map_mul, map_prod, projectionPolyHom, coe_eval₂Hom, eval₂_X]
  congr 1
  rw [← Finset.prod_coe_sort C.xs]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [varImage, i.2]

theorem isUnit_chartProjectionPoly_denominator (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) : IsUnit (projectionPolyHom p C r' (torsorDenominator p C r')) := by
  rw [chartProjectionPoly_denominator]
  exact IsLocalization.Away.algebraMap_isUnit _

noncomputable def projection (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) : TorsorCoordRing p C r' →+* TorsorAlgebra p C C.xs r' :=
  IsLocalization.Away.lift (torsorDenominator p C r') (isUnit_chartProjectionPoly_denominator p C r')

theorem chartProjection_algebraMap (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) (q : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)) :
    projection p C r' (algebraMap _ _ q) = projectionPolyHom p C r' q :=
  IsLocalization.Away.lift_eq _ _ q

noncomputable def sectionPolyHom (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) : MvPolynomial (↥C.xs ⊕ Fin r') (QuotientPMonomial p C) →+* TorsorCoordRing p C r' :=
  eval₂Hom ((algebraMap (MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)) (TorsorCoordRing p C r')).comp MvPolynomial.C)
    (Sum.elim (fun i : ↥C.xs => torsorCoordVar p C r' (Sum.inl i.1)) (fun e => torsorCoordVar p C r' (Sum.inr e)))

theorem chartSectionPoly_denominator (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) :
    sectionPolyHom p C r' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorDenominator p C C.xs r') = algebraMap _ (TorsorCoordRing p C r') (torsorDenominator p C r') := by
  simp only [torsorDenominator, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorDenominator, map_mul, map_prod, sectionPolyHom, coe_eval₂Hom, eval₂_X, Sum.elim_inl, Sum.elim_inr]
  congr 1
  exact Finset.prod_coe_sort C.xs (fun x => algebraMap _ (TorsorCoordRing p C r') (X (Sum.inl x) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)))

theorem isUnit_chartSectionPoly_denominator (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) : IsUnit (sectionPolyHom p C r' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorDenominator p C C.xs r')) := by
  rw [chartSectionPoly_denominator]
  exact IsLocalization.Away.algebraMap_isUnit _

noncomputable def sectionHom (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) : TorsorAlgebra p C C.xs r' →+* TorsorCoordRing p C r' :=
  IsLocalization.Away.lift (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorDenominator p C C.xs r') (isUnit_chartSectionPoly_denominator p C r')

theorem chartSection_algebraMap (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) (q : MvPolynomial (↥C.xs ⊕ Fin r') (QuotientPMonomial p C)) :
    sectionHom p C r' (algebraMap _ _ q) = sectionPolyHom p C r' q :=
  IsLocalization.Away.lift_eq _ _ q

theorem chartProjection_comp_chartSection (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) : (projection p C r').comp (sectionHom p C r') = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorDenominator p C C.xs r'))
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [chartSection_algebraMap, sectionPolyHom, chartProjection_algebraMap, projectionPolyHom]
  · intro v
    rcases v with i | e
    · simp [chartSection_algebraMap, sectionPolyHom, chartProjection_algebraMap, projectionPolyHom, varImage, i.2]
    · simp [chartSection_algebraMap, sectionPolyHom, chartProjection_algebraMap, projectionPolyHom, varImage]

end ChartProjection

namespace ChartProjection

variable (p : ℕ) [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S]

noncomputable abbrev unusedVarsIdeal (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) : Ideal (TorsorCoordRing p C r') :=
  Ideal.span {x | ∃ i ∉ C.xs, x = torsorCoordVar p C r' (Sum.inl i)}

theorem isChartProjection_chartProjection (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) : IsStandardProjection p C r' (projection p C r') := by
  refine ⟨fun s => ?_, fun i hi => ?_, fun e => ?_, fun i hi => ?_⟩
  · simp [chartProjection_algebraMap, projectionPolyHom]
  · simp [chartProjection_algebraMap, projectionPolyHom, varImage, hi]
  · simp [chartProjection_algebraMap, projectionPolyHom, varImage]
  · simp [chartProjection_algebraMap, projectionPolyHom, varImage, hi]

theorem eq_of_isChartProjection {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {r' : ℕ} {pr₁ pr₂ : TorsorCoordRing p C r' →+* TorsorAlgebra p C C.xs r'} (h₁ : IsStandardProjection p C r' pr₁)
    (h₂ : IsStandardProjection p C r' pr₂) : pr₁ = pr₂ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (torsorDenominator p C r'))
  apply MvPolynomial.ringHom_ext
  · intro a
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    simp only [RingHom.comp_apply]
    exact (h₁.1 s).trans (h₂.1 s).symm
  · intro v
    simp only [RingHom.comp_apply]
    rcases v with i | e
    · by_cases hi : i ∈ C.xs
      · exact (h₁.2.1 i hi).trans (h₂.2.1 i hi).symm
      · exact (h₁.2.2.2 i hi).trans (h₂.2.2.2 i hi).symm
    · exact (h₁.2.2.1 e).trans (h₂.2.2.1 e).symm

theorem mk_comp_chartSection_comp_chartProjection (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) :
    (Ideal.Quotient.mk (unusedVarsIdeal p C r')).comp ((sectionHom p C r').comp (projection p C r')) = Ideal.Quotient.mk (unusedVarsIdeal p C r') := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (torsorDenominator p C r'))
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [chartProjection_algebraMap, projectionPolyHom, chartSection_algebraMap, sectionPolyHom]
  · intro v
    rcases v with i | e
    · by_cases hi : i ∈ C.xs
      · simp [chartProjection_algebraMap, projectionPolyHom, chartSection_algebraMap, sectionPolyHom, varImage, hi]
      · have hm : torsorCoordVar p C r' (Sum.inl i) ∈ unusedVarsIdeal p C r' := Ideal.subset_span ⟨i, hi, rfl⟩
        simp only [RingHom.comp_apply, chartProjection_algebraMap, projectionPolyHom, coe_eval₂Hom, eval₂_X, varImage, hi, dif_neg, not_false_eq_true, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr hm).symm
    · simp [chartProjection_algebraMap, projectionPolyHom, chartSection_algebraMap, sectionPolyHom, varImage]

theorem chartProjection_surjective (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) : Function.Surjective (projection p C r') := fun y =>
  ⟨sectionHom p C r' y, by rw [← RingHom.comp_apply, chartProjection_comp_chartSection]; rfl⟩

theorem ker_chartProjection (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) : RingHom.ker (projection p C r') = unusedVarsIdeal p C r' := by
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker] at hx
    have := RingHom.congr_fun (mk_comp_chartSection_comp_chartProjection p C r') x
    simp only [RingHom.comp_apply, hx, map_zero] at this
    exact Ideal.Quotient.eq_zero_iff_mem.mp this.symm
  · rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact (isChartProjection_chartProjection p C r').2.2.2 i hi

end ChartProjection

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartProjection in
theorem existsChartProjection (p : ℕ) [Fact p.Prime] : ExistsUniqueStandardProjection.{u} p := by
  intro n S _ C r'
  exact ⟨projection p C r', isChartProjection_chartProjection p C r', chartProjection_surjective p C r', ker_chartProjection p C r',
    fun pr' h' => eq_of_isChartProjection p h' (isChartProjection_chartProjection p C r')⟩

namespace ChartProjection

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S]

noncomputable def descendedMap {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {r' nB : ℕ} (τL : LocalTranslation p C r' nB) : ZeroSectionNbhdMap (TorsorAlgebra p C C.xs r') nB where
  h := MvPolynomial.map (projection p C r') τL.h
  h0 := by rw [constantCoeff_map, τL.h0, map_one]
  tau := (IsLocalization.Away.lift τL.h (g := (algebraMap _ (Localization.Away (MvPolynomial.map (projection p C r') τL.h))).comp
      (MvPolynomial.map (projection p C r'))) (IsLocalization.Away.algebraMap_isUnit _)).comp (τL.tau.comp (sectionHom p C r'))

noncomputable def projectionLocalization {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {r' nB : ℕ} (τL : LocalTranslation p C r' nB) :
    Localization.Away τL.h →+* Localization.Away (MvPolynomial.map (projection p C r') τL.h) :=
  IsLocalization.Away.lift τL.h (g := (algebraMap _ (Localization.Away (MvPolynomial.map (projection p C r') τL.h))).comp
      (MvPolynomial.map (projection p C r'))) (IsLocalization.Away.algebraMap_isUnit _)

theorem localizedProjection_comp_algebraMap {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {r' nB : ℕ} (τL : LocalTranslation p C r' nB) :
    (projectionLocalization τL).comp (algebraMap (MvPolynomial (Fin nB) (TorsorCoordRing p C r')) (Localization.Away τL.h)) =
      (algebraMap (MvPolynomial (Fin nB) (TorsorAlgebra p C C.xs r')) (Localization.Away (MvPolynomial.map (projection p C r') τL.h))).comp
        (MvPolynomial.map (projection p C r')) :=
  IsLocalization.Away.lift_comp _ _

set_option synthInstance.maxHeartbeats 80000 in
theorem tau_chartProjection {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {r' nB : ℕ} (τL : LocalTranslation p C r' nB) (hU : FixesUnusedVars τL) (e : TorsorCoordRing p C r') :
    (descendedMap τL).tau (projection p C r' e) = projectionLocalization τL (τL.tau e) := by
  have hker : RingHom.ker (projection p C r') ≤ RingHom.ker ((projectionLocalization τL).comp τL.tau) := by
    rw [ker_chartProjection, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    change projectionLocalization τL (τL.tau (torsorCoordVar p C r' (Sum.inl i))) = 0
    rw [hU i hi, structureMap, RingHom.comp_apply, ← RingHom.comp_apply (projectionLocalization τL), localizedProjection_comp_algebraMap]
    simp [(isChartProjection_chartProjection p C r').2.2.2 i hi]
  have hd : e - sectionHom p C r' (projection p C r' e) ∈ RingHom.ker (projection p C r') := by
    rw [RingHom.mem_ker, map_sub, ← RingHom.comp_apply (projection p C r') (sectionHom p C r'), chartProjection_comp_chartSection, RingHom.id_apply, sub_self]
  have h1 := hker hd
  rw [RingHom.mem_ker] at h1
  have h2 : ((projectionLocalization τL).comp τL.tau) e = ((projectionLocalization τL).comp τL.tau) (sectionHom p C r' (projection p C r' e)) :=
    sub_eq_zero.mp (by rw [← ((projectionLocalization τL).comp τL.tau).map_sub]; exact h1)
  exact h2.symm

end ChartProjection

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartProjection in
theorem existsTauDescent (p : ℕ) [Fact p.Prime] : ZeroSectionNbhdMapDescends.{u} p := by
  intro n S _ C r' nB τL pr' hpr hU
  obtain rfl := eq_of_isChartProjection p hpr (isChartProjection_chartProjection p C r')
  exact ⟨descendedMap τL, rfl, projectionLocalization τL, localizedProjection_comp_algebraMap τL, tau_chartProjection τL hU⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
