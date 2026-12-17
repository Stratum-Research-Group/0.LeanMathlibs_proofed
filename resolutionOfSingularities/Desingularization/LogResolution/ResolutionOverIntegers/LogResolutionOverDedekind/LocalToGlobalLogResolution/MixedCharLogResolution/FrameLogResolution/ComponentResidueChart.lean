import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CompositeSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.Conductor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DominationNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CompositeSubalgebra

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ConductorOfNormalization

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]

theorem residueMap_eq_zero_iff : ∀ y : h.O, h.ρ y = 0 ↔ ¬ IsUnitIn h.O (y : K) := h.res.2

theorem isNormalVariety_modelSpace : IsNormalVariety h.Wa := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).var h.model).1

theorem component_mem_modelSpace : h.O ∈ h.Wa := by
  have hd := (h.dd.1 0).2 h.O h.hO
  exact ((((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).var h.model).2.2.2.2.2 h.O).2 ⟨hd.1, hd.2.2⟩).1

variable {h}

theorem isLocalizationOf_component {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAW : spec A ⊆ h.Wa) (hAO : A ≤ h.O) :
    IsLocalizationOf A h.O :=
  ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p).spec_iff.1 ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p).chart_mem (isNormalVariety_modelSpace h) hAW (component_mem_modelSpace h) hAO)).2

theorem isFractionField_residueSubalgebra {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAW : spec A ⊆ h.Wa) (hAO : A ≤ h.O) :
    IsFractionField (residueSubalgebra h.O h.ρ A) :=
  isFractionField_map_comap h.res.1 (residueMap_eq_zero_iff h) (isLocalizationOf_component hA hAW hAO)

theorem isNormalAffineChart_normalization_residueSubalgebra {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAW : spec A ⊆ h.Wa) (hAO : A ≤ h.O) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra h.O h.ρ A)) ∧ ∃ T : Set h.KH, T.Finite ∧
      (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra h.O h.ρ A) : Set h.KH) = spanIn (residueSubalgebra h.O h.ρ A) T :=
  Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.normalizationIsFiniteChart p (fg_map_comap h.ρ hA.1 hAO) (isFractionField_residueSubalgebra hA hAW hAO)

theorem exists_mem_spec_of_mem_spec_residueSubalgebra {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hAO : A ≤ h.O) {S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH}
    (hS : S ∈ spec (residueSubalgebra h.O h.ρ A)) : ∃ R ∈ spec A, R ≤ h.O ∧ S = residueSubalgebra h.O h.ρ R := by
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p
  have hSl := hB.spec_iff.1 hS
  have hP : IsLocalSubalgebra (compositeSubalgebra h.O h.ρ S) := isLocalSubalgebra_compositeSubalgebra (residueMap_eq_zero_iff h) hSl.1
  have hAP : A ≤ compositeSubalgebra h.O h.ρ S := fun a ha =>
    mem_compositeSubalgebra.2 ⟨⟨a, hAO ha⟩, hSl.2.1 ⟨⟨a, hAO ha⟩, ha, rfl⟩, rfl⟩
  obtain ⟨R, ⟨hR, hdom⟩, -⟩ := hB.centre hP hAP
  have hRO : R ≤ h.O := hdom.1.trans (compositeSubalgebra_le _ _ _)
  have hAR : A ≤ R := ((hB.spec_iff.1 hR).2).1
  refine ⟨R, hR, hRO, le_antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hSl.2.2 z hz
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    have hbP : IsUnitIn (compositeSubalgebra h.O h.ρ S) (b' : K) := (isUnitIn_compositeSubalgebra_iff (residueMap_eq_zero_iff h) (hSl.2.1 ⟨b', hb', rfl⟩)).2 hbU
    have hbR : IsUnitIn R (b' : K) := by
      by_contra hn
      exact (hdom.2 ⟨hAR hb', hn⟩).2 hbP
    have hyR : (a' : K) * (b' : K)⁻¹ ∈ R := R.mul_mem (hAR ha') hbR.2.2
    refine ⟨⟨_, hRO hyR⟩, hyR, ?_⟩
    have hb0 : h.ρ b' ≠ 0 := hbU.2.1
    have e : h.ρ (⟨_, hRO hyR⟩ * b') = h.ρ a' := congrArg h.ρ (Subtype.ext (by
      show (a' : K) * (b' : K)⁻¹ * b' = a'
      field_simp [hbR.2.1]))
    rw [map_mul] at e
    exact eq_div_of_mul_eq hb0 e
  · rintro z ⟨y, hy, rfl⟩
    obtain ⟨y', hy'S, e⟩ := mem_compositeSubalgebra.1 (hdom.1 hy)
    rw [show y = y' from Subtype.ext e.symm]; exact hy'S

theorem eq_of_dominates_residueSubalgebra {R1 R0 : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (h1 : R1 ∈ h.Wa) (h0 : R0 ∈ h.Wa) (h1O : R1 ≤ h.O)
    (h0O : R0 ≤ h.O) {Q : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hQ : IsLocalSubalgebra Q) (d1 : Dominates Q (residueSubalgebra h.O h.ρ R1))
    (d0 : Dominates Q (residueSubalgebra h.O h.ρ R0)) : R1 = R0 :=
  (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p).dom_eq (isNormalVariety_modelSpace h) h1 h0 (isLocalSubalgebra_compositeSubalgebra (residueMap_eq_zero_iff h) hQ)
    (dominates_compositeSubalgebra (residueMap_eq_zero_iff h) h1O (isLocalSubalgebra_of_mem (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p) (isNormalVariety_modelSpace h) h1) d1.1 d1.2)
    (dominates_compositeSubalgebra (residueMap_eq_zero_iff h) h0O (isLocalSubalgebra_of_mem (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p) (isNormalVariety_modelSpace h) h0) d0.1 d0.2)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ConductorOfNormalization

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ConductorOfNormalization

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  {h : ComponentSetting p K} [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]


theorem pullback_conductor_eq_spanIn {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAW : spec A ⊆ h.Wa) (hAO : A ≤ h.O)
    {R' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hR' : R' ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra h.O h.ρ A))) :
    pullback h.closure conductor R' = spanIn R' (conductor (residueSubalgebra h.O h.ρ A)) := by
  obtain ⟨hNc, T, hTf, hT⟩ := isNormalAffineChart_normalization_residueSubalgebra hA hAW hAO
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p
  have hR'l : IsLocalSubalgebra R' := (hB.pt ⟨_, hNc, hR'⟩).1
  have hBR' : residueSubalgebra h.O h.ρ A ≤ R' := (le_normalization _).trans (hB.spec_iff.1 hR').2.1
  obtain ⟨T0, ⟨hT0, hd0⟩, -⟩ := hB.centre hR'l hBR'
  have hT0Ha : T0 ∈ h.closure := ⟨A, hA, hAW, hAO, hT0⟩
  obtain ⟨R0, hR0, hR0O, e0⟩ := exists_mem_spec_of_mem_spec_residueSubalgebra hAO hT0
  obtain ⟨q, hq, rfl⟩ := hT0
  apply Set.Subset.antisymm
  · unfold pullback spanIn
    apply Submodule.span_le.2
    rintro f ⟨T1, ⟨A1, hA1, hA1W, hA1O, hT1⟩, hdT, hf⟩
    obtain ⟨R1, hR1, hR1O, rfl⟩ := exists_mem_spec_of_mem_spec_residueSubalgebra hA1O hT1
    have e := eq_of_dominates_residueSubalgebra (hA1W hR1) (hAW hR0) hR1O hR0O hR'l hdT (e0 ▸ hd0)
    rw [e, ← e0] at hf
    obtain ⟨m, hm, hmf⟩ := exists_mul_mem_conductor_of_mem_conductor_localizationAt hT hTf hq hf
    have hinv : ((m : h.KH))⁻¹ ∈ R' := hd0.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra.isUnitIn_localizationAt hm).2.2
    have := Submodule.smul_mem (Submodule.span R' (conductor (residueSubalgebra h.O h.ρ A))) (⟨_, hinv⟩ : R')
      (Submodule.subset_span hmf)
    have e : f = (⟨_, hinv⟩ : R') • ((m : h.KH) * f) := by
      show f = ((m : h.KH))⁻¹ * ((m : h.KH) * f)
      rw [← mul_assoc, inv_mul_cancel₀ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra.coe_ne_zero_of_notMem hm), one_mul]
    rw [e]; exact this
  · unfold pullback spanIn
    apply Submodule.span_le.2
    intro x hx
    exact Submodule.subset_span ⟨_, hT0Ha, hd0, mem_conductor_localizationAt hq hx⟩

theorem exists_chart_of_mem_componentFrame_space {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hR : R ∈ h.FH.X) :
    ∃ A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ spec A ⊆ h.Wa ∧ A ≤ h.O ∧
      R ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra h.O h.ρ A)) := by
  rw [h.hfr.1] at hR; exact hR

variable (h) in
theorem isCoherentIdeal_pullback_conductor : IsCoherentIdeal h.FH.X (pullback h.closure conductor) := by
  apply (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.idealSheafAxioms p).loc
  intro R hR
  obtain ⟨A, hA, hAW, hAO, hRs⟩ := exists_chart_of_mem_componentFrame_space hR
  obtain ⟨hNc, T, hTf, hT⟩ := isNormalAffineChart_normalization_residueSubalgebra hA hAW hAO
  obtain ⟨z, hz, hz0⟩ := exists_ne_zero_mem_conductor hT hTf (isFractionField_residueSubalgebra hA hAW hAO)
  exact ⟨_, conductor (residueSubalgebra h.O h.ρ A), hNc, hRs, ⟨fun x hx => le_normalization _ hx.1,
    fun R' hR' => pullback_conductor_eq_spanIn hA hAW hAO hR'⟩, z, hz, hz0⟩

variable (h) in
theorem isHomogeneousIdeal_pullback_conductor : h.FH.G.IsHomogeneousIdeal h.FH.X (pullback h.closure conductor) := by
  apply (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.idealSheafAxioms p).inv_loc
  intro R hR
  obtain ⟨A, hA, hAW, hAO, hRs⟩ := exists_chart_of_mem_componentFrame_space hR
  obtain ⟨hNc, -⟩ := isNormalAffineChart_normalization_residueSubalgebra hA hAW hAO
  refine ⟨_, conductor (residueSubalgebra h.O h.ρ A), hNc, ?_, hRs, ⟨fun x hx => le_normalization _ hx.1,
    fun R' hR' => pullback_conductor_eq_spanIn hA hAW hAO hR'⟩, fun f _ => ⟨0, mem_piece_zero _ f⟩⟩
  intro x hx
  exact Submodule.mem_iSup_of_mem 0 ⟨mem_piece_zero _ x, hx⟩

variable (h) in
theorem one_mem_pullback_conductor_of_dominates_regular : ∀ S ∈ h.FH.X, (∃ T ∈ h.closure, Dominates S T ∧ IsRegularLocalRing T) →
    (1 : h.KH) ∈ pullback h.closure conductor S := by
  rintro S - ⟨T, hT, hd, hreg⟩
  obtain ⟨A, hA, hAW, hAO, hTs⟩ := id hT
  have hF := isFractionField_residueSubalgebra hA hAW hAO
  have hloc := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p).spec_iff.1 hTs).2
  have hFT : ∀ x : h.KH, ∃ a ∈ T, ∃ b ∈ T, b ≠ 0 ∧ x = a / b := fun x => by
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hF x
    exact ⟨a, hloc.1 ha, b, hloc.1 hb, hb0, e⟩
  exact Submodule.subset_span ⟨T, hT, hd, one_mem_conductor_of_isRegularLocalRing T hFT⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ConductorOfNormalization
