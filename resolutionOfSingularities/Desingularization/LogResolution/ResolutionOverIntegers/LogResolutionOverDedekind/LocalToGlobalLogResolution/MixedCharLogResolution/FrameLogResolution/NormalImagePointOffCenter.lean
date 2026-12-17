import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CompositeSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentResidueChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DivisorData
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CompositeSubalgebra

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ConductorOfNormalization

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem not_isUnitIn_localizationAt_of_mem {R : Subalgebra k K} {P : Ideal R} (hP : P.IsPrime) {b : R} (hb : b ∈ P)
    (hU : IsUnitIn (localizationAt R P) (b : K)) : False := by
  obtain ⟨a, s, hs, e⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.mem_localizationAt hP).1 hU.2.2
  have hs0 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.coe_ne_zero_of_not_mem hs
  have hsab : s = a * b := Subtype.ext (by
    rw [Subalgebra.coe_mul]
    have := hU.2.1
    field_simp at e
    rw [e]; ring)
  exact hs (hsab ▸ P.mul_mem_left a hb)

theorem isCosupportedIn_of_one_mem (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) (hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms k) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.IdealSheafAxioms k) {W : PointSpace k K} (hW : IsNormalVariety W) {J π : IdealSheaf k K}
    (hJ : IsCoherentIdeal W J) (hπ : IsCoherentIdeal W π) (h1 : ∀ R ∈ W, (1 : K) ∈ π R → (1 : K) ∈ J R) : IsCosupportedIn W J π := by
  intro R hR f hf
  have hWo : IsOpenSubspace W W := ⟨subset_rfl, fun R hR => hV.pt hW hR⟩
  obtain ⟨hπR, -, -⟩ := hI.at_pt hWo hπ hR
  have hfR : f ∈ R := hπR hf
  refine ⟨hfR, ?_⟩
  let I : Ideal R := (Submodule.span R (J R)).comap (Algebra.linearMap R K)
  have key : (⟨f, hfR⟩ : R) ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hIP, hP⟩
    by_contra hfP
    have hR''s : localizationAt R P ∈ spec R := ⟨P, hP, rfl⟩
    have hg := (hV.gen hW hR).1 hR''s
    have hfu : IsUnitIn (localizationAt R P) f := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.isUnitIn_localizationAt (b := ⟨f, hfR⟩) hfP
    have h1π : (1 : K) ∈ π (localizationAt R P) := by
      rw [hI.gen hW hπ hR hg.1 hg.2]
      have := Submodule.smul_mem (Submodule.span (localizationAt R P) (π R)) (⟨f⁻¹, hfu.2.2⟩ : localizationAt R P)
        (Submodule.subset_span hf)
      have e : (1 : K) = (⟨f⁻¹, hfu.2.2⟩ : localizationAt R P) • f := by
        show (1 : K) = f⁻¹ * f
        rw [inv_mul_cancel₀ hfu.2.1]
      rw [e]; exact this
    have h1J := h1 _ hg.1 h1π
    rw [hI.gen hW hJ hR hg.1 hg.2] at h1J
    obtain ⟨b, hb, hbU, hbJ⟩ := (hB.span_loc (hB.spec_iff.1 hR''s).2).1 h1J
    have hbI : (⟨b, hb⟩ : R) ∈ I := by
      show (b : K) ∈ Submodule.span R (J R)
      rw [mul_one] at hbJ; exact hbJ
    exact not_isUnitIn_localizationAt_of_mem hP (hIP hbI) hbU
  obtain ⟨n, hn⟩ := key
  have : ((⟨f, hfR⟩ : R) ^ n : R) = (f ^ n : K) := by rw [SubmonoidClass.coe_pow]
  refine ⟨n, ?_⟩
  show f ^ n ∈ Submodule.span R (J R)
  rw [← this]; exact hn

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ConductorOfNormalization

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ConductorOfNormalization

def NormalImagePointOffCenter (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0),
  IsAdmissibleFrame p true F →
  ∀ {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)), Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D → ∀ O ∈ D 0,
  ∀ (KH : Type u) [Field KH] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] (ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH), IsResidueMap O ρ →
  ∀ R ∈ F.X, (1 : K) ∈ F.π R → R ≤ O → IsNormal (imagePoint O ρ R)

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  {h : ComponentSetting p K} [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]

theorem one_mem_pullback_conductor_of_one_mem_boundaryIdeal (hN : NormalImagePointOffCenter.{u} p) : ∀ R ∈ h.FH.X, (1 : h.KH) ∈ h.FH.π R → (1 : h.KH) ∈ pullback h.closure conductor R := by
  intro R hR h1
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p
  have hV := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.idealSheafAxioms p
  have hwa := isNormalVariety_modelSpace h
  have hmv := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).var h.model
  have hIY : IsCoherentIdeal h.Wa (pullback h.F.X h.F.π) := hmv.2.2.2.1.1
  have hWo : IsOpenSubspace h.Wa h.Wa := ⟨subset_rfl, fun R hR => hV.pt hwa hR⟩
  obtain ⟨A, hA, hAW, hAO, hRs⟩ := exists_chart_of_mem_componentFrame_space hR
  obtain ⟨hNc, -⟩ := isNormalAffineChart_normalization_residueSubalgebra hA hAW hAO
  have hRl : IsLocalSubalgebra R := (hB.pt ⟨_, hNc, hRs⟩).1
  have hBR : residueSubalgebra h.O h.ρ A ≤ R := (le_normalization _).trans (hB.spec_iff.1 hRs).2.1
  obtain ⟨T0, ⟨hT0, hd0⟩, -⟩ := hB.centre hRl hBR
  have hT0Ha : T0 ∈ h.closure := ⟨A, hA, hAW, hAO, hT0⟩
  obtain ⟨R0, hR0, hR0O, rfl⟩ := exists_mem_spec_of_mem_spec_residueSubalgebra hAO hT0
  have hR0W : R0 ∈ h.Wa := hAW hR0
  have hR0l : IsLocalSubalgebra R0 := isLocalSubalgebra_of_mem hB hV hwa hR0W
  rw [h.hfr.2.1 R hR] at h1
  obtain ⟨z, hzG, hzU⟩ : ∃ z ∈ {z | ∃ x : h.O, ∃ RY ∈ h.Wa, RY ≤ h.O ∧ (x : K) ∈ pullback h.F.X h.F.π RY ∧
      (∀ y : h.O, (y : K) ∈ RY → h.ρ y ∈ R) ∧ z = h.ρ x}, IsUnitIn R z := by
    by_contra hno
    push Not at hno
    have hsub : {z | ∃ x : h.O, ∃ RY ∈ h.Wa, RY ≤ h.O ∧ (x : K) ∈ pullback h.F.X h.F.π RY ∧
        (∀ y : h.O, (y : K) ∈ RY → h.ρ y ∈ R) ∧ z = h.ρ x} ⊆ nonUnitsIn R := by
      rintro _ ⟨x, RY, hRY, hRYO, hx, hρ, rfl⟩
      exact ⟨hρ x ((hI.at_pt hWo hIY hRY).1 hx), hno _ ⟨x, RY, hRY, hRYO, hx, hρ, rfl⟩⟩
    have h3 : (1 : h.KH) ∈ spanIn R (nonUnitsIn R) := Submodule.span_mono hsub h1
    rw [hB.nonU_add hRl] at h3
    exact h3.2 ⟨R.one_mem, one_ne_zero, by simp⟩
  obtain ⟨x, RY, hRY, hRYO, hx, hρ, rfl⟩ := hzG
  have hPl : IsLocalSubalgebra (compositeSubalgebra h.O h.ρ R) := isLocalSubalgebra_compositeSubalgebra (residueMap_eq_zero_iff h) hRl
  have hRYP : RY ≤ compositeSubalgebra h.O h.ρ R := fun y hy => mem_compositeSubalgebra.2 ⟨⟨y, hRYO hy⟩, hρ _ hy, rfl⟩
  obtain ⟨AY, hAY, hRYs, hAYW⟩ := hV.pt hwa hRY
  have hlY := (hB.spec_iff.1 hRYs).2
  obtain ⟨R1, ⟨hR1, hd1⟩, -⟩ := hB.centre hPl (hlY.1.trans hRYP)
  have hdP0 : Dominates (compositeSubalgebra h.O h.ρ R) R0 := dominates_compositeSubalgebra (residueMap_eq_zero_iff h) hR0O hR0l hd0.1 hd0.2
  have e1 : R1 = R0 := hV.dom_eq hwa (hAYW hR1) hR0W hPl hd1 hdP0
  subst e1
  have hAYR1 : AY ≤ R1 := (hB.spec_iff.1 hR1).2.1
  have hRYR1 : RY ≤ R1 := by
    intro y hy
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hlY.2 y hy
    have hbR1 : IsUnitIn R1 b := by
      by_contra hn
      have h2 : b ∈ nonUnitsIn (compositeSubalgebra h.O h.ρ R) := hd1.2 ⟨hAYR1 hb, hn⟩
      exact h2.2 (⟨hRYP (hlY.1 hb), hbU.2.1, hRYP hbU.2.2⟩)
    rw [div_eq_mul_inv]; exact R1.mul_mem (hAYR1 ha) hbR1.2.2
  have hxR1 : (x : K) ∈ pullback h.F.X h.F.π R1 := by
    rw [hI.gen hwa hIY hRY hR0W hRYR1]; exact Submodule.subset_span hx
  have hxR1' : (x : K) ∈ R1 := (hI.at_pt hWo hIY hR0W).1 hxR1
  have hxU : IsUnitIn R1 (x : K) := by
    by_contra hn
    have h2 := not_isUnitIn_imagePoint (residueMap_eq_zero_iff h) hR0O hR0l hxR1' hn
    have h3 : h.ρ x ∈ nonUnitsIn R := hd0.2 ⟨⟨x, hxR1', rfl⟩, h2⟩
    exact h3.2 hzU
  have h1R1 : (1 : K) ∈ pullback h.F.X h.F.π R1 := by
    unfold pullback spanIn at hxR1 ⊢
    have := Submodule.smul_mem _ (⟨(x : K)⁻¹, hxU.2.2⟩ : R1) hxR1
    have e : (1 : K) = (⟨(x : K)⁻¹, hxU.2.2⟩ : R1) • (x : K) := by
      show (1 : K) = (x : K)⁻¹ * x
      rw [inv_mul_cancel₀ hxU.2.1]
    rw [e]; exact this
  obtain ⟨hX, h1X⟩ := (hmv.2.2.2.2.2 R1).1 ⟨hR0W, h1R1⟩
  have hNorm := hN K h.F h.okF h.D h.dd h.O h.hO h.KH h.ρ h.res R1 hX h1X hR0O
  have hc : (1 : h.KH) ∈ conductor (residueSubalgebra h.O h.ρ R1) :=
    ⟨(residueSubalgebra h.O h.ρ R1).one_mem, fun y hy => by rw [one_mul]; exact hNorm y (isIntegral_of_mem_normalization hy)⟩
  exact Submodule.subset_span ⟨_, hT0Ha, hd0, hc⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ConductorOfNormalization
