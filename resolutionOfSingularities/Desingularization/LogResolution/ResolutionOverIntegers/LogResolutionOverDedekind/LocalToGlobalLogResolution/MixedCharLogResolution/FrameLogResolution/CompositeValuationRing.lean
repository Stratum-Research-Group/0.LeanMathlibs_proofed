import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentConductor
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [Field KH] [Algebra k KH]
variable {O : Subalgebra k K} {ρ : O →ₐ[k] KH}

theorem mem_residueSubalgebra_iff {R : Subalgebra k K} {x : KH} : x ∈ residueSubalgebra O ρ R ↔ ∃ y : O, (y : K) ∈ R ∧ ρ y = x := by
  simp only [residueSubalgebra, Subalgebra.mem_map, Subalgebra.mem_comap, Subalgebra.coe_val]

theorem residueMap_mem_residueSubalgebra {R : Subalgebra k K} (y : O) (hy : (y : K) ∈ R) : ρ y ∈ residueSubalgebra O ρ R :=
  mem_residueSubalgebra_iff.2 ⟨y, hy, rfl⟩

theorem residueSubalgebra_mono {R R' : Subalgebra k K} (h : R ≤ R') : residueSubalgebra O ρ R ≤ residueSubalgebra O ρ R' := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_residueSubalgebra_iff.1 hx
  exact residueMap_mem_residueSubalgebra y (h hy)

theorem residueMap_ne_zero_of_isUnitIn (hres : IsResidueMap O ρ) {y : O} (hy : IsUnitIn O (y : K)) : ρ y ≠ 0 := fun h0 =>
  ((hres.2 y).1 h0) hy

theorem isUnitIn_of_residueMap_ne_zero (hres : IsResidueMap O ρ) {y : O} (hy : ρ y ≠ 0) : IsUnitIn O (y : K) := by
  by_contra h
  exact hy ((hres.2 y).2 h)

theorem residueMap_inv {y : O} (hy : IsUnitIn O (y : K)) : ρ ⟨(y : K)⁻¹, hy.2.2⟩ = (ρ y)⁻¹ := by
  have h1 : (y * ⟨(y : K)⁻¹, hy.2.2⟩ : O) = 1 := Subtype.ext (by simp [hy.2.1])
  have h2 : ρ y * ρ ⟨(y : K)⁻¹, hy.2.2⟩ = 1 := by rw [← map_mul, h1, map_one]
  exact eq_inv_of_mul_eq_one_right h2

theorem isUnitIn_residueSubalgebra (hres : IsResidueMap O ρ) {R : Subalgebra k K} (hRO : R ≤ O) {y : O} (hy : IsUnitIn R (y : K)) :
    IsUnitIn (residueSubalgebra O ρ R) (ρ y) := by
  have hyO : IsUnitIn O (y : K) := ⟨hRO hy.1, hy.2.1, hRO hy.2.2⟩
  refine ⟨residueMap_mem_residueSubalgebra y hy.1, residueMap_ne_zero_of_isUnitIn hres hyO, ?_⟩
  rw [← residueMap_inv hyO]
  exact residueMap_mem_residueSubalgebra _ hy.2.2

theorem isLocalSubalgebra_residueSubalgebra (hres : IsResidueMap O ρ) {R : Subalgebra k K} (hRO : R ≤ O) (hR : IsLocalSubalgebra R) :
    IsLocalSubalgebra (residueSubalgebra O ρ R) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_residueSubalgebra_iff.1 hx
  rcases hR _ hy with h | h
  · exact Or.inl (isUnitIn_residueSubalgebra hres hRO h)
  · right
    have h1 : ((1 - y : O) : K) = 1 - (y : K) := by simp
    have := isUnitIn_residueSubalgebra hres hRO (y := 1 - y) (by rw [h1]; exact h)
    rwa [map_sub, map_one] at this

theorem isLocalizationOf_residueSubalgebra (hres : IsResidueMap O ρ) {A R : Subalgebra k K} (hRO : R ≤ O) (hl : IsLocalizationOf A R) :
    IsLocalizationOf (residueSubalgebra O ρ A) (residueSubalgebra O ρ R) := by
  refine ⟨residueSubalgebra_mono hl.1, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_residueSubalgebra_iff.1 hx
  obtain ⟨a, ha, b, hb, hu, hab⟩ := hl.2 _ hy
  have haO : a ∈ O := hRO (hl.1 ha)
  have hbO : b ∈ O := hRO (hl.1 hb)
  refine ⟨ρ ⟨a, haO⟩, residueMap_mem_residueSubalgebra _ ha, ρ ⟨b, hbO⟩, residueMap_mem_residueSubalgebra _ hb,
    isUnitIn_residueSubalgebra hres hRO (y := ⟨b, hbO⟩) hu, ?_⟩
  have hb0 : ρ ⟨b, hbO⟩ ≠ 0 := residueMap_ne_zero_of_isUnitIn hres ⟨hbO, hu.2.1, hRO hu.2.2⟩
  have hmul : (y * ⟨b, hbO⟩ : O) = ⟨a, haO⟩ := Subtype.ext (by simp [hab, hu.2.1])
  rw [eq_div_iff hb0, ← map_mul, hmul]

end

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [Field KH] [Algebra k KH]
variable {O : Subalgebra k K} {ρ : O →ₐ[k] KH}

def compositeValuationRing (O : Subalgebra k K) (ρ : O →ₐ[k] KH) (V : Subalgebra k KH) : Subalgebra k K where
  carrier := {x | ∃ hx : x ∈ O, ρ ⟨x, hx⟩ ∈ V}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨O.mul_mem ha hb, ?_⟩
    have : (⟨a * b, O.mul_mem ha hb⟩ : O) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [this, map_mul]; exact V.mul_mem ha' hb'
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨O.add_mem ha hb, ?_⟩
    have : (⟨a + b, O.add_mem ha hb⟩ : O) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [this, map_add]; exact V.add_mem ha' hb'
  algebraMap_mem' := fun r => by
    refine ⟨O.algebraMap_mem r, ?_⟩
    have : (⟨algebraMap k K r, O.algebraMap_mem r⟩ : O) = algebraMap k O r := rfl
    rw [this, AlgHom.commutes]; exact V.algebraMap_mem r

theorem compositeValuationRing_le (V : Subalgebra k KH) : compositeValuationRing O ρ V ≤ O := fun _ hx => hx.1

theorem le_compositeValuationRing {V : Subalgebra k KH} {R : Subalgebra k K} (hRO : R ≤ O) (h : residueSubalgebra O ρ R ≤ V) :
    R ≤ compositeValuationRing O ρ V := fun x hx => ⟨hRO hx, h (residueMap_mem_residueSubalgebra ⟨x, hRO hx⟩ hx)⟩

theorem isValuationSubalgebra_compositeValuationRing (hv : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) (hres : IsResidueMap O ρ) {V : Subalgebra k KH} (hV : IsValuationSubalgebra V) :
    IsValuationSubalgebra (compositeValuationRing O ρ V) := by
  intro x
  by_cases hxO : x ∈ O
  · rcases hV (ρ ⟨x, hxO⟩) with h | h
    · exact Or.inl ⟨hxO, h⟩
    · by_cases h0 : ρ ⟨x, hxO⟩ = 0
      · exact Or.inl ⟨hxO, by rw [h0]; exact V.zero_mem⟩
      · have hu : IsUnitIn O x := isUnitIn_of_residueMap_ne_zero hres (y := ⟨x, hxO⟩) h0
        refine Or.inr ⟨hu.2.2, ?_⟩
        have := residueMap_inv (ρ := ρ) (y := ⟨x, hxO⟩) hu
        rw [this]; exact h
  · have hxi : x⁻¹ ∈ O := (hv x).resolve_left hxO
    have hnu : ¬ IsUnitIn O x⁻¹ := fun hu => hxO (by simpa using hu.2.2)
    have h0 : ρ ⟨x⁻¹, hxi⟩ = 0 := (hres.2 ⟨x⁻¹, hxi⟩).2 hnu
    exact Or.inr ⟨hxi, by rw [h0]; exact V.zero_mem⟩

theorem exists_residueMap_mem_nonUnitsIn (hres : IsResidueMap O ρ) {V : Subalgebra k KH} {x : K} (hx : x ∈ nonUnitsIn (compositeValuationRing O ρ V)) :
    ∃ hxO : x ∈ O, ρ ⟨x, hxO⟩ ∈ nonUnitsIn V := by
  obtain ⟨⟨hxO, hxV⟩, hnu⟩ := hx
  refine ⟨hxO, hxV, fun hu => hnu ?_⟩
  have hxu : IsUnitIn O x := isUnitIn_of_residueMap_ne_zero hres (y := ⟨x, hxO⟩) hu.2.1
  refine ⟨⟨hxO, hxV⟩, hxu.2.1, hxu.2.2, ?_⟩
  have := residueMap_inv (ρ := ρ) (y := ⟨x, hxO⟩) hxu
  rw [this]; exact hu.2.2

theorem dominates_residueSubalgebra_of_dominates (hres : IsResidueMap O ρ) {V : Subalgebra k KH} {R : Subalgebra k K}
    (hd : Dominates (compositeValuationRing O ρ V) R) : Dominates V (residueSubalgebra O ρ R) := by
  have hRO : R ≤ O := le_trans hd.1 (compositeValuationRing_le V)
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_residueSubalgebra_iff.1 hz
    obtain ⟨_, h⟩ := hd.1 hy
    exact h
  · obtain ⟨hz, hnu⟩ := hz
    obtain ⟨y, hy, rfl⟩ := mem_residueSubalgebra_iff.1 hz
    have hyn : (y : K) ∈ nonUnitsIn R := ⟨hy, fun hu => hnu (isUnitIn_residueSubalgebra hres hRO hu)⟩
    obtain ⟨hyO, h⟩ := exists_residueMap_mem_nonUnitsIn hres (hd.2 hyn)
    exact h

end

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [Field KH] [Algebra k KH]
variable {O : Subalgebra k K} {ρ : O →ₐ[k] KH}

theorem exists_center_compositeValuationRing (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) (hv : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) (hres : IsResidueMap O ρ) {V : Subalgebra k KH}
    (hV : IsValuationSubalgebra V) {A : Subalgebra k K} (hAO : A ≤ O) (hAV : residueSubalgebra O ρ A ≤ V) :
    ∃ c ∈ spec A, Dominates (compositeValuationRing O ρ V) c ∧ c ≤ O ∧ residueSubalgebra O ρ c ∈ spec (residueSubalgebra O ρ A) ∧
      Dominates V (residueSubalgebra O ρ c) := by
  have hVc := isValuationSubalgebra_compositeValuationRing hv hres hV
  obtain ⟨c, ⟨hc, hd⟩, -⟩ := hb.centre (hb.val hVc).1 (le_compositeValuationRing hAO hAV)
  have hcO : c ≤ O := le_trans hd.1 (compositeValuationRing_le V)
  exact ⟨c, hc, hd, hcO, hb.spec_iff.2 ⟨isLocalSubalgebra_residueSubalgebra hres hcO (hb.spec_iff.1 hc).1,
    isLocalizationOf_residueSubalgebra hres hcO (hb.spec_iff.1 hc).2⟩, dominates_residueSubalgebra_of_dominates hres hd⟩

theorem eq_of_dominates_of_mem_spec (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) {V : Subalgebra k KH} (hV : IsValuationSubalgebra V) {B S S' : Subalgebra k KH}
    (hS : S ∈ spec B) (hS' : S' ∈ spec B) (hBV : B ≤ V) (hd : Dominates V S) (hd' : Dominates V S') : S = S' := by
  obtain ⟨c, -, hu⟩ := hb.centre (hb.val hV).1 hBV
  exact (hu S ⟨hS, hd⟩).trans (hu S' ⟨hS', hd'⟩).symm

end

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
variable (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]

theorem mem_component_or_inv_mem : ∀ x : K, x ∈ h.O ∨ x⁻¹ ∈ h.O := ((h.dd.1 0).2 h.O h.hO).2.1.1

theorem isNormalVariety_modelSpace : IsNormalVariety h.Wa := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).var h.model).1

theorem isCoherentIdeal_pullback_modelSpace : IsCoherentIdeal h.Wa (pullback h.F.X h.F.π) := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).var h.model).2.2.2.1.1

theorem mem_closure_iff {S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} : S ∈ h.closure ↔ ∃ A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧
    spec A ⊆ h.Wa ∧ A ≤ h.O ∧ S ∈ spec (residueSubalgebra h.O h.ρ A) := Iff.rfl

theorem exists_mem_modelSpace_center_of_mem_closure {S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hS : S ∈ h.closure) {V : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hV : IsValuationSubalgebra V)
    (hd : Dominates V S) : ∃ c ∈ h.Wa, Dominates (compositeValuationRing h.O h.ρ V) c ∧ c ≤ h.O ∧ S = residueSubalgebra h.O h.ρ c := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms.{u} p
  obtain ⟨A, hA, hAW, hAO, hSA⟩ := (mem_closure_iff h).1 hS
  have hAV : residueSubalgebra h.O h.ρ A ≤ V := le_trans (NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hSA) hd.1
  obtain ⟨c, hc, hdc, hcO, hcs, hcd⟩ := exists_center_compositeValuationRing hb (mem_component_or_inv_mem h) h.res hV hAO hAV
  exact ⟨c, hAW hc, hdc, hcO, eq_of_dominates_of_mem_spec hb hV hSA hcs hAV hd hcd⟩

theorem eq_of_mem_closure_of_dominates {S1 S2 R' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (h1 : S1 ∈ h.closure) (h2 : S2 ∈ h.closure) (hR' : IsLocalSubalgebra R')
    (d1 : Dominates R' S1) (d2 : Dominates R' S2) : S1 = S2 := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms.{u} p
  obtain ⟨V, hV, hVR⟩ := hb.val_ex hR'
  obtain ⟨c1, hc1, hd1, -, rfl⟩ := exists_mem_modelSpace_center_of_mem_closure h h1 hV (NormalizedBlowupHypotheses.NormalizedBlowupProperties.dominates_trans d1 hVR)
  obtain ⟨c2, hc2, hd2, -, rfl⟩ := exists_mem_modelSpace_center_of_mem_closure h h2 hV (NormalizedBlowupHypotheses.NormalizedBlowupProperties.dominates_trans d2 hVR)
  have hVc := isValuationSubalgebra_compositeValuationRing (mem_component_or_inv_mem h) h.res hV
  rw [(Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties.{u} p).dom_eq (isNormalVariety_modelSpace h) hc1 hc2 (hb.val hVc).1 hd1 hd2]

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing
