import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BlowupCenterIdealGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open scoped Pointwise

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ComponentPreimageGenerators

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
variable (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]

def residueKernel (A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) : Set K := {a | a ∈ A ∧ ∃ ha : a ∈ h.O, h.ρ ⟨a, ha⟩ = 0}

variable {h}

theorem mem_spanIn_of_residueMap_eq_zero {A R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hRA : R ∈ spec A) (hRO : R ≤ h.O) {Gm : Set K}
    (hGm : spanIn A Gm = spanIn A (residueKernel h A)) {x : K} (hxR : x ∈ R) (hxO : x ∈ h.O)
    (hx0 : h.ρ ⟨x, hxO⟩ = 0) : x ∈ spanIn R Gm := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms.{u} p
  obtain ⟨a, ha, b, hbA, hbu, rfl⟩ := (hb.spec_iff.1 hRA).2.2 x hxR
  have hbO : b ∈ h.O := hRO hbu.1
  have hb0 : b ≠ 0 := hbu.2.1
  have hae : a = a / b * b := by field_simp
  have haO : a ∈ h.O := hae ▸ h.O.mul_mem hxO hbO
  have e : (⟨a, haO⟩ : h.O) = ⟨a / b, hxO⟩ * ⟨b, hbO⟩ := Subtype.ext hae
  have ha0 : h.ρ ⟨a, haO⟩ = 0 := by rw [e, map_mul, hx0, zero_mul]
  have haK : a ∈ spanIn A Gm := by
    rw [hGm]
    exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ ⟨ha, haO, ha0⟩
  have haR : a ∈ spanIn R Gm := NormalizedBlowupHypotheses.NormalizedBlowupProperties.spanIn_mono (NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hRA) haK
  apply mem_spanIn_of_isUnitIn_mul hbu
  have e2 : b * (a / b) = a := by field_simp
  rw [e2]
  exact haR

theorem exists_finite_lift_residueImageSet {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {Tf : Set h.KH} (hTf : Tf.Finite)
    (hSubsetResidueSubalgebra : Tf ⊆ residueSubalgebra h.O h.ρ A) : ∃ L : Set K, L.Finite ∧ L ⊆ A ∧ residueImageSet h.ρ L = Tf := by
  have hch : ∀ t : Tf, ∃ y : h.O, (y : K) ∈ A ∧ h.ρ y = t := fun t => by
    obtain ⟨y, hy, e⟩ := Subalgebra.mem_map.1 (hSubsetResidueSubalgebra t.2)
    exact ⟨y, hy, e⟩
  choose f hfA hf using hch
  have : Finite Tf := hTf.to_subtype
  refine ⟨Set.range (fun t => (f t : K)), Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact hfA t
  · ext z
    constructor
    · rintro ⟨y, ⟨t, ht⟩, rfl⟩
      have hy : y = f t := Subtype.ext ht.symm
      rw [hy, hf]
      exact t.2
    · intro hz
      exact ⟨f ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩, (hf ⟨z, hz⟩).symm⟩

theorem exists_ne_zero_mem_residueKernel {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAO : A ≤ h.O) :
    ∃ a ∈ residueKernel h A, a ≠ 0 := by
  obtain ⟨z, hz⟩ := ((h.dd.1 0).2 h.O h.hO).2.1.2.2
  have hz0 : z ≠ 0 := fun e => hz (e ▸ h.O.zero_mem)
  have hzi : z⁻¹ ∈ h.O := (CompositeValuationRing.mem_component_or_inv_mem h z).resolve_left hz
  obtain ⟨a, ha, b, hbA, hb0, e⟩ := hA.2.1 z⁻¹
  have hae : a = z⁻¹ * b := by
    rw [e]
    field_simp
  have haO : a ∈ h.O := hae ▸ h.O.mul_mem hzi (hAO hbA)
  refine ⟨a, ⟨ha, haO, ?_⟩, ?_⟩
  · have e2 : (⟨a, haO⟩ : h.O) = ⟨z⁻¹, hzi⟩ * ⟨b, hAO hbA⟩ := Subtype.ext hae
    have hz0' : h.ρ ⟨z⁻¹, hzi⟩ = 0 := (h.res.2 _).2 (fun hU => hz (by simpa using hU.2.2))
    rw [e2, map_mul, hz0', zero_mul]
  · rw [hae]
    exact mul_ne_zero (inv_ne_zero hz0) hb0

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ComponentPreimageGenerators
