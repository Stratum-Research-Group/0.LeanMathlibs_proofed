import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.TraceDivisors
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing IsLocalRing

universe u v

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap

theorem isRegularLocalRing_of_ker_eq_span {B S : Type v} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [CommRing S] {r c : ℕ}
    (f : Fin r ⊕ Fin c → B) (hf : ∀ j, f j ∈ maximalIdeal B)
    (hspan : Ideal.span (Set.range f) = maximalIdeal B) (hdim : ringKrullDim B = ((r + c : ℕ) : WithBot ℕ∞))
    (φ : B →+* S) (hφ : Function.Surjective φ) (i : Fin r) (hker : RingHom.ker φ = Ideal.span {f (Sum.inl i)}) :
    IsRegularLocalRing S := by
  have hB : IsRegularLocalRing B := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.isRegularLocalRing f hf hspan hdim
  have hx2 := IsRegularLocalRing.notMem_maximalIdeal_sq f hf
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.linearIndependent_toCotangent f hf hspan hdim) (Sum.inl i)
  have hA : IsRegularLocalRing (B ⧸ Ideal.span {f (Sum.inl i)}) :=
    IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton (hf _) hx2
  exact IsRegularLocalRing.of_ringEquiv ((Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective hφ))

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [Field KH] [Algebra k KH]
variable {O : Subalgebra k K} (ρ : O →ₐ[k] KH)

def restrictResidueMap {R : Subalgebra k K} (hRO : R ≤ O) : R →+* residueSubalgebra O ρ R :=
  ((ρ.comp (Subalgebra.inclusion hRO)).codRestrict (residueSubalgebra O ρ R)
    (fun b => residueMap_mem_residueSubalgebra (ρ := ρ) (Subalgebra.inclusion hRO b) b.2)).toRingHom

theorem coe_restrictResidueMap {R : Subalgebra k K} (hRO : R ≤ O) (b : R) :
    ((restrictResidueMap ρ hRO b : residueSubalgebra O ρ R) : KH) = ρ ⟨b, hRO b.2⟩ := rfl

theorem restrictResidueMap_surjective {R : Subalgebra k K} (hRO : R ≤ O) : Function.Surjective (restrictResidueMap ρ hRO) := by
  rintro ⟨z, hz⟩
  obtain ⟨y, hy, rfl⟩ := mem_residueSubalgebra_iff.1 hz
  exact ⟨⟨y, hy⟩, Subtype.ext rfl⟩

theorem isIntegral_of_le {S T : Subalgebra k KH} (h : S ≤ T) {x : KH} (hx : IsIntegral S x) :
    IsIntegral T x := by
  obtain ⟨q, hm, hq⟩ := hx
  refine ⟨q.map (Subalgebra.inclusion h).toRingHom, hm.map _, ?_⟩
  have e : (algebraMap T KH).comp (Subalgebra.inclusion h).toRingHom = algebraMap S KH :=
    RingHom.ext fun _ => rfl
  rw [Polynomial.eval₂_map]
  erw [e]
  exact hq

end

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K]
  [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
variable (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]

theorem ker_restrictResidueMap_eq_span {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hRO : R ≤ h.O) {πR : Set K} (C : LogCoordinates R πR)
    (hS : IsPositiveOrthant C)
    (i : Fin C.r) (hiff : ∀ z ∈ R, z ∈ nonUnitsIn h.O ↔ z ∈ spanIn R {C.boundaryEquation i}) :
    RingHom.ker (restrictResidueMap h.ρ hRO) =
      Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.maximalIdealGenerators C (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.boundaryEquation_mem C hS) (Sum.inl i)} := by
  ext b
  rw [RingHom.mem_ker, ← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.coe_mem_spanIn_iff, Set.image_singleton]
  change _ ↔ (b : K) ∈ spanIn R {C.boundaryEquation i}
  rw [← hiff b b.2]
  constructor
  · intro hb
    have h0 : h.ρ ⟨b, hRO b.2⟩ = 0 := congrArg Subtype.val hb
    exact ⟨hRO b.2, (h.res.2 _).1 h0⟩
  · intro hb
    apply Subtype.ext
    exact (h.res.2 ⟨b, hRO b.2⟩).2 hb.2

theorem residueSubalgebra_mem_componentFrame_space {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hRW : R ∈ h.Wa) (hRO : R ≤ h.O)
    (hcen : ∀ t ∈ h.O, ∃ s ∈ R, IsUnitIn h.O s ∧ s * t ∈ R) (hreg : IsRegularLocalRing (residueSubalgebra h.O h.ρ R)) :
    residueSubalgebra h.O h.ρ R ∈ h.FH.X := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.specAxioms_of_isNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)
  have hfrac : IsFractionField (residueSubalgebra h.O h.ρ R) := by
    intro x
    obtain ⟨y, rfl⟩ := h.res.1 x
    obtain ⟨s, hs, hsU, hsy⟩ := hcen y y.2
    refine ⟨h.ρ ⟨s * y, hRO hsy⟩, residueMap_mem_residueSubalgebra _ hsy, h.ρ ⟨s, hRO hs⟩, residueMap_mem_residueSubalgebra _ hs,
      residueMap_ne_zero_of_isUnitIn h.res hsU, ?_⟩
    have e : (⟨s * y, hRO hsy⟩ : h.O) = ⟨s, hRO hs⟩ * y := rfl
    rw [e, map_mul, mul_div_cancel_left₀ _ (residueMap_ne_zero_of_isUnitIn h.res hsU)]
  haveI := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isFractionRing_of_isFractionField hfrac
  haveI := Desingularization.LogResolution.SchemeModels.IsIntegrallyClosedOfIsRegular.isIntegrallyClosed_of_isRegularLocalRing (residueSubalgebra h.O h.ρ R)
  have hnorm : ∀ x : h.KH, IsIntegral (residueSubalgebra h.O h.ρ R) x → x ∈ residueSubalgebra h.O h.ρ R := fun x hx => by
    obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := residueSubalgebra h.O h.ρ R) (K := h.KH)).1 hx
    exact y.2
  obtain ⟨A, hA, hRA, hAW⟩ := exists_isNormalAffineChart_of_mem (isNormalVariety_modelSpace h) hRW
  have hAO : A ≤ h.O := (le_of_mem_spec hRA).trans hRO
  obtain ⟨P, hP, hReq⟩ := id hRA
  have hS'A : residueSubalgebra h.O h.ρ R ∈ spec (residueSubalgebra h.O h.ρ A) := by
    rw [hReq]
    exact MonomialBlowupCenter.residueSubalgebra_localizationAt_mem_spec h.O h.ρ (fun x hx => (h.res.2 x).1 hx) A P hP (hReq ▸ hRO)
  have hsl := hb.spec_iff.1 hS'A
  have hAB : residueSubalgebra h.O h.ρ A ≤ normalization (residueSubalgebra h.O h.ρ A) := fun x hx =>
    Algebra.subset_adjoin (isIntegral_algebraMap (R := ↥(residueSubalgebra h.O h.ρ A)) (A := h.KH) (x := ⟨x, hx⟩))
  have hNS : normalization (residueSubalgebra h.O h.ρ A) ≤ residueSubalgebra h.O h.ρ R :=
    Algebra.adjoin_le fun z hz => hnorm z (isIntegral_of_le hsl.2.1 hz)
  have hspec : residueSubalgebra h.O h.ρ R ∈ spec (normalization (residueSubalgebra h.O h.ρ A)) := hb.spec_iff.2 ⟨hsl.1, hNS, fun x hx => by
    obtain ⟨a, ha, b, hb', hu, e⟩ := hsl.2.2 x hx
    exact ⟨a, hAB ha, b, hAB hb', hu, e⟩⟩
  rw [h.hfr.1]
  exact ⟨A, hA, hAW, hAO, hspec⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap
