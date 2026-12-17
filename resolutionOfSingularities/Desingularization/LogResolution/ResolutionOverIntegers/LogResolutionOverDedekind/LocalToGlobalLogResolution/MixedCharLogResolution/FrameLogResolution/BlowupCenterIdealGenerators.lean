import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueImageSet
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ImagePointNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open scoped Pointwise

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ComponentPreimageGenerators

theorem localizationAt_antitone {k K : Type u} [CommRing k] [Field K] [Algebra k K] {N : Subalgebra k K} {P M : Ideal N}
    (hPM : P ≤ M) : localizationAt N M ≤ localizationAt N P := by
  apply Algebra.adjoin_le
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · exact Algebra.subset_adjoin (Or.inr ⟨b, fun h' => hb (hPM h'), rfl⟩)

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
variable (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]

theorem blowupCenterIdeal_eq_spanIn_normalization {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAW : spec A ⊆ h.Wa) (hAO : A ≤ h.O)
    {S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hSA : S ∈ spec (residueSubalgebra h.O h.ρ A)) {MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH}
    {G : Set h.KH} (hG : G ⊆ normalization (residueSubalgebra h.O h.ρ A))
    (hMG : ∀ T ∈ spec (normalization (residueSubalgebra h.O h.ρ A)), MM T = spanIn T G) :
    h.blowupCenterIdeal MM S = spanIn (normalization S) (CompositeValuationRing.pullbackBoundaryGenerators h S * conductor S * G) := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms.{u} p
  have hSl : IsLocalSubalgebra S := (hb.spec_iff.1 hSA).1
  apply Set.Subset.antisymm
  · intro x hx
    apply hb.span_local.2
    rintro R ⟨P, hP, rfl⟩
    obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P hP.ne_top
    have hT := CompositeValuationRing.localizationAt_normalization_mem_spec h hSA M hM.isPrime
    have hLJ := CompositeValuationRing.spanIn_blowupCenterIdeal_eq_spanIn_mul h hA hAW hAO hSA hG hMG (R' := localizationAt (normalization S) P)
      (T := localizationAt (normalization S) M) (NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec ⟨P, hP, rfl⟩) (CompositeValuationRing.spec_normalization_residueSubalgebra_subset h hA hAW hAO hT)
      (CompositeValuationRing.dominates_localizationAt_normalization_of_isMaximal hb hSl M hM) (localizationAt_antitone hPM)
    rw [← hLJ]; exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ hx
  · show _ ⊆ spanIn (normalization S) _
    exact CompositeValuationRing.spanIn_subset_spanIn_of_subset (CompositeValuationRing.mul_conductor_mul_subset_blowupCenterIdeal h hA hAW hAO hSA hG hMG)

theorem exists_finite_generators_blowupCenterIdeal {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAW : spec A ⊆ h.Wa) (hAO : A ≤ h.O)
    {MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hMM : IsCoherentIdeal h.FH.X MM) :
    ∃ Tf : Set h.KH, Tf.Finite ∧ Tf ⊆ residueSubalgebra h.O h.ρ A ∧
      ∀ S ∈ spec (residueSubalgebra h.O h.ρ A), h.blowupCenterIdeal MM S = spanIn S Tf := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms.{u} p
  obtain ⟨hNc, T0, hT0f, hT0⟩ := CompositeValuationRing.isNormalAffineChart_normalization_residueSubalgebra h hA hAW hAO
  obtain ⟨G, hGf, hGN, -, hMG⟩ := hMM _ hNc (CompositeValuationRing.spec_normalization_residueSubalgebra_subset h hA hAW hAO)
  obtain ⟨P0, hP0f, hP0A, -, hP0⟩ := CompositeValuationRing.isCoherentIdeal_pullback_modelSpace h A hA hAW
  have hBn : IsNoetherianRing (residueSubalgebra h.O h.ρ A) := by
    have : Algebra.FiniteType (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) (residueSubalgebra h.O h.ρ A) :=
      (Subalgebra.fg_iff_finiteType _).1 (CompositeValuationRing.fg_residueSubalgebra hA.1 hAO)
    exact Algebra.FiniteType.isNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) (residueSubalgebra h.O h.ρ A)
  obtain ⟨C0, hC0c, hC0f, hC0⟩ := hb.fin_span (A := residueSubalgebra h.O h.ρ A) (S := conductor (residueSubalgebra h.O h.ρ A)) hBn
    (fun x hx => hx.1)
  have hT0N : T0 ⊆ normalization (residueSubalgebra h.O h.ρ A) := by
    intro t ht; rw [SetLike.mem_coe, ← SetLike.mem_coe, hT0]; exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ ht
  have hT1N : insert 1 T0 ⊆ normalization (residueSubalgebra h.O h.ρ A) := by
    intro t ht
    rcases ht with rfl | ht
    · exact one_mem _
    · exact hT0N ht
  have hT1 : (normalization (residueSubalgebra h.O h.ρ A) : Set h.KH) = spanIn (residueSubalgebra h.O h.ρ A) (insert 1 T0) := by
    apply Set.Subset.antisymm
    · rw [hT0]; exact Submodule.span_mono (Set.subset_insert _ _)
    · rw [hT0]
      apply CompositeValuationRing.spanIn_subset_spanIn_of_subset
      intro t ht; rw [← hT0]; exact hT1N ht
  refine ⟨residueImageSet h.ρ P0 * C0 * G * insert 1 T0, (((residueImageSet_finite hP0f).mul hC0f).mul hGf).mul (hT0f.insert 1),
    ?_, ?_⟩
  · rintro _ ⟨_, ⟨_, ⟨a, ⟨y, hy, rfl⟩, c, hc, rfl⟩, g, hg, rfl⟩, t, ht, rfl⟩
    have hyB : h.ρ y ∈ residueSubalgebra h.O h.ρ A := Subalgebra.mem_map.2 ⟨y, hP0A hy, rfl⟩
    have hgt : g * t ∈ normalization (residueSubalgebra h.O h.ρ A) := mul_mem (hGN hg) (hT1N ht)
    have hcgt : c * (g * t) ∈ residueSubalgebra h.O h.ρ A := (hC0c hc).2 _ hgt
    have e : h.ρ y * c * g * t = h.ρ y * (c * (g * t)) := by ring
    show h.ρ y * c * g * t ∈ residueSubalgebra h.O h.ρ A
    rw [e]; exact mul_mem hyB hcgt
  · intro S hSA
    have hSl : IsLocalSubalgebra S := (hb.spec_iff.1 hSA).1
    have hBS : residueSubalgebra h.O h.ρ A ≤ S := NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hSA
    have hSN : S ≤ normalization S := NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_normalization S
    obtain ⟨q, hq, rfl⟩ := id hSA
    rw [blowupCenterIdeal_eq_spanIn_normalization h hA hAW hAO hSA hGN hMG]
    have hπ : h.boundaryIdealOnClosure (localizationAt (residueSubalgebra h.O h.ρ A) q) = spanIn (localizationAt (residueSubalgebra h.O h.ρ A) q) (residueImageSet h.ρ P0) :=
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ImagePoint.pullbackAlong_eq_spanIn_image hb (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties.{u} p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.idealSheafAxioms.{u} p)
        (CompositeValuationRing.isNormalVariety_modelSpace h) (CompositeValuationRing.isCoherentIdeal_pullback_modelSpace h) h.res.2 hAW hAO ⟨hP0A, hP0⟩ hSl hBS
    have e1 := span_eq_span_of_subset_spanIn hSN (X := CompositeValuationRing.pullbackBoundaryGenerators h (localizationAt (residueSubalgebra h.O h.ρ A) q)) (Y := residueImageSet h.ρ P0)
      (fun x hx => by rw [← hπ]; exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ hx)
      (fun x hx => by rw [← CompositeValuationRing.boundaryIdealOnClosure_eq_spanIn, hπ]; exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ hx)
    have e2 := span_eq_span_of_subset_spanIn hSN (X := conductor (localizationAt (residueSubalgebra h.O h.ρ A) q)) (Y := C0)
      (fun x hx => by
        obtain ⟨m, hm, hmx⟩ := ConductorOfNormalization.exists_mul_mem_conductor_of_mem_conductor_localizationAt hT1 (hT0f.insert 1) hq hx
        have hmx' : (m : h.KH) * x ∈ spanIn (residueSubalgebra h.O h.ρ A) C0 := by
          rw [hC0]; exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ hmx
        exact mem_spanIn_of_isUnitIn_mul (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra.isUnitIn_localizationAt hm) (NormalizedBlowupHypotheses.NormalizedBlowupProperties.spanIn_mono hBS hmx'))
      (fun c hc => NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ (ConductorOfNormalization.mem_conductor_localizationAt hq (hC0c hc)))
    have e3 : spanIn (normalization (localizationAt (residueSubalgebra h.O h.ρ A) q))
        (CompositeValuationRing.pullbackBoundaryGenerators h (localizationAt (residueSubalgebra h.O h.ρ A) q) * conductor (localizationAt (residueSubalgebra h.O h.ρ A) q) * G) =
        spanIn (normalization (localizationAt (residueSubalgebra h.O h.ρ A) q)) (residueImageSet h.ρ P0 * C0 * G) := by
      rw [CompositeValuationRing.spanIn_mul_mul_eq_span_mul_mul, CompositeValuationRing.spanIn_mul_mul_eq_span_mul_mul, e1, e2]
    rw [e3]
    apply spanIn_eq_spanIn_mul_of_subset hSN
    · intro y hy
      obtain ⟨s, hs, hsu, hsy⟩ := CompositeValuationRing.exists_isUnitIn_mul_mem_normalization_residueSubalgebra h hSA y hy
      have : s * y ∈ spanIn (residueSubalgebra h.O h.ρ A) (insert 1 T0) := by rw [← hT1]; exact hsy
      exact mem_spanIn_of_isUnitIn_mul hsu (NormalizedBlowupHypotheses.NormalizedBlowupProperties.spanIn_mono hBS this)
    · exact fun t ht => NormalizedBlowupHypotheses.NormalizedBlowupProperties.normalization_mono hb hBS (hT1N ht)

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ComponentPreimageGenerators
