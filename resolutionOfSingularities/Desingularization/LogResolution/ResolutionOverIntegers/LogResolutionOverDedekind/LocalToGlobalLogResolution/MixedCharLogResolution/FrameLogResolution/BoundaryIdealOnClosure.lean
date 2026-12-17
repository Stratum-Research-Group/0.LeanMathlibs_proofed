import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LocalizationAtNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing

theorem spanIn_subset_of_subset {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {X : Set K}
    (hX : X ⊆ R) : spanIn R X ⊆ R := fun f hf => by
  simpa using NormalizedBlowupHypotheses.NormalizedBlowupProperties.mul_mem_of_mem_spanIn le_rfl (fun x hx => by rw [mul_one]; exact hX hx) (c := 1) hf

theorem spanIn_normalization_conductor_subset {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Subalgebra k K} :
    spanIn (normalization S) (conductor S) ⊆ conductor S := by
  intro z hz
  have key : ∀ y ∈ normalization S, z * y ∈ S := by
    unfold spanIn at hz; rw [SetLike.mem_coe] at hz
    induction hz using Submodule.span_induction with
    | mem x hx => exact hx.2
    | zero => intro y _; rw [zero_mul]; exact zero_mem _
    | add x w _ _ hx hw => intro y hy; rw [add_mul]; exact add_mem (hx y hy) (hw y hy)
    | smul r x _ hx =>
      intro y hy
      show (r : K) * x * y ∈ S
      rw [mul_comm (r : K) x, mul_assoc]; exact hx _ (mul_mem r.2 hy)
  exact ⟨by simpa using key 1 (one_mem _), key⟩

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
variable (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]

theorem boundaryIdeal_subset {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR : R ∈ h.F.X) : h.F.π R ⊆ R := by
  obtain ⟨C, hC, hRC, hCX⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties.{u} p).pt h.F.var hR
  obtain ⟨Sg, -, hSgC, -, hSg⟩ := h.F.idl C hC hCX
  rw [hSg R hRC]; exact spanIn_subset_of_subset (hSgC.trans (NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hRC))

theorem pullbackBoundaryGenerators_subset (S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) : pullbackBoundaryGenerators h S ⊆ S := by
  rintro z ⟨x, RY, -, -, hx, hρ, rfl⟩
  have hxRY : (x : K) ∈ RY := spanIn_subset_of_subset (by
    rintro f ⟨R, hR, hd, hf⟩; exact hd.1 (boundaryIdeal_subset h hR hf)) hx
  exact hρ x hxRY

theorem boundaryIdealOnClosure_subset (S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) : h.boundaryIdealOnClosure S ⊆ S := spanIn_subset_of_subset (pullbackBoundaryGenerators_subset h S)

theorem pullback_conductor_eq_spanIn {S T : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hS : S ∈ h.closure) (hT : IsLocalSubalgebra T) (hd : Dominates T S) :
    pullback h.closure conductor T = spanIn T (conductor S) := by
  show spanIn T {f | ∃ R ∈ h.closure, Dominates T R ∧ f ∈ conductor R} = spanIn T (conductor S)
  congr 1; ext f; constructor
  · rintro ⟨R, hR', hdR, hf⟩; rwa [eq_of_mem_closure_of_dominates h hR' hS hT hdR hd] at hf
  · intro hf; exact ⟨S, hS, hd, hf⟩

theorem blowupCenterIdeal_subset_radicalIn_boundaryIdealOnClosure {MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} {S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} :
    h.blowupCenterIdeal MM S ⊆ radicalIn S (h.boundaryIdealOnClosure S) := by
  intro x hx
  have key : ∀ n ∈ normalization S, n * x ∈ spanIn S (pullbackBoundaryGenerators h S) := by
    unfold ComponentSetting.blowupCenterIdeal boundaryConductorIdeal spanIn at hx; rw [SetLike.mem_coe] at hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, c, hc, y, hy, rfl⟩ := hz
      intro n hn
      have hcy : c * (y * n) ∈ S := hc.2 _ (mul_mem hy.1 hn)
      have : n * (a * c * y) = c * (y * n) * a := by ring
      rw [this]; exact NormalizedBlowupHypotheses.LocalSubalgebra.mul_mem_span hcy ha
    | zero => intro n _; rw [mul_zero]; exact zero_mem (Submodule.span S (pullbackBoundaryGenerators h S))
    | add z w _ _ hz hw => intro n hn; rw [mul_add]; exact add_mem (hz n hn) (hw n hn)
    | smul r z _ hz =>
      intro n hn
      show n * ((r : h.KH) * z) ∈ spanIn S (pullbackBoundaryGenerators h S)
      rw [← mul_assoc]; exact hz _ (mul_mem hn r.2)
  have hx1 : x ∈ h.boundaryIdealOnClosure S := by
    have := key 1 (one_mem _); rw [one_mul] at this; exact this
  exact ⟨boundaryIdealOnClosure_subset h S hx1, 1, by rw [pow_one]; exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ hx1⟩

end
section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
variable (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]

theorem boundaryIdealOnClosure_subset_radicalIn_blowupCenterIdeal (hCond : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.ConductorAdmissible.{u} p) {MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hMM : IsCoherentIdeal h.FH.X MM) (hcos : IsCosupportedIn h.FH.X MM h.FH.π)
    {S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hS : S ∈ h.closure) : h.boundaryIdealOnClosure S ⊆ radicalIn S (h.blowupCenterIdeal MM S) := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms.{u} p
  intro a ha
  obtain ⟨A, hA, hAW, hAO, hSA⟩ := (mem_closure_iff h).1 hS
  obtain ⟨hB0c, -⟩ := isNormalAffineChart_normalization_residueSubalgebra h hA hAW hAO
  obtain ⟨G, -, hGS, -, hMG⟩ := hMM _ hB0c (spec_normalization_residueSubalgebra_subset h hA hAW hAO)
  have hSloc : IsLocalSubalgebra S := (hb.spec_iff.1 hSA).1
  have hAS : residueSubalgebra h.O h.ρ A ≤ S := NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hSA
  have hSN : S ≤ normalization S := NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_normalization S
  have hB0N : normalization (residueSubalgebra h.O h.ρ A) ≤ normalization S := NormalizedBlowupHypotheses.NormalizedBlowupProperties.normalization_mono hb hAS
  have haS : a ∈ S := boundaryIdealOnClosure_subset h S ha
  have hloc : ∀ P : Ideal (normalization S), P.IsPrime →
      localizationAt (normalization S) P ∈ h.FH.X ∧ S ≤ localizationAt (normalization S) P ∧ a ∈ h.FH.π (localizationAt (normalization S) P) := by
    intro P hP
    have hT0 := localizationAt_normalization_mem_spec h hSA P hP
    have hT := spec_normalization_residueSubalgebra_subset h hA hAW hAO hT0
    have hST : S ≤ localizationAt (normalization S) P := hSN.trans (NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec ⟨P, hP, rfl⟩)
    refine ⟨hT, hST, ?_⟩
    rw [boundaryIdeal_componentFrame_eq_spanIn h hT]
    exact Submodule.span_mono (pullbackBoundaryGenerators_mono h hST) (NormalizedBlowupHypotheses.NormalizedBlowupProperties.spanIn_mono hST ha)
  obtain ⟨n2, hn2⟩ := exists_pow_mem_spanIn_of_localizationAt hb (hGS.trans hB0N) (hSN haS) (fun M hM => by
    obtain ⟨hT, -, haT⟩ := hloc M hM.isPrime
    obtain ⟨-, n, hn⟩ := hcos _ hT haT
    rw [hMG _ (localizationAt_normalization_mem_spec h hSA M hM.isPrime)] at hn
    exact ⟨n, spanIn_subset_spanIn_of_subset (fun x hx => hx) hn⟩)
  have hy : a ^ n2 ∈ normalizationPushforward h.FH.X MM S := by
    refine ⟨spanIn_subset_of_subset (hGS.trans hB0N) hn2, fun T' hT' hd => ?_⟩
    rw [hMG T' (mem_spec_normalization_residueSubalgebra h hA hAW hAO hT' (hAS.trans hd.1))]
    exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.spanIn_mono (NormalizedBlowupHypotheses.NormalizedBlowupProperties.normalization_le hb hd.1 (isLocalSubalgebra_and_isNormal_of_mem_space h hT').2) hn2
  have hcondQ := hCond K h
  obtain ⟨n1, hn1⟩ := exists_pow_mem_spanIn_of_localizationAt hb (fun x (hx : x ∈ conductor S) => hSN hx.1) (hSN haS) (fun M hM => by
    obtain ⟨hT, -, haT⟩ := hloc M hM.isPrime
    have hdom := dominates_localizationAt_normalization_of_isMaximal hb hSloc M hM
    have hTloc := (isLocalSubalgebra_and_isNormal_of_mem_space h hT).1
    have ha' : a ∈ pullback h.FH.X h.FH.π (localizationAt (normalization S) M) := by
      rw [(Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.idealSheafAxioms.{u} p).pull_self h.FH.var h.FH.idl hT]; exact haT
    obtain ⟨-, n, hn⟩ := hcondQ.1.2.2 _ hT ha'
    rw [pullback_conductor_eq_spanIn h hS hTloc hdom] at hn
    exact ⟨n, spanIn_subset_spanIn_of_subset (fun x hx => hx) hn⟩)
  have hc : a ^ n1 ∈ conductor S := spanIn_normalization_conductor_subset hn1
  refine ⟨haS, n1 + n2 + 1, ?_⟩
  have e : a ^ (n1 + n2 + 1) = a * a ^ n1 * a ^ n2 := by ring
  rw [e]
  exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ (NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ ⟨a, ha, a ^ n1, hc, a ^ n2, hy, rfl⟩)

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing
