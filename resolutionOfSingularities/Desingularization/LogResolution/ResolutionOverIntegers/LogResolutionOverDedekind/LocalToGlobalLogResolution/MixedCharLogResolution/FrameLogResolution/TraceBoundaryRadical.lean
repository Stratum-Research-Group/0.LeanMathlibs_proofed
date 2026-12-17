import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ProjectiveChartNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentPullbackAlong
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueBoundaryEquationTrace
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.HypersurfaceFrame
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing IsLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapOnSubring Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceRadical

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceRadical

theorem spanIn_subset_spanIn_of_subset {k L : Type u} [CommRing k] [Field L] [Algebra k L] {S : Subalgebra k L} {T U : Set L}
    (h : T ⊆ spanIn S U) : spanIn S T ⊆ spanIn S U :=
  fun _ hz => (Submodule.span_le.2 h) hz

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceRadical

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem traceBoundaryRadicalEqProdEquations : HypersurfaceFrameExistence.TraceBoundaryRadicalEqProdEquations.{u} p := by
  intro K _ _ _ F hF m D hD hS W hW O hO KH _ _ _ ρ hρ FH hH R hRX hR1 hRO C hC i₀ hk t e
  have hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p
  have hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p
  have hnf : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsFiniteChart (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.normalizationIsFiniteChart p
  obtain ⟨hOX, hODVR, hO1⟩ := (hD.1 0).2 O hO
  obtain ⟨hWv, -, -, -, -, hiff⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).var (K := K) hW
  have hOW : O ∈ W := ((hiff O).2 ⟨hOX, hO1⟩).1
  have hRW : R ∈ W := ((hiff R).2 ⟨hRX, hR1⟩).1
  obtain ⟨hreg, hn⟩ := residueImageRegularNormalOffBoundary p K F hF D hD hS O hO KH ρ hρ R hRX hR1 hRO
  have hSl : IsLocalSubalgebra (residueSubalgebra O ρ R) := (hb.loc_iff).2 hreg.toIsLocalRing
  have hSn := residueSubalgebra_mem_normalizedClosure hb hv hρ.2 hWv hRW hRO hSl hn
  obtain ⟨A₁, hA₁, hA₁W, hA₁O, hSA₁⟩ := hSn
  have hSpt : IsChartPoint (residueSubalgebra O ρ R) :=
    ⟨_, (Normalization.isNormalAffineChart_normalization_imagePoint hb hv hnf hρ.2 hρ.1 hWv hOW hA₁ hA₁W hA₁O).1, hSA₁⟩
  have hSX : residueSubalgebra O ρ R ∈ FH.X := by rw [hH.1]; exact residueSubalgebra_mem_normalizedClosure hb hv hρ.2 hWv hRW hRO hSl hn
  obtain ⟨A, hA, hRA, -⟩ := hv.pt F.var hRX
  have hpt : IsChartPoint R := ⟨A, hA, hRA⟩
  have : IsLocalRing R := isLocalRing_of_isChartPoint hpt
  have : IsNoetherianRing R := isNoetherianRing_of_isChartPoint hpt
  have hOR : O ∈ spec R := (hv.gen F.var hRX).2 ⟨hOX, hRO⟩
  have hloc : IsLocalizationOf R O := ((hb.spec_iff).1 hOR).2
  have hx := boundaryEquation_mem C hC
  set S := residueSubalgebra O ρ R with hSdef
  set xb : Fin t → KH := fun l => ρ ⟨C.boundaryEquation (e l), hRO (hx (e l))⟩ with hxb
  have hxbS : ∀ l, xb l ∈ S := fun l => ResidueMapOnSubring.mem_residueSubalgebra.2 ⟨_, hx (e l), rfl⟩
  have hπS : FH.π S = pullbackAlong W O ρ (pullback F.X F.π) S := hH.2.1 S hSX
  have h1S : (1 : KH) ∈ FH.π S := by
    rw [hπS]
    refine Submodule.subset_span ⟨1, R, hRW, hRO, ?_, fun y hy => ResidueMapOnSubring.mem_residueSubalgebra.2 ⟨y, hy, rfl⟩,
      (map_one ρ).symm⟩
    exact Submodule.subset_span ⟨R, hRX, ⟨le_rfl, subset_rfl⟩, hR1⟩
  have hπsub : FH.π S ⊆ S := by
    rw [hπS]
    intro z hz
    unfold pullbackAlong spanIn at hz
    rw [SetLike.mem_coe] at hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, RY, -, -, hxI, hRYS, rfl⟩ := hy
      exact hRYS x (MonomialBlowupCenter.pullback_boundaryIdeal_subset F RY hxI)
    | zero => exact S.zero_mem
    | add a b _ _ ha hb => exact S.add_mem ha hb
    | smul a y _ hy => exact S.mul_mem a.2 hy
  have hPS : (∏ l, xb l) ∈ S := Subalgebra.prod_mem _ fun l _ => hxbS l
  have hProdMemAllDivisors : (∏ l, xb l) ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal (traceDivisors F D O ρ) S := by
    refine ⟨hPS, fun S' hS' hSS' => ?_⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hS'
    obtain ⟨R', hR'X, -, hR'O, ⟨O₂, hO₂, hne, hR'O₂⟩, rfl, hdvr⟩ := hi
    obtain ⟨A', hA', hR'A', -⟩ := hv.pt F.var hR'X
    have hR'l : IsLocalSubalgebra R' := (hb.pt ⟨A', hA', hR'A'⟩).1
    have hS'l : IsLocalSubalgebra (residueSubalgebra O ρ R') := (hb.val hdvr.1).1
    have hRR' : R ≤ R' := le_of_residueSubalgebra_le hb hv hρ.2 F.var hRX hR'X hRO hR'O hS'l hR'l hSS'
    have hRO₂ := hRR'.trans hR'O₂
    obtain ⟨hO₂X, hO₂DVR, -⟩ := (hD.1 i.succ).2 O₂ hO₂
    have hO₂R : O₂ ∈ spec R := (hv.gen F.var hRX).2 ⟨hO₂X, hRO₂⟩
    have hloc₂ := ((hb.spec_iff).1 hO₂R).2
    obtain ⟨c, hc, hkc⟩ := exists_nonUnitsIn_iff_mem_span_boundaryEquation C hC hRO₂ hloc₂ hO₂DVR.1
      (spanIn_boundaryIdealWithDivisors_subset_nonUnitsIn p F D hRX hO₂ hRO₂ ((hb.spec_iff).1 hO₂R).1)
    have hci : c ≠ i₀ := by
      rintro rfl
      exact hne (eq_of_isLocalizationOf_of_nonUnitsIn_iff hRO hRO₂ hloc hloc₂
        fun f hf => (hk ⟨f, hf⟩).trans (hkc ⟨f, hf⟩).symm).symm
    have hxc : C.boundaryEquation c ∈ nonUnitsIn R' := ⟨hRR' (hx c), fun hu => hc.2 ⟨hR'O₂ hu.1, hu.2.1, hR'O₂ hu.2.2⟩⟩
    have hρc := apply_mem_nonUnitsIn_residueSubalgebra hρ.2 hR'O hR'l hxc
    have hel : (e (e.symm ⟨c, hci⟩) : Fin C.r) = c := by simp
    have hl₀ : xb (e.symm ⟨c, hci⟩) = ρ ⟨C.boundaryEquation c, hR'O hxc.1⟩ :=
      congrArg ρ (Subtype.ext (show C.boundaryEquation (e (e.symm ⟨c, hci⟩) : Fin C.r) = C.boundaryEquation c by rw [hel]))
    rw [← Finset.mul_prod_erase Finset.univ xb (Finset.mem_univ (e.symm ⟨c, hci⟩)), hl₀]
    exact mul_mem_nonUnitsIn hρc (Subalgebra.prod_mem _ fun l _ => hSS' (hxbS l))
  have hIl : ∀ l, (Ideal.span {residueMapOnSubring ρ hRO ⟨C.boundaryEquation (e l), hx (e l)⟩}).IsPrime ∧
      spanIn S (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors FH.π (traceDivisors F D O ρ) S) ⊆ spanIn S {xb l} := by
    intro l
    obtain ⟨hIp, i, hT⟩ := localizationAt_residueBoundaryEquation_mem_traceDivisors p F hD hO hρ hRX hR1 hRO hSpt C hC i₀ hk (e l) (e l).2
    refine ⟨hIp, ?_⟩
    have hgen : ∀ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal (traceDivisors F D O ρ) S, b ∈ spanIn S {xb l} := by
      intro b hb'
      have hbT := hb'.2 _ (Set.mem_iUnion.2 ⟨i, hT⟩) (fun _ hx => Algebra.subset_adjoin (Or.inl hx))
      have h2 := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.mem_iff_not_isUnitIn_localizationAt hIp ⟨b, hb'.1⟩).2 hbT.2
      rw [mem_span_singleton_iff_mem_spanIn] at h2
      exact h2
    have hB : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors FH.π (traceDivisors F D O ρ) S ⊆ spanIn S {xb l} :=
      spanIn_subset_spanIn_of_subset (by
        rintro _ ⟨a, ha, b, hb', rfl⟩
        exact SncCoordinateDrop.mul_mem_spanIn_singleton (hπsub ha) (hgen b hb'))
    exact spanIn_subset_spanIn_of_subset hB
  apply Set.Subset.antisymm
  · rintro f ⟨hfS, n, hn⟩
    have hfl : ∀ l, f ∈ spanIn S {xb l} := by
      intro l
      obtain ⟨hIp, hsub⟩ := hIl l
      have h1 : (⟨f, hfS⟩ : S) ^ n ∈ Ideal.span {residueMapOnSubring ρ hRO ⟨C.boundaryEquation (e l), hx (e l)⟩} := by
        rw [mem_span_singleton_iff_mem_spanIn, SubmonoidClass.coe_pow]; exact hsub hn
      have h2 := hIp.mem_of_pow_mem n h1
      rw [mem_span_singleton_iff_mem_spanIn] at h2
      exact h2
    exact ⟨hfS, _, SncCoordinateDrop.pow_card_mem_spanIn_prod Finset.univ xb hfS (fun l _ => hfl l)⟩
  · rintro f ⟨hfS, n, hn⟩
    refine ⟨hfS, n, spanIn_subset_spanIn_of_subset ?_ hn⟩
    rintro _ rfl
    exact Submodule.subset_span (Submodule.subset_span ⟨1, h1S, _, hProdMemAllDivisors, (one_mul _).symm⟩)

theorem existsHypersurfaceFrame_of_realizableDivisorNormalization (hRH : RealizableDivisorNormalization.{u} p) : NormalizedBlowupProperties.ExistsHypersurfaceFrame.{u} p :=
  HypersurfaceFrameExistence.existsHypersurfaceFrame_of_traceBoundaryRadical p hRH (traceBoundaryRadicalEqProdEquations p)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
