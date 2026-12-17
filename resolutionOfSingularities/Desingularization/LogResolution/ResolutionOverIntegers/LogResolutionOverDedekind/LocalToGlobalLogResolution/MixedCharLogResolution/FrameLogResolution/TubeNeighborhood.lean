import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.TubeIdealNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentConductor
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TubeNeighborhood

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_idealNorm_sublevel_subset_tube (hB : ChartAxioms k) (hP : ValuativePointProperties k) (hM : ModelProperties k) (hT : TubeTopologyContinuity k) (hCC : ChartTubeIsCompact k)
    {j : ℕ} (F : EquivariantBoundaryVariety k K j) (Ds : Set (Subalgebra k K)) (hD : Ds.Finite)
    (Wa Wb V' : PointSpace k K) (hWa : F.IsBlowupModel Wa) (hWb : F.IsBlowupModel Wb)
    (hV' : ∀ R' ∈ Wb, (1 : K) ∉ pullback F.X F.π R' → (∃ O ∈ Ds, R' ≤ O) → R' ∈ V') :
    ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν →
      {w | w ∈ F.normSphere ∧ idealNorm Wa (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal Ds) w ≤ Real.exp (1 - (ν : ℝ))} ⊆ F.tube V' := by
  classical
  letI := F.topology
  have hvWa := (hM.var hWa).1
  have hvWb := (hM.var hWb).1
  set V2 : PointSpace k K := {R ∈ Wb | ∀ O ∈ Ds, ¬ R ≤ O} with hV2
  have hV2o : IsOpenSubspace V2 Wb := isOpenSubspace_setOf_forall_not_le hB hvWb hD
  have hcl := (hT.lcompact K j F).2.2 Wb V2 hWb hV2o
  rw [isClosed_induced_iff] at hcl
  obtain ⟨C, hC, hCe⟩ := hcl
  have hCiff : ∀ w ∈ F.normSphere, w ∈ C ↔ w ∈ F.tube V2 := by
    intro w hw
    have := Set.ext_iff.1 hCe ⟨w, hw⟩
    simpa only [Set.mem_preimage] using this
  have hcov : ∀ w ∈ F.normSphere, w ∉ F.tube V2 → w ∈ F.tube V' := by
    intro w hw hn
    have hwX : w ∈ F.tube F.X := hw.1
    obtain ⟨R', ⟨hR'W, c'⟩, -⟩ := hM.centre hWb hwX
    by_cases hR'V : R' ∈ V'
    · exact ⟨hwX.1, hwX.2.1, R', hR'V, c'⟩
    · exfalso; apply hn
      exact ⟨hwX.1, hwX.2.1, R', ⟨hR'W, fun O hO hle =>
        hR'V (hV' R' hR'W (one_not_mem_pullback_of_isCentredAt hP hM hWb hw hR'W c') ⟨O, hO, hle⟩)⟩, c'⟩
  obtain ⟨⟨s, hsfin, -, hsch, hWaeq⟩, -⟩ := id hvWa
  have hchart : ∀ A ∈ s, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν → ∀ w ∈ F.normSphere ∩ F.tube (spec A),
      idealNorm Wa (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal Ds) w ≤ Real.exp (1 - (ν : ℝ)) → w ∈ F.tube V' := by
    intro A hA
    have hAc := hsch A hA
    have hAW : spec A ⊆ Wa := by rw [hWaeq]; exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
    set IA : Set K := {f | f ∈ A ∧ ∀ O ∈ Ds, A ≤ O → f ∈ nonUnitsIn O} with hIA
    obtain ⟨T, hTSubset, hTfin, hTspan⟩ := hB.fin_span (A := A) (S := IA) (hB.chart hAc).1 (fun f hf => hf.1)
    have h0 : ∀ w ∈ F.normSphere ∩ F.tube (spec A), (∀ g ∈ hTfin.toFinset, w.v g = 0) → w ∉ C := by
      intro w hwS hz hwC
      have htube := (hCiff w hwS.1).1 hwC
      obtain ⟨R', hR'V2, c'⟩ := htube.2.2
      obtain ⟨R, hRA, c⟩ := hwS.2.2.2
      have AR : A ≤ w.R := (le_of_mem_spec hRA).trans c.1
      have hIA0 : ∀ f ∈ IA, w.v f = 0 := by
        intro f hf
        have hfT : f ∈ spanIn A T := by rw [hTspan]; exact Submodule.subset_span hf
        exact toFun_eq_zero_of_mem_spanIn w AR (fun g hg => (hTSubset hg).1)
          (fun g hg => hz g ((Set.Finite.mem_toFinset _).2 hg)) hfT
      have hO : ∃ O ∈ Ds, A ≤ O ∧ ∀ a ∈ A, a ∈ nonUnitsIn O → w.v a = 0 := by
        by_contra hcon
        push Not at hcon
        choose! a haA haN hav using hcon
        have hTA : {O ∈ Ds | A ≤ O}.Finite := hD.subset (Set.sep_subset _ _)
        set TA := hTA.toFinset with hTAdef
        have hmem : ∀ O, O ∈ TA ↔ O ∈ Ds ∧ A ≤ O := fun O => by simp [TA]
        have hPA : (∏ O ∈ TA, a O) ∈ IA := by
          refine ⟨prod_mem fun O hO => haA O ((hmem O).1 hO).1 ((hmem O).1 hO).2, fun O hO hAO => ?_⟩
          have hMemTubeSet : O ∈ TA := (hmem O).2 ⟨hO, hAO⟩
          rw [← Finset.mul_prod_erase TA a hMemTubeSet]
          exact mul_mem_nonUnitsIn (haN O hO hAO) (prod_mem fun O' hO' =>
            hAO (haA O' ((hmem O').1 (Finset.mem_of_mem_erase hO')).1 ((hmem O').1 (Finset.mem_of_mem_erase hO')).2))
        have hv := hIA0 _ hPA
        rw [toFun_prod w TA a (fun O hO => AR (haA O ((hmem O).1 hO).1 ((hmem O).1 hO).2)),
          Finset.prod_eq_zero_iff] at hv
        obtain ⟨O, hO, hvO⟩ := hv
        exact hav O ((hmem O).1 hO).1 ((hmem O).1 hO).2 hvO
      obtain ⟨O, hODs, hAO, hvan⟩ := hO
      have hwRWa : w.R ∈ Wa := (((hM.var hWa).2.2.2.2.2 w.R).2 ⟨hwS.2.1, hwS.2.2.1⟩).1
      have hle := point_le_of_toFun_eq_zero hvWa hAW w hwRWa hRA c hAO hvan
      exact hR'V2.2 O hODs (c'.1.trans hle)
    obtain ⟨ν₀, hν₀⟩ := exists_forall_le_exp_not_mem_of_isCompact (hCC hWa hAc hAW) hC hTfin.toFinset (fun g w => w.v g)
      (fun g hg => hT.cont_fun hWa hAc hAW (hTSubset ((Set.Finite.mem_toFinset _).1 hg)).1)
      (fun g _ w _ => w.nonneg g) h0
    refine ⟨ν₀, fun ν hν w hwS hwn => hcov w hwS.1 fun htube => ?_⟩
    refine hν₀ ν hν w hwS (fun g hg => ?_) ((hCiff w hwS.1).2 htube)
    obtain ⟨R, hRA, c⟩ := hwS.2.2.2
    have hgT := hTSubset ((Set.Finite.mem_toFinset _).1 hg)
    refine (toFun_le_idealNorm (hAW hRA) c (by intro R' f hf; exact hf.1) ?_).trans hwn
    exact ⟨le_of_mem_spec hRA hgT.1, fun O hO hRO => hgT.2 O hO ((le_of_mem_spec hRA).trans hRO)⟩
  choose! νf hνf using hchart
  refine ⟨hsfin.toFinset.sup νf, fun ν hν w hw => ?_⟩
  obtain ⟨hwL, hwn⟩ := hw
  obtain ⟨R, ⟨hRW, c⟩, -⟩ := hM.centre hWa hwL.1
  have hRW' := hRW
  rw [hWaeq] at hRW'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hRW'
  exact hνf A hA ν ((Finset.le_sup ((Set.Finite.mem_toFinset _).2 hA)).trans hν) w
    ⟨hwL, hwL.1.1, hwL.1.2.1, R, hRA, c⟩ hwn

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TubeNeighborhood

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem normSublevelSet_subset_tube : NormSublevelSetSubsetTube.{u} p := by
  intro K _ _ _ F _ m D hDD _ Wa Wb V' hWa hWb _ _ hV'
  exact TubeNeighborhood.exists_idealNorm_sublevel_subset_tube (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.valuativePointProperties p)
    (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.tubeTopologyContinuity p)
    (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartTubeIsCompact p) F (D 0)
    (hDD.1 0).1 Wa Wb V' hWa hWb hV'

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
