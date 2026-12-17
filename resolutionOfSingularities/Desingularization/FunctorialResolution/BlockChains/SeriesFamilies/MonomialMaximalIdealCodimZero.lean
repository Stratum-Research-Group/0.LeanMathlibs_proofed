import Desingularization.SemistableReduction.SeriesFamilies.MonomialMaximalIdealCodimZero
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.RankAndRestrictionConditions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

set_option synthInstance.maxHeartbeats 400000

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.maximalIdealMonomialOfCodZero (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hVar : BirationalAlgebra.NormalVarietyProperties k) (hIdl : BirationalAlgebra.CoherentIdealProperties k) (hMod : BirationalAlgebra.NormalizedBlowupModelProperties k)
    (hSA : CoeffSpanProperties k) (hCh : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hGa : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPointGenerizationProperties k) (hKp : CoeffPreservationProperties k) (hGD : GoodDescendsFromGenericTranslate k)
    (hMonomialDivUnitTimesMonomial : BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) (hMonoidMonomialsAreMonomial : BirationalAlgebra.LogCharts.MonoidMonomialsAreMonomial k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.MaximalIdealMonomialOfCodZero k := by
  intro K _ _ j F W V c hModel hOpen hInvV w hw η hGauss z hz ξ hξ hwz hηξ hGood hCod
  classical
  obtain ⟨l, hl, ρ, n, u, n', u', htr, hdat, hR⟩ := hCod
  have hgen := (hGa.gen0 c hModel hOpen hInvV w hw η hGauss z hz ξ hξ hwz hηξ l hl).2
  obtain ⟨τ, hτeq, hτmove⟩ := hSA.word_hom l
  have hτfun : (composeList l).τ = fun f => τ f := funext fun f => (hτeq f).symm
  rw [hτfun] at hgen hR hdat
  have : Finite (composeList l).σ := (composeList l).fin
  set π := Desingularization.LogRegularModels.pullback F.X F.π with hπ
  have hMv := hMod.var hModel
  have hWvar : Desingularization.LogRegularModels.IsNormalVariety W := hMv.1
  have hVW : V ⊆ W := hOpen.1
  have hVvar : Desingularization.LogRegularModels.IsNormalVariety V := hVar.openVar K V W hWvar hOpen ⟨z, hz⟩
  have hWo : Desingularization.LogRegularModels.IsOpenSubspace W W := ⟨subset_rfl, fun R hR => hVar.pt hWvar hR⟩
  have hPt : ∀ R ∈ V, IsPoint R := fun R hR => by
    obtain ⟨A, hA, hRA, -⟩ := hVar.pt hWvar (hVW hR)
    exact ⟨A, hA, hRA⟩
  have hPz := hPt z hz
  have hPξ := hPt ξ hξ
  have : IsLocalRing z := hB.loc_iff.1 (hB.pt hPz).1
  have hξloc : IsLocalSubalgebra ξ := (hB.pt hPξ).1
  have hle : z ≤ ξ := (hB.spec_iff.1 hgen.1).2.1
  have hπI : Desingularization.LogRegularModels.IsCoherentIdeal W π := hMv.2.2.2.1.1
  obtain ⟨hπz, -, T, -, ⟨f0, hf0T, hf0⟩, hTspan⟩ := hIdl.at_pt hWo hπI (hVW hz)
  have hπξz : π ξ = Desingularization.LogRegularModels.spanIn ξ (π z) := hIdl.gen hWvar hπI (hVW hz) (hVW hξ) hle
  have hπξ : π ξ ⊆ ξ := (hIdl.at_pt hWo hπI (hVW hξ)).1
  have hπne : ∃ f ∈ π z, f ≠ 0 := ⟨f0, by rw [hTspan]; exact Submodule.subset_span hf0T, hf0⟩
  have hmem := (hCh.word_ok c hz hl).1
  have hpi := (hCh.pi c hModel hOpen hInvV).2 z hz
  have hpk : ∀ p ∈ l, PreservesCoeffs p.τ (z : Set K) := fun p hp => (hCh.mapsCoeffsInto_of_isMember c hVvar hInvV hz (hmem p hp)).1
  have hτk : PreservesCoeffs τ (z : Set K) := by
    have := hSA.word_keeps l (S := (z : Set K)) (zero_mem z) hpk
    rwa [hτfun] at this
  have hS : ∀ m ∈ Desingularization.LogRegularModels.monomials π z, MapsToUnitMultiple (z : Set K) τ m := by
    intro m hm
    have := hSA.word_scales l (R := z) hpk (fun p hp => (hpi p (hmem p hp)).2 m hm)
    rwa [hτfun] at this
  have hrad : ∀ f ∈ π z, HasCoeffsIn (Desingularization.LogRegularModels.radical z (π z)) (τ f) := by
    have hk : ∀ p ∈ l, PreservesCoeffs p.τ (Desingularization.LogRegularModels.radical z (π z)) := fun p hp =>
      hKp.krad p.τ (hpk p hp) hπz (hpi p (hmem p hp)).1
    have := hSA.word_keeps l (S := Desingularization.LogRegularModels.radical z (π z)) ⟨zero_mem z, 1, by simp [Desingularization.LogRegularModels.spanIn]⟩ hk
    rw [hτfun] at this
    intro f hf
    exact this f ⟨hπz hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  obtain ⟨C'⟩ := hGood
  have hGDz := hGD τ z ξ π hτmove hPz hτk hgen hπz hπne hπξz hrad
  obtain ⟨c', hr, -⟩ := hGDz.2.2.2 C'
  have hρ := ResidueReduction.le_dim_add_rank_of_ratiosAlgIndependentAt hB τ π hτk hgen hle C' c' hr hS (fun a ha => (hMonoidMonomialsAreMonomial K π z hPz hπz c' a ha).1)
    (hMonomialDivUnitTimesMonomial K π z hPz c') n u n' u' (fun i => ⟨(hdat i).1, (hdat i).2.1, (hdat i).2.2.1, (hdat i).2.2.2.1⟩) hR
  have hdim := C'.dim
  rw [hdim] at htr
  have hle' : C'.r + C'.c + C'.d ≤ ρ + 0 := by exact_mod_cast htr
  have hc0 : C'.c = 0 := by omega
  have hy : Set.range C'.y = ∅ := by
    have : IsEmpty (Fin C'.c) := by rw [hc0]; infer_instance
    exact Set.range_eq_empty _
  have hmaxl := C'.maxl
  rw [hy, Set.union_empty] at hmaxl
  apply Set.Subset.antisymm
  · intro f hf
    rw [hmaxl] at hf
    refine Submodule.span_mono ?_ hf
    rintro g ⟨a, ha, ha0, rfl⟩
    have := hMonoidMonomialsAreMonomial K π ξ hPξ hπξ C' a ha
    exact ⟨this.1, this.2.2 ha0⟩
  · intro f hf
    rw [← hB.nonU_add hξloc]
    exact Submodule.span_mono (by intro g hg; exact hg.2) hf

end Desingularization.SemistableReduction.BallFamilies
