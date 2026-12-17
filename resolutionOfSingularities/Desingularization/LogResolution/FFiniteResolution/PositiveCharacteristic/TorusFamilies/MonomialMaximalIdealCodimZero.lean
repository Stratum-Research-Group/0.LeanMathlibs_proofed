import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialCountBound
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.FixesBaseModSet
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SpanInRadicalIn
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

set_option synthInstance.maxHeartbeats 400000

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem maximalIdealMonomialOfCodimZero (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hVar : BirationalSubalgebras.VarietyProperties k) (hIdl : BirationalSubalgebras.IdealSheafProperties k) (hMod : BirationalSubalgebras.ModelProperties k)
    (hSA : PowerSeriesMapProperties k) (hCh : ChainProperties k) (hGa : GaussPointProperties k) (hKp : PreservationProperties k) (hGD : GoodnessDescendsFromGenericTranslate k)
    (hMonomialDivUnitMulMonomial : BirationalSubalgebras.LogCharts.MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : BirationalSubalgebras.LogCharts.MonomialsMemMono k) : MaximalIdealMonomialOfCodimZero k := by
  intro K _ _ j F W V c hModel hOpen hInvV w hw η hGauss z hz ξ hξ hwz hηξ hGood hnu hCod
  classical
  obtain ⟨l, hl, ρ, n, u, n', u', htr, hdat, hR⟩ := hCod.resolve_left hnu
  have hgen := (hGa.gen0 c hModel hOpen hInvV w hw η hGauss z hz ξ hξ hwz hηξ l hl).2
  obtain ⟨τ, hτeq, hτmove⟩ := hSA.word_hom l
  have hτfun : (wordExpansion l).τ = fun f => τ f := funext fun f => (hτeq f).symm
  rw [hτfun] at hgen hR hdat
  have : Finite (wordExpansion l).σ := (wordExpansion l).fin
  set π := pullback F.X F.π with hπ
  have hMv := hMod.var hModel
  have hWvar : IsNormalSeparatedVariety W := hMv.1
  have hVW : V ⊆ W := hOpen.1
  have hVvar : IsNormalSeparatedVariety V := hVar.openVar K V W hWvar hOpen ⟨z, hz⟩
  have hWo : IsOpenIn W W := ⟨subset_rfl, fun R hR => hVar.pt hWvar hR⟩
  have hPt : ∀ R ∈ V, IsPoint R := fun R hR => by
    obtain ⟨A, hA, hRA, -⟩ := hVar.pt hWvar (hVW hR)
    exact ⟨A, hA, hRA⟩
  have hPz := hPt z hz
  have hPξ := hPt ξ hξ
  have : IsLocalRing z := hB.loc_iff.1 (hB.pt hPz).1
  have hξloc : IsLocalSubalgebra ξ := (hB.pt hPξ).1
  have hle : z ≤ ξ := (hB.spec_iff.1 hgen.1).2.1
  have hπI : IsCoherentIdeal W π := hMv.2.2.2.1.1
  obtain ⟨hπz, -, T, -, ⟨f0, hf0T, hf0⟩, hTspan⟩ := hIdl.at_pt hWo hπI (hVW hz)
  have hπξz : π ξ = spanIn ξ (π z) := hIdl.gen hWvar hπI (hVW hz) (hVW hξ) hle
  have hπξ : π ξ ⊆ ξ := (hIdl.at_pt hWo hπI (hVW hξ)).1
  have hπne : ∃ f ∈ π z, f ≠ 0 := ⟨f0, by rw [hTspan]; exact Submodule.subset_span hf0T, hf0⟩
  have hmem := (hCh.word_ok c hz hl).1
  have hpi := (hCh.pi c hModel hOpen hInvV).2 z hz
  have hpk : ∀ p ∈ l, Preserves p.τ (z : Set K) := fun p hp => (hCh.mapsCoeffsInto_of_isMember c hVvar hInvV hz (hmem p hp)).1
  have hτk : Preserves τ (z : Set K) := by
    have := hSA.word_keeps l (S := (z : Set K)) (zero_mem z) hpk
    rwa [hτfun] at this
  have hS : ∀ m ∈ monomials π z, IsUnitMultiple (z : Set K) τ m := by
    intro m hm
    have := hSA.word_scales l (R := z) hpk (fun p hp => (hpi p (hmem p hp)).2 m hm)
    rwa [hτfun] at this
  have hrad : ∀ f ∈ π z, HasCoeffsIn (radicalIn z (π z)) (τ f) := by
    have hk : ∀ p ∈ l, Preserves p.τ (radicalIn z (π z)) := fun p hp =>
      hKp.krad p.τ (hpk p hp) hπz (hpi p (hmem p hp)).1
    have := hSA.word_keeps l (S := radicalIn z (π z)) ⟨zero_mem z, 1, by simp [spanIn]⟩ hk
    rw [hτfun] at this
    intro f hf
    exact this f ⟨hπz hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  obtain ⟨C'⟩ := hGood
  have hGDz := hGD τ z ξ π hτmove hPz hτk hgen hπz hπne hπξz hrad
  obtain ⟨c', hr, -⟩ := hGDz.2.2.2 C'
  have hzloc : IsLocalSubalgebra z := (hB.pt hPz).1
  obtain ⟨l', hll', hF2⟩ := id hl
  set S : Set K := {x | ∃ p ∈ l', x = p.T} with hSdef
  have hmemb : ∀ p ∈ l', ∃ m ∈ c.M, p ∈ m.presentationsAt z := fun p hp => ResidueSeriesAlgebraicity.exists_mem_of_forall₂_of_mem_right hF2 hp
  have hSz : S ⊆ nonUnitsIn z := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨m, hm, hpm⟩ := hmemb p hp
    exact ⟨(hCh.mapsCoeffsInto_of_isMember c hVvar hInvV hz (Or.inr ⟨m, hm, hpm⟩)).2.1, fun hU => hnu ⟨m, hm, p, hpm, hU⟩⟩
  have hJ : spanIn z S ⊆ nonUnitsIn z := fun x hx => by
    rw [← hB.nonU_add hzloc]
    exact (Submodule.span_mono hSz : Submodule.span z S ≤ Submodule.span z (nonUnitsIn z)) hx
  have hSmono : ∀ s ∈ S, s = 0 ∨ s ∈ monomials π z := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨m, hm, i, rfl, R₀, hR₀, hdom⟩ := hmemb p hp
    rcases c.rad m hm i with h0 | hmo
    · exact Or.inl h0
    · right
      have hR₀m := hmo R₀ hR₀
      have hR₀V : R₀ ∈ V := (m.chart i).2.1 hR₀
      have hπzR₀ : π z = spanIn z (π R₀) := hIdl.gen hWvar hπI (hVW hR₀V) (hVW hz) hdom.1
      have hTz : (m.p i).T ∈ z := hdom.1 hR₀m.1
      refine ⟨hTz, hR₀m.2.1, ?_⟩
      rw [hπzR₀, ← GoodnessDescendsFromGenericTranslate.spanIn_radicalIn]
      refine (Submodule.span_mono (fun f hf => ?_) : Submodule.span z (π R₀) ≤ Submodule.span z (radicalIn z {(m.p i).T}))
      obtain ⟨hfR₀, n, hn⟩ := hR₀m.2.2 hf
      refine ⟨hdom.1 hfR₀, n, ?_⟩
      change f ^ n ∈ Submodule.span R₀ {(m.p i).T} at hn
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
      exact Submodule.mem_span_singleton.2 ⟨⟨a, hdom.1 a.2⟩, ha⟩
  have hsc : ∀ q ∈ l, ∀ s ∈ S, IsUnitMultiple (z : Set K) q.τ s := by
    intro q hq s hs
    rcases hSmono s hs with h0 | hmo
    · subst h0
      exact ⟨1, fun d => by rw [coeff_one]; split_ifs <;> simp [one_mem, zero_mem], by simp, by simp⟩
    · exact (hpi q (hmem q hq)).2 s hmo
  have hFixesBaseMod : ∀ q ∈ l, ResidueSeriesAlgebraicity.FixesBaseModSet (k := k) (spanIn z S) q.τ := by
    intro q hq
    rw [hll'] at hq
    rcases List.mem_cons.1 hq with rfl | hq'
    · obtain ⟨-, -, hN, hτt⟩ := c.isTor
      intro a d
      have hc0 : algebraMap k K a ∈ F.G.pc 0 := by
        rw [Algebra.algebraMap_eq_smul_one]; exact (F.G.pc 0).smul_mem a F.G.one
      have e := hτt 0 _ hc0
      simp only [Pi.zero_apply, neg_zero, Int.toNat_zero, pow_zero, Finset.prod_const_one, mul_one] at e
      rw [e, sub_self]; exact (Submodule.span z S).zero_mem
    · obtain ⟨m, hm, i, rfl, R₀, hR₀, hdom⟩ := hmemb q hq'
      obtain ⟨-, -, -, hkt⟩ := (m.chart i).2.2.1
      have hAR₀ : m.A i ≤ R₀ := ((hB.spec_iff.1 hR₀).2).1
      intro a d
      obtain ⟨G, hG, hGe⟩ := hkt a
      rw [← map_sub, hGe, coeff_C_mul, mul_comm]
      have hTS : (m.p i).T ∈ S := ⟨m.p i, hq', rfl⟩
      have := Submodule.smul_mem (Submodule.span z S) (⟨_, hdom.1 (hAR₀ (hG d))⟩ : z) (Submodule.subset_span hTS)
      rwa [Subalgebra.smul_def] at this
  have hword := ResidueSeriesAlgebraicity.fixesBaseModSet_wordExpansion z hSA l (fun q hq => ⟨hpk q hq, hsc q hq, hFixesBaseMod q hq⟩)
  have hk : ResidueSeriesAlgebraicity.FixesBaseModMaximal τ hτk := ResidueSeriesAlgebraicity.fixesBaseModMaximal_of_fixesBaseModSet z τ hτk hJ (fun a d => by rw [hτeq]; exact hword a d)
  haveI : IsLocalRing ξ := hB.loc_iff.1 hξloc
  obtain ⟨d', W', hW', htrd⟩ := ResidueSeriesAlgebraicity.exists_liftsResidueTranscendenceBasis hB ξ hPξ
  have hρ := ResidueSeriesAlgebraicity.le_card_add_numMonomials_of_ratiosAlgIndependent hB τ π hτk hgen hle C' c' hr hS (fun a ha => (hMonomialsMemMono K π z hPz hπz c' a ha).1)
    (hMonomialDivUnitMulMonomial K π z hPz c') n u n' u' (fun i => ⟨(hdat i).1, (hdat i).2.1, (hdat i).2.2.1, (hdat i).2.2.2.1⟩) hR
    hk W' hW'
  have hCd : C'.d = d' + pDegree k := ResidueSeriesAlgebraicity.card_eq_trdeg_add_pDegree hB ξ hPξ C'.W C'.res htrd
  haveI := essFiniteType_of_isPoint hB hPξ
  obtain ⟨dK, hdK, hD⟩ := (pDegreeEqTrdegAddPDegree k).hasPDegree_iff_exists_trdeg_eq.1 C'.dim
  rw [hdK] at htr
  have hle' : dK ≤ ρ + 0 := by exact_mod_cast htr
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
    have := hMonomialsMemMono K π ξ hPξ hπξ C' a ha
    exact ⟨this.1, this.2.2 ha0⟩
  · intro f hf
    rw [← hB.nonU_add hξloc]
    exact Submodule.span_mono (by intro g hg; exact hg.2) hf

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
