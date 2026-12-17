import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.RadiusTorsorUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
universe u
namespace CubeDomination
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

def boundaryLeSpanLocus {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] {j : ℕ} (Fp : EquivariantBoundaryVariety k K' j) (μ : K') :
    PointSpace k K' :=
  {R | R ∈ normalizedBlowup Fp.X (spanSingletonAddBoundary μ Fp.π) ∧ pullback Fp.X Fp.π R ⊆ spanSingleton μ R}

end CubeDomination

variable (k : Type u) [CommRing k]
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.CubeDomination

theorem unitLocusSubsetBlowupOfTorsorBlowup_of_chartAxioms (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupCalculus k)
    (hM : ModelProperties k) (hgr : GradingProperties k) (hk : KrullDomainProperty k) (hnf : NormalizationFinite k) : NumeratorDenominatorIdeals.UnitLocusSubsetBlowupOfTorsorBlowup k := by
  intro K K' _ _ _ _ _ _ _ _ j F μ F' I U m mm0 mm W hcube hleaf hgen hmm0 _hlev hmm hm0 hW hWo hne hinv hgood
    htors Fp hFp hVne
  have hr : 0 < m.num.D * m.den.D := Nat.mul_pos m.num.pos m.den.pos
  have hH : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F W (normalizedBlowup U (NumeratorDenominatorIdeals.numPowAddDenPowIdeal F m)) (pullback U (NumeratorDenominatorIdeals.numPowIdeal F m)) (pullback U (NumeratorDenominatorIdeals.numPowAddDenPowIdeal F m)) (m.num.D * m.den.D) :=
    ⟨hW, hWo, hne, hinv, hr, htors⟩
  have hWvar := (hM.var hW).1
  have hU0var : IsNormalVariety (normalizedBlowup U (NumeratorDenominatorIdeals.numPowAddDenPowIdeal F m)) := hv.openVar K _ _ hWvar hWo hne
  have hWm : F.IsBlowupModel (normalizedBlowup F.X I) := ⟨I, hleaf.1, rfl⟩
  have hWmvar := (hM.var hWm).1
  have hUvar : IsNormalVariety U := hv.openVar K _ _ hWmvar hleaf.2.1 hleaf.2.2.1
  have hUX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver U F.X := fun R hR => normalizedBlowup_liesOver R (hleaf.2.1.1 hR)
  have hZU : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup U (NumeratorDenominatorIdeals.numPowAddDenPowIdeal F m)) U := normalizedBlowup_liesOver
  have hZX : ∀ R₀ ∈ normalizedBlowup U (NumeratorDenominatorIdeals.numPowAddDenPowIdeal F m), ∃ Rx ∈ F.X, Dominates R₀ Rx := liesOver_trans hZU hUX
  have hZl : ∀ R₀ ∈ normalizedBlowup U (NumeratorDenominatorIdeals.numPowAddDenPowIdeal F m), IsLocalSubalgebra R₀ := fun R₀ h => (isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv hU0var h).1
  have hFpX : IsNormalVariety Fp.X := isNormalVariety_space hb hgr hM hk hnf hH hFp
  have hμm : ∀ Rt ∈ Fp.X, μ ∈ Rt := fun Rt h => coord_mem_of_mem_space hb hk hnf hH hFp h
  have hμ0 : μ ≠ 0 := coord_ne_zero hFp
  have hπp : ∀ Rt ∈ Fp.X, Fp.π Rt = pullToExtension (normalizedBlowup U (NumeratorDenominatorIdeals.numPowAddDenPowIdeal F m)) (pullback F.X F.π) Rt := hFp.2.2.2.1
  have htZ : ∀ Rt ∈ Fp.X, comapBase (K := K) Rt ∈ normalizedBlowup U (NumeratorDenominatorIdeals.numPowAddDenPowIdeal F m) := fun Rt h => by
    obtain ⟨-, -, -, -, -, -, h', -⟩ := exists_torsorChart_of_mem hb hk hnf hH hFp h; exact h'
  have hGeq : F'.G = Fp.G := ExtendedTorusGrading.torusGrading_eq_of_extends_of_transcendental hcube.2.2.2.2.2.1 hcube.2.2.2.2.2.2 hFp.2.2.2.2.2.1
    hFp.2.2.2.2.2.2.1 hcube.1 hcube.2.1
  have hP : ∀ R₀ ∈ normalizedBlowup U (NumeratorDenominatorIdeals.numPowAddDenPowIdeal F m), ∃ g, pullback F.X F.π R₀ = spanIn R₀ {g} := fun R₀ h => (hgood R₀ h).2
  obtain ⟨Rv, hRv⟩ := hVne
  have hCne : (cube U (pullback F.X F.π) 1 μ).Nonempty := by
    obtain ⟨R1, hR1, -⟩ := normalizedBlowup_liesOver Rv hRv.1
    obtain ⟨R2, hR2, -⟩ := normalizedBlowup_liesOver R1 hR1
    exact ⟨R2, hR2⟩
  obtain ⟨hCvar, hCinv, hCF', hF'X, hCU⟩ := cube_isNormalVariety_and_dominates hb hv hI hN hgr hM hcube hleaf hCne
  have hClc : ∀ Rc ∈ cube U (pullback F.X F.π) 1 μ, IsLocalSubalgebra Rc := fun Rc h => (isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv hCvar h).1
  obtain ⟨hC1var, -, hC1pr, hC1inv⟩ := hN.var hCvar hmm0.1
  obtain ⟨hVvar, -, hVpr, -⟩ := hN.var hC1var hmm.1
  obtain ⟨hJ1, hJ1i⟩ := isCoherentIdeal_of_isTorsorOf hb hI hk hnf hH hFp
  have hJ1m := fun R (hR : R ∈ Fp.X) => isMonomialIdealAt_of_isTorsorOf hb hv hk hnf hU0var hH hFp hP hR
  obtain ⟨hW1var, -, hW1pr, hW1inv⟩ := hN.var hFpX hJ1
  have hW1μ : ∀ R ∈ normalizedBlowup Fp.X (spanSingletonAddBoundary μ Fp.π), μ ∈ R := fun R hR => by
    obtain ⟨Rt, hRt, hd⟩ := normalizedBlowup_liesOver R hR; exact hd.1 (hμm Rt hRt)
  have hW1inv' := hW1inv Fp.G Fp.inv hJ1i
  have hπ1 := hI.pull_idl hFpX (NumeratorDenominatorIdeals.isOpenSubspace_self hv hW1var) normalizedBlowup_liesOver Fp.idl
  obtain ⟨hOo, hOinv'⟩ := hI.le_open (NumeratorDenominatorIdeals.isOpenSubspace_self hv hW1var) hπ1.1 (isCoherentIdeal_coordIdeal hb hW1μ hμ0)
  have hOinv : Fp.G.IsCoveredByHomogeneousCharts (boundaryLeSpanLocus Fp μ) := hOinv' Fp.G hW1inv' (hπ1.2.2 Fp.G Fp.inv hW1inv' Fp.πinv)
    (isInvariant_coordIdeal_of_mem_piece hb hW1μ hFp.2.2.2.2.2.2.1)
  have hUnitLocusLocalNormal : ∀ R' ∈ Slices.unitLocus F (normalizedBlowup (normalizedBlowup (cube U (pullback F.X F.π) 1 μ) mm0) mm) m μ, IsLocalSubalgebra R' ∧ IsNormal R' ∧
      ∃ R'c ∈ normalizedBlowup (cube U (pullback F.X F.π) 1 μ) mm0, Dominates R' R'c ∧
      ∃ Rc ∈ cube U (pullback F.X F.π) 1 μ, Dominates R'c Rc ∧ ∃ R₁ ∈ boundaryLeSpanLocus Fp μ, Dominates R' R₁ := by
    rintro R' ⟨hR'V, a, b, ha, hbb, hu⟩
    obtain ⟨hl, hn, -⟩ := isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv hVvar hR'V
    obtain ⟨R'c, hR'c, hd1⟩ := normalizedBlowup_liesOver R' hR'V
    obtain ⟨Rc, hRc, hd2⟩ := normalizedBlowup_liesOver R'c hR'c
    have hdc := dominates_trans hd1 hd2
    obtain ⟨Ru, hRu, hdu⟩ := hCU Rc hRc
    have hμR : μ ∈ R' := hdc.1 (CubeExtension.generator_mem_of_mem_cube hRc)
    obtain ⟨Rt, hRt, hdt⟩ := exists_dominated_mem_radiusTorsor_of_isUnitIn hb hv hI hN hgr hUvar hUX hgen hm0.1 hH hFp hl hn hμR hRu
      (dominates_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.dominates_comapBase hdc) hdu) ha hbb hu
    have hJsub : ∀ Rt' ∈ Fp.X, Dominates R' Rt' → spanSingletonAddBoundary μ Fp.π Rt' ⊆ spanIn R' {μ} := fun Rt' h h' =>
      spanSingletonAddBoundary_subset_spanIn_of_dominates_cube hv hI hUX hCU hZl hZX hFpX hπp hl h h' hRc (hClc Rc hRc) hdc
    have hJR : spanIn R' (spanSingletonAddBoundary μ Fp.π Rt) = spanIn R' {μ} := by
      apply Set.Subset.antisymm
      · exact spanIn_subset_of_subset_spanIn (hJsub Rt hRt hdt)
      · exact spanIn_subset_of_subset_spanIn (Set.singleton_subset_iff.2 (subset_spanIn (subset_spanIn (Or.inl (subset_spanIn rfl)))))
    obtain ⟨R₁, hR₁, hd3⟩ := hN.up hFpX hJ1 hRt hl hn hdt ⟨μ, hJR⟩
    refine ⟨hl, hn, R'c, hR'c, hd1, Rc, hRc, hd2, R₁, ⟨hR₁, ?_⟩, hd3⟩
    obtain ⟨t, ht⟩ := hW1pr R₁ hR₁
    obtain ⟨Rt₁, hRt₁, hdt₁⟩ := normalizedBlowup_liesOver R₁ hR₁
    have hμt : μ ∈ spanIn R₁ {t} := by
      rw [← ht]; exact subset_spanIn ⟨Rt₁, hRt₁, hdt₁, subset_spanIn (Or.inl (subset_spanIn rfl))⟩
    have hsub : pullback Fp.X (spanSingletonAddBoundary μ Fp.π) R₁ ⊆ spanIn R' {μ} := by
      refine (spanIn_mono_subalgebra hd3.1 _).trans (spanIn_subset_of_subset_spanIn ?_)
      rintro f ⟨Rt', hRt', hd', hf⟩
      exact hJsub Rt' hRt' (dominates_trans hd3 hd') hf
    have htμ : t ∈ spanIn R' {μ} := hsub (by rw [ht]; exact subset_spanIn rfl)
    obtain ⟨c, hc⟩ := mem_spanIn_singleton.1 hμt
    obtain ⟨c', hc'⟩ := mem_spanIn_singleton.1 htμ
    have hcc : (c : K') * c' = 1 := by
      have h1 : ((c : K') * c' - 1) * μ = 0 := by rw [sub_mul, one_mul, mul_assoc, hc', hc, sub_self]
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact sub_eq_zero.1 h2
      · exact absurd h2 hμ0
    have hcU : IsUnitIn R₁ c := by
      by_contra hcu
      have h1 : (c : K') ∈ nonUnitsIn R' := hd3.2 ⟨c.2, hcu⟩
      refine h1.2 ⟨hd3.1 c.2, left_ne_zero_of_mul_eq_one hcc, ?_⟩
      rw [← eq_inv_of_mul_eq_one_right hcc]; exact c'.2
    have htμ1 : t ∈ spanIn R₁ {μ} := mem_spanIn_singleton.2 ⟨⟨(c : K')⁻¹, hcU.2.2⟩, by
      show (c : K')⁻¹ * μ = t
      rw [← hc, ← mul_assoc, inv_mul_cancel₀ hcU.2.1, one_mul]⟩
    have hπJ : pullback Fp.X Fp.π R₁ ⊆ pullback Fp.X (spanSingletonAddBoundary μ Fp.π) R₁ :=
      NumeratorDenominatorIdeals.pullback_mono (fun R _ x hx => subset_spanIn (Or.inr hx)) R₁
    rw [ht] at hπJ
    exact hπJ.trans (spanIn_subset_of_subset_spanIn (Set.singleton_subset_iff.2 htμ1))
  obtain ⟨-, -, -, -, -, -, -, -, R₁v, hR₁v, -⟩ := hUnitLocusLocalNormal Rv hRv
  have hOvar : IsNormalVariety (boundaryLeSpanLocus Fp μ) := hv.openVar K' _ _ hW1var hOo ⟨R₁v, hR₁v⟩
  have hOO : IsOpenSubspace (boundaryLeSpanLocus Fp μ) (boundaryLeSpanLocus Fp μ) := NumeratorDenominatorIdeals.isOpenSubspace_self hv hOvar
  have hOC : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (boundaryLeSpanLocus Fp μ) (cube U (pullback F.X F.π) 1 μ) := fun R hR => by
    obtain ⟨hl, hn, -⟩ := isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv hOvar hR
    obtain ⟨Rt, hRt, hd⟩ := normalizedBlowup_liesOver R hR.1
    exact exists_mem_cube_dominates_of_pullback_subset_spanIn hb hv hI hN hgr hM hcube hleaf hZU hπp htZ hμm hl hn hRt hd hR.2
  have ha := hI.pull_idl hCvar hOO hOC hmm0.1
  have hCinv' : Fp.G.IsCoveredByHomogeneousCharts (cube U (pullback F.X F.π) 1 μ) := by rw [← hGeq]; exact hCinv
  have hmm0i : Fp.G.IsHomogeneousIdeal (cube U (pullback F.X F.π) 1 μ) mm0 := by rw [← hGeq]; exact hmm0.2.1
  have haInv := ha.2.2 Fp.G hCinv' hOinv hmm0i
  obtain ⟨-, hOavar, hOa1⟩ := normalizedBlowup_pullback_liesOver hb hv hI hN hN2 hCvar hOvar hmm0.1 hOC
  have haM : ∀ R ∈ boundaryLeSpanLocus Fp μ, IsMonomialIdealAt (pullback Fp.X Fp.π) (pullback (cube U (pullback F.X F.π) 1 μ) mm0) R := by
    intro R hR
    obtain ⟨hl, -, -⟩ := isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv hOvar hR
    obtain ⟨Rt, hRt, hdt⟩ := normalizedBlowup_liesOver R hR.1
    obtain ⟨Rc, hRc, hdc⟩ := hOC R hR
    obtain ⟨R₀, hR₀, hd₀⟩ := hCF' Rc hRc
    exact isMonomialIdealAt_pullback hI hCvar hRc hl hdc (hmm0.2.2 Rc hRc)
      (pullback_subset_spanIn_pullback hv hI F.var hZl hZX hFpX hπp hcube.2.2.2.1 hF'X hl hRt hdt (hClc Rc hRc) hR₀ hd₀ hdc)
  have hbI := hI.pull_idl hC1var (NumeratorDenominatorIdeals.isOpenSubspace_self hv hOavar) hOa1 hmm.1
  have hOainv : Fp.G.IsCoveredByHomogeneousCharts (normalizedBlowup (boundaryLeSpanLocus Fp μ) (pullback (cube U (pullback F.X F.π) 1 μ) mm0)) :=
    (hN.var hOvar ha.1).2.2.2 Fp.G hOinv haInv
  have hC1inv' : Fp.G.IsCoveredByHomogeneousCharts (normalizedBlowup (cube U (pullback F.X F.π) 1 μ) mm0) := by
    rw [← hGeq]; exact hC1inv F'.G hCinv hmm0.2.1
  have hmmi : Fp.G.IsHomogeneousIdeal (normalizedBlowup (cube U (pullback F.X F.π) 1 μ) mm0) mm := by rw [← hGeq]; exact hmm.2.1
  have hbInv := hbI.2.2 Fp.G hC1inv' hOainv hmmi
  have hbM : ∀ R ∈ normalizedBlowup (boundaryLeSpanLocus Fp μ) (pullback (cube U (pullback F.X F.π) 1 μ) mm0),
      IsMonomialIdealAt (pullback Fp.X Fp.π) (pullback (normalizedBlowup (cube U (pullback F.X F.π) 1 μ) mm0) mm) R := by
    intro R hR
    obtain ⟨hl, -, -⟩ := isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv hOavar hR
    obtain ⟨R₁, hR₁, hd1⟩ := normalizedBlowup_liesOver R hR
    obtain ⟨Rt, hRt, hdt⟩ := normalizedBlowup_liesOver R₁ hR₁.1
    obtain ⟨Rc₁, hRc₁, hdc⟩ := hOa1 R hR
    obtain ⟨Rc, hRc, hdcc⟩ := normalizedBlowup_liesOver Rc₁ hRc₁
    obtain ⟨R₀, hR₀, hd₀⟩ := hCF' Rc hRc
    exact isMonomialIdealAt_pullback hI hC1var hRc₁ hl hdc (hmm.2.2 Rc₁ hRc₁)
      (pullback_subset_spanIn_pullback hv hI F.var hZl hZX hFpX hπp hcube.2.2.2.1 hF'X hl hRt (dominates_trans hd1 hdt)
        (isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv hC1var hRc₁).1 hR₀ (dominates_trans hdcc hd₀) hdc)
  refine ⟨spanSingletonAddBoundary μ Fp.π, boundaryLeSpanLocus Fp μ, pullback (cube U (pullback F.X F.π) 1 μ) mm0,
    pullback (normalizedBlowup (cube U (pullback F.X F.π) 1 μ) mm0) mm, hJ1, hJ1i, hJ1m, hOo, hOinv, ⟨ha.1, haInv, haM⟩,
    ⟨hbI.1, hbInv, hbM⟩, ?_⟩
  intro R' hR'
  obtain ⟨hl, hn, R'c, hR'c, hd1, Rc, hRc, hd2, R₁, hR₁O, hd3⟩ := hUnitLocusLocalNormal R' hR'
  obtain ⟨Rc₁, hRc₁, hdc₁⟩ := hOC R₁ hR₁O
  have e1 : Rc₁ = Rc := hv.dom_eq hCvar hRc₁ hRc hl (dominates_trans hd3 hdc₁) (dominates_trans hd1 hd2)
  rw [e1] at hdc₁
  obtain ⟨g, hg⟩ := hC1pr R'c hR'c
  have hlR₁ : IsLocalSubalgebra R₁ := (isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv hOvar hR₁O).1
  have hlR'c : IsLocalSubalgebra R'c := (isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv hC1var hR'c).1
  have ha1 : spanIn R' (pullback (cube U (pullback F.X F.π) 1 μ) mm0 R₁) = spanIn R' {g} := by
    have h1 : spanIn R' (pullback (cube U (pullback F.X F.π) 1 μ) mm0 R₁) = spanIn R' (mm0 Rc) := by
      rw [hI.pull_at hCvar hRc hlR₁ hdc₁, spanIn_spanIn_of_le hd3.1]
    have h2 : spanIn R' (pullback (cube U (pullback F.X F.π) 1 μ) mm0 R'c) = spanIn R' (mm0 Rc) := by
      rw [hI.pull_at hCvar hRc hlR'c hd2, spanIn_spanIn_of_le hd1.1]
    have h3 : spanIn R' (pullback (cube U (pullback F.X F.π) 1 μ) mm0 R'c) = spanIn R' {g} := by
      rw [hg, spanIn_spanIn_of_le hd1.1]
    exact h1.trans (h2.symm.trans h3)
  obtain ⟨R₂, hR₂, hd4⟩ := hN.up hOvar ha.1 hR₁O hl hn hd3 ⟨g, ha1⟩
  obtain ⟨Rc₂, hRc₂, hdc₂⟩ := hOa1 R₂ hR₂
  have e2 : Rc₂ = R'c := hv.dom_eq hC1var hRc₂ hR'c hl (dominates_trans hd4 hdc₂) hd1
  rw [e2] at hdc₂
  obtain ⟨g', hg'⟩ := hVpr R' hR'.1
  have hlR₂ := (isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv hOavar hR₂).1
  have hb1 : spanIn R' (pullback (normalizedBlowup (cube U (pullback F.X F.π) 1 μ) mm0) mm R₂) = spanIn R' {g'} := by
    rw [hI.pull_at hC1var hR'c hlR₂ hdc₂, spanIn_spanIn_of_le hd4.1, ← hg', hI.pull_at hC1var hR'c hl hd1]
  obtain ⟨R₃, hR₃, hd5⟩ := hN.up hOavar hbI.1 hR₂ hl hn hd4 ⟨g', hb1⟩
  obtain ⟨-, -, hov⟩ := normalizedBlowup_pullback_liesOver hb hv hI hN hN2 hC1var hOavar hmm.1 hOa1
  obtain ⟨R₄, hR₄, hd6⟩ := hov R₃ hR₃
  have e3 : R₄ = R' := eq_of_dominates hv hVvar hR₄ hR'.1 hl (dominates_trans hd5 hd6)
  have e4 : R₃ = R' := le_antisymm hd5.1 (e3 ▸ hd6.1)
  rw [← e4]; exact hR₃

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
