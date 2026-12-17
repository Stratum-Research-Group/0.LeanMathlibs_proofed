import Foliation.Curves.GaloisCharts.NormalModelChartsValuation

namespace Foliation.Curves.GaloisCharts

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels GlobalStep

universe u

variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem isUnitIn_of_mul_right {E : Subalgebra k K} {x y : K} (h : IsUnitIn E (x * y)) (hx : x ∈ E) (hy : y ∈ E) :
    IsUnitIn E y :=
  Localizations.IsUnitIn.of_mul_left (by rwa [mul_comm] at h) hy hx

theorem exists_piece_around_localRing (D : Derivation k K K) (hD : D ≠ 0) {sX sW : ℕ} (AX : Fin sX → Subalgebra k K)
    (AW : Fin sW → Subalgebra k K) (m : ℕ) (hS : IsPartialResolutionSetup k D AW AX m) (j : Fin sW) (R : Subalgebra k K)
    (hR : R ∈ spec (AW j)) :
    ∃ f ∈ AW j, IsUnitIn R f ∧ ∃ G l : K, IsDeltaEquationPiece k D AW AX m (awaySubalgebra k (AW j) f) G l := by
  classical
  obtain ⟨hXc, hXs, hWc, hWn, hdom, -, hq, -⟩ := hS
  have hbase := subalgebraSpectrumProperties k
  have hXv : IsNormalVariety (spaceOfAffineCharts AX) := isVariety_spaceOfAffineCharts hXc hXs
  obtain ⟨-, hIdl, hlcIff, hcharts⟩ := singularLocusClosedByIdeal k K D hD sX AX hXc hXs
  have hB : IsAffineChart (AW j) := isChart_of_isNormalModel hWc.1 hWn j
  have hBn : IsNoetherianRing (AW j) := (hbase.chart hB).1
  have hRm : IsLocalRingOfModel k AW R := (isLocalRingOfModel_iff_mem_spec AW R).2 ⟨j, hR⟩

  obtain ⟨OX0, hOX0, hd0⟩ := hdom R hRm
  have hd0' : Dominates R OX0 := ringDominates_iff_dominates.1 hd0
  obtain ⟨C, hC, hOX0C, hCX, l, hl⟩ := hcharts OX0 hOX0
  obtain ⟨f0, hf0B, hf0R, hCf0⟩ :=
    AwaySubalgebras.exists_le_away_of_fg hR hC.1 ((Localizations.le_of_mem_spec hOX0C).trans hd0'.1)
  have hf00 : f0 ≠ 0 := hf0R.2.1

  obtain ⟨S, -, hSC, ⟨s0, hs0S, hs00⟩, hSgen⟩ := hIdl C hC hCX
  obtain ⟨n, hn⟩ := (AwaySubalgebras.mem_away_iff hf0B hf00).1 (hCf0 (hSC hs0S))

  obtain ⟨g, hg⟩ := hq.2 R hRm
  obtain ⟨a, ha, b, hb, hb0, hgab⟩ := (hWc.1.2 j).2 g
  have ha0 : a ≠ 0 := by rintro rfl; exact hg.1 (by rw [hgab, zero_div])
  obtain ⟨P, hP, rfl⟩ := id hR
  have := hP
  let t : AW j := ⟨a * b * (f0 ^ n * s0), (AW j).mul_mem ((AW j).mul_mem ha hb) hn⟩
  have ht0 : (t : K) ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha0 hb0) (mul_ne_zero (pow_ne_zero _ hf00) hs00)

  have hMfin : (Ideal.span {t}).minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (AW j) (Ideal.span {t})
  set M' : Set (Ideal (AW j)) := {Q | Q ∈ (Ideal.span {t}).minimalPrimes ∧ ¬ Q ≤ P} with hM'
  have hM'fin : M'.Finite := hMfin.subset (fun Q hQ => hQ.1)
  have hx : ∀ Q ∈ M', ∃ x ∈ Q, x ∉ P := fun Q hQ => Set.not_subset.1 hQ.2
  choose! x hxQ hxP using hx
  set F := hM'fin.toFinset with hF
  let rest : AW j := ∏ Q ∈ F, x Q
  let fB : AW j := ⟨f0, hf0B⟩ * rest
  have hrestP : rest ∉ P := by
    intro h
    obtain ⟨Q, hQ, hxQ'⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    exact hxP Q (hM'fin.mem_toFinset.1 hQ) hxQ'
  have hfBP : fB ∉ P := by
    intro h
    rcases hP.mem_or_mem h with h1 | h1
    · exact AwaySubalgebras.not_isUnitIn_localizationAt_of_mem hP h1 hf0R
    · exact hrestP h1
  have hfB_mem : ∀ Q ∈ M', fB ∈ Q := by
    intro Q hQ
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem x (hM'fin.mem_toFinset.2 hQ)
    show (⟨f0, hf0B⟩ : AW j) * (∏ Q ∈ F, x Q) ∈ Q
    rw [hc]; exact Q.mul_mem_left _ (Q.mul_mem_right _ (hxQ Q hQ))
  have hfB : (fB : K) ∈ AW j := fB.2
  have hfR : IsUnitIn (localizationAt (AW j) P) (fB : K) := Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.isUnitIn_localizationAt hfBP
  have hf0' : (fB : K) ≠ 0 := hfR.2.1
  obtain ⟨hA'ch, hA'spec⟩ := hbase.away_chart hB hfB hf0'

  have hpt : ∀ O, IsLocalRingOfPiece k (awaySubalgebra k (AW j) (fB : K)) O →
      O ∈ spec (AW j) ∧ IsUnitIn O (fB : K) ∧ C ≤ O := by
    intro O hO
    rw [isLocalRingOfPiece_iff_mem_spec', awaySubalgebra_eq_away, hA'spec] at hO
    obtain ⟨hOB, hOf⟩ := hO
    have hBO := Localizations.le_of_mem_spec hOB
    have hOf0 : IsUnitIn O f0 :=
      Localizations.IsUnitIn.of_mul_left (x := f0) (y := (rest : K)) hOf (hBO hf0B) (hBO rest.2)
    have : O ∈ spec (away (AW j) f0) := AwaySubalgebras.mem_spec_away_of_isUnitIn hf0B hf00 hOB hOf0
    exact ⟨hOB, hOf, hCf0.trans (Localizations.le_of_mem_spec this)⟩

  have hsepX : ∀ {S' R1 R2 : Subalgebra k K}, IsLocalSubalgebra S' → R1 ∈ spaceOfAffineCharts AX → R2 ∈ spaceOfAffineCharts AX →
      Dominates S' R1 → Dominates S' R2 → R1 = R2 := by
    intro S' R1 R2 hSl h1 h2 d1 d2
    obtain ⟨O, hO, hOS⟩ := hbase.val_ex hSl
    exact hXv.2 R1 h1 R2 h2 O hO (Localizations.dominates_trans hOS d1) (Localizations.dominates_trans hOS d2)
  have hunder : ∀ {S' OX : Subalgebra k K}, IsLocalSubalgebra S' → C ≤ S' → OX ∈ spaceOfAffineCharts AX → Dominates S' OX →
      OX ∈ spec C := by
    intro S' OX hSl hCS hOX hd
    obtain ⟨R1, ⟨hR1C, hd1⟩, -⟩ := hbase.centre hSl hCS
    have := hsepX hSl (hCX hR1C) hOX hd1 hd
    exact this ▸ hR1C
  have hl0 : l ≠ 0 := by
    rintro rfl
    obtain ⟨c, -, hc⟩ := (hl ⊤ (hbase.top hC.2.1)).2 1 (fun _ _ => Algebra.mem_top)
    simp at hc
  refine ⟨fB, hfB, hfR, g, l, ?_, ?_, ?_, ?_, ?_, hl0, ?_⟩
  · rw [awaySubalgebra_eq_away]; exact hA'ch.1
  · rw [awaySubalgebra_eq_away]; exact hA'ch.2.1
  · rw [awaySubalgebra_eq_away]; exact (hbase.chart hA'ch).2.2.1
  · intro O hO
    exact (isLocalRingOfModel_iff_mem_spec AW O).2 ⟨j, (hpt O hO).1⟩
  · intro O hO
    obtain ⟨hOB, hOf, hCO⟩ := hpt O hO
    refine ⟨hg.1, fun E hE hOE ν hν OX hOX hνOX => ?_⟩
    obtain ⟨j', hEj'⟩ := (isLocalRingOfModel_iff_mem_spec AW E).1 hE.1
    have hEl : IsLocalSubalgebra E := (hbase.spec_iff.1 hEj').1
    have hOE' : O ≤ E := hOE
    have hBE : AW j ≤ E := (Localizations.le_of_mem_spec hOB).trans hOE'
    obtain ⟨R', ⟨hR'B, hdR'⟩, -⟩ := hbase.centre hEl hBE
    have hval := GlobalStep.mem_or_inv_mem_of_isNormalizedValuationOf hν
    have hER' : E = R' := hWc.2.1 (valuationSubringOfSubalgebra E hval) (fun c => E.algebraMap_mem c) E R' hE.1
      ((isLocalRingOfModel_iff_mem_spec AW R').2 ⟨j, hR'B⟩) ⟨fun _ h => h, fun _ _ => Iff.rfl⟩
      (ringDominates_iff_dominates.2 hdR')
    obtain ⟨p', hp', rfl⟩ := hR'B
    subst hER'
    by_cases hle : p' ≤ P
    · exact hg.2 _ hE (fun z hz => localizationAt_le_localizationAt_of_le hle hz) ν hν OX hOX hνOX
    · have hfE : IsUnitIn (localizationAt (AW j) p') (fB : K) := Localizations.IsUnitIn.mono hOE' hOf
      have htp : t ∉ p' := by
        intro htp
        have hmin := mem_minimalPrimes_span_of_normalisedVal hp' hν ht0 htp
        exact AwaySubalgebras.not_isUnitIn_localizationAt_of_mem hp' (hfB_mem p' ⟨hmin, hle⟩) hfE
      have htu : IsUnitIn (localizationAt (AW j) p') (t : K) := Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.isUnitIn_localizationAt htp
      have hab : IsUnitIn (localizationAt (AW j) p') (a * b) :=
        Localizations.IsUnitIn.of_mul_left htu (hBE ((AW j).mul_mem ha hb)) (hBE hn)
      have hc0 : IsUnitIn (localizationAt (AW j) p') (f0 ^ n * s0) :=
        isUnitIn_of_mul_right htu (hBE ((AW j).mul_mem ha hb)) (hBE hn)
      have hau : IsUnitIn (localizationAt (AW j) p') a := Localizations.IsUnitIn.of_mul_left hab (hBE ha) (hBE hb)
      have hbu : IsUnitIn (localizationAt (AW j) p') b := isUnitIn_of_mul_right hab (hBE ha) (hBE hb)
      have hf0u : IsUnitIn (localizationAt (AW j) p') f0 :=
        Localizations.IsUnitIn.of_mul_left (x := f0) (y := (rest : K)) hfE (hBE hf0B) (hBE rest.2)
      have hgu : IsUnitIn (localizationAt (AW j) p') g := by
        rw [hgab, div_eq_mul_inv]; exact Localizations.IsUnitIn.mul hau (Localizations.IsUnitIn.inv hbu)
      have hs0u : IsUnitIn (localizationAt (AW j) p') s0 := by
        have e : s0 = (f0 ^ n)⁻¹ * (f0 ^ n * s0) := by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hf00), one_mul]
        rw [e]; exact Localizations.IsUnitIn.mul (Localizations.IsUnitIn.inv (AwaySubalgebras.isUnitIn_pow hf0u n)) hc0
      have hνg : ν g = 0 := val_eq_zero_of_isUnitIn hν hgu
      have hνs0 : ν s0 = 0 := val_eq_zero_of_isUnitIn hν hs0u

      have hOXC : OX ∈ spec C := hunder hEl (hCO.trans hOE') hOX (dominates_of_valuationDominates hν hνOX)
      have hs0OX : s0 ∈ OX := Localizations.le_of_mem_spec hOXC (hSC hs0S)
      have hinv : s0⁻¹ ∈ OX := by
        have h2 := (hνOX s0 hs0OX).2
        rw [hνs0] at h2
        have hnn : ¬ IsNonunitIn (OX : Set K) s0 := fun h => (lt_irrefl (0 : WithTop ℤ)) (h2.2 h)
        by_contra hc
        exact hnn (Or.inr hc)
      have h1 : (1 : K) ∈ nonGoodLocusIdeal D (spaceOfAffineCharts AX) OX := by
        rw [hSgen OX hOXC]
        have := AwaySubalgebras.mul_mem_submodule hinv (Submodule.subset_span hs0S : s0 ∈ Submodule.span OX S)
        rwa [inv_mul_cancel₀ hs00] at this
      have hlc : InLogCanonicalLocus k D OX := by
        by_contra h
        exact (hlcIff OX hOX).1 h h1
      exact ⟨fun _ => hνg, fun h => absurd hlc h⟩
  · intro O hO OX hOX hdOX
    obtain ⟨hOB, -, hCO⟩ := hpt O hO
    have hOl : IsLocalSubalgebra O := (hbase.spec_iff.1 hOB).1
    exact hl OX (hunder hOl hCO hOX (ringDominates_iff_dominates.1 hdOX))

end Foliation.Curves.GaloisCharts
