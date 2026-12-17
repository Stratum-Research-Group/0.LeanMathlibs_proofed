import Foliation.AllRanks.Local.TowerCharts.TowerChartMonPlusUnits

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Algebra RuleLists GradedData CodimOne.CurvesInputs TowerCharts IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {S : StrictHenselianSetting k Ω E} {L : TowerChartList S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ}
  {D : Statement.RationalCharts.UniformizationData k Ω E} {mp : ℕ} {qx : Fin S.frame.valueRank → Fin S.frame.valueRank → ℤ} {nexp : Fin D.numBoundary → Fin S.frame.valueRank → ℤ}
  {rh : Fin (Fintype.card (TowerCoordIdx S)) → Fin S.frame.valueRank → ℤ} {je : Fin (Fintype.card (TowerCoordIdx S)) → ℕ}
  {e : (p : Fin (Fintype.card (TowerCoordIdx S))) → Fin (je p) → E}
  {P : (p : Fin (Fintype.card (TowerCoordIdx S))) → Polynomial (Algebra.adjoin k (Set.range (e p)))}

theorem towerChart_isUnitMulMonomial_of_mem_monomialsPlus (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hL : L.IsValid) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) (eps : S.chartScaledHenselization c M →ₐ[k] Ω) {s : E} (hmp : s ∈ L.monomialsPlus) (hA : MemRingOutsidePrime S s) :
    (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).IsUnitMulMonomial s := by
  obtain ⟨v, hv, hv0, hvi, b, hb⟩ := exists_unit_mul_monomial_of_mem_monomialsPlus hS hP hL hM hm hmp hA
  have hxR : ∀ i, S.chartMonomialCoord c i ∈ S.chartScaledHenselization c M := fun i => chartMonomialCoord_mem_towerRing hS hP.c1L7 hm.1 i
  refine ⟨⟨v, hv⟩, IsUnit.of_mul_eq_one (⟨v⁻¹, hvi⟩ : S.chartScaledHenselization c M) (Subtype.ext (mul_inv_cancel₀ hv0)), b, ?_⟩
  show s = v * ∏ j, ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.chartMonomialCoord c j) : S.chartScaledHenselization c M) : E) ^ b j
  rw [hb]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [coe_toSubalgebraOrZero (hxR j)]

theorem isHomog_of_mem_A {D : Statement.RationalCharts.UniformizationData k Ω E} (hD : SameTowerData S D) (hS : S.IsStandardRings) {a : E} (ha : a ∈ S.affineRing) :
    D.IsHomogeneous a :=
  ⟨a, by rw [hD.K_eq]; exact hS.affineRing_le ha, 0, by simp⟩

theorem towerChart_isAdmissibleQuotient_residueCoordLift (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hD : SameTowerData S D) (hL : L.IsValid) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) (eps : S.chartScaledHenselization c M →ₐ[k] Ω) (q : S.CoordIndex) :
    (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).IsAdmissibleQuotient (S.residueCoordLift q) := by
  obtain ⟨a, ha, b, hb, hq⟩ := hL.coordNumDen_spec.2 q
  have hA : MemRingOutsidePrime S a := hL.coordNumDen_spec.1 a ha
  have hB : MemRingOutsidePrime S b := hL.coordNumDen_spec.1 b hb
  obtain ⟨a', rfl, -⟩ := hA
  obtain ⟨b', rfl, hb'⟩ := hB
  have haD : (a' : E) ∈ D.A := by rw [hD.A_eq]; exact a'.2
  have hbD : (b' : E) ∈ D.A := by rw [hD.A_eq]; exact b'.2
  refine ⟨a', b', hq, isHomog_of_mem_A hD hS a'.2, ?_, hbD, ?_, ?_⟩
  · exact isIntegral_algebraMap (R := D.A) (A := E) (x := (⟨a', haD⟩ : D.A))
  · intro h0
    exact ev_ne_zero_of_not_mem_centrePrime hS b' hb' (by rw [h0]; exact StrictHenselianSetting.ev_zero_of_isStdRg hS)
  · exact towerChart_isUnitMulMonomial_of_mem_monomialsPlus hS hP hL hM hm eps (Or.inl (Or.inr hb)) ⟨b', rfl, hb'⟩

theorem boundaryMonomial_eq_prod_boundary_pow (hD : SameTowerData S D) (a : Fin S.dim → ℤ) (hr : S.numRoots ≤ S.dim) :
    boundaryMonomial S a = ∏ i : Fin D.numBoundary, D.n i ^ a ⟨i, lt_of_lt_of_le (lt_of_lt_of_eq i.2 hD.r'_eq) hr⟩ := by
  classical
  unfold boundaryMonomial
  rw [← Finset.prod_filter]
  refine Finset.prod_bij' (fun i hi => ⟨i, lt_of_lt_of_eq (Finset.mem_filter.1 hi).2 hD.r'_eq.symm⟩)
    (fun i _ => ⟨i, lt_of_lt_of_le (lt_of_lt_of_eq i.2 hD.r'_eq) hr⟩) (fun _ _ => Finset.mem_univ _)
    (fun i _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_lt_of_eq i.2 hD.r'_eq⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro i hi
  rw [hD.n_eq ⟨i, _⟩ i rfl]

theorem towerChart_isAdmissibleQuotient_n (hSG : IsGradedStandard S) (hP : HasSettingValuationFacts S) (hD : SameTowerData S D) (hL : L.IsValid) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) (eps : S.chartScaledHenselization c M →ₐ[k] Ω) (l : Fin S.dim) :
    (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).IsAdmissibleQuotient (S.regularParams l) := by
  have hS := hSG.toIsStandardRings
  obtain ⟨hAs, hint⟩ := hL.paramIntegralityFactor_spec l
  obtain ⟨s, hsl, hs⟩ := hAs
  obtain ⟨a, c0, hc0, hn⟩ := hSG.regularParams_homogeneous l
  have hsD : L.paramIntegralityFactor l ∈ D.A := by rw [hD.A_eq, ← hsl]; exact s.2
  have hs0 : L.paramIntegralityFactor l ≠ 0 := fun h0 =>
    ev_ne_zero_of_not_mem_centrePrime hS s hs (by rw [hsl, h0]; exact StrictHenselianSetting.ev_zero_of_isStdRg hS)
  refine ⟨L.paramIntegralityFactor l * S.regularParams l, L.paramIntegralityFactor l, by rw [mul_div_cancel_left₀ _ hs0], ?_, ?_, hsD, hs0, ?_⟩
  · refine ⟨L.paramIntegralityFactor l * c0, ?_, fun i => a ⟨i, lt_of_lt_of_le (lt_of_lt_of_eq i.2 hD.r'_eq) hS.numRoots_le⟩, ?_⟩
    · rw [hD.K_eq, ← hsl]; exact mul_mem (hS.affineRing_le s.2) hc0
    · rw [hn, boundaryMonomial_eq_prod_boundary_pow hD a hS.numRoots_le, mul_assoc]
  · have hA : D.A = S.affineRing := hD.A_eq
    rw [hA]
    exact hint
  · exact towerChart_isUnitMulMonomial_of_mem_monomialsPlus hS hP hL hM hm eps (Or.inr ⟨l, rfl⟩) ⟨s, hsl, hs⟩

theorem towerChart_quotientCondition (hSG : IsGradedStandard S) (hD : SameTowerData S D) (hL : L.IsValid) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) (eps : S.chartScaledHenselization c M →ₐ[k] Ω) (he : ∀ p i, ∃ q : S.CoordIndex, e p i = S.residueCoordLift q) :
    (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).QuotientCondition := by
  have hS := hSG.toIsStandardRings
  have hP : HasSettingValuationFacts S := hasSettingValuationFacts_of_toIsStandardRings hS
  refine ⟨fun j => towerChart_isAdmissibleQuotient_residueCoordLift hS hP hD hL hM hm eps (.inl j),
    fun j => towerChart_isAdmissibleQuotient_residueCoordLift hS hP hD hL hM hm eps (.inr (.inl j)), fun p _ i => ?_, fun p => ?_⟩
  · obtain ⟨q, hq⟩ := he p i
    show (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).IsAdmissibleQuotient (e p i)
    rw [hq]
    exact towerChart_isAdmissibleQuotient_residueCoordLift hS hP hD hL hM hm eps q
  · show (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).IsAdmissibleQuotient (towerCoordY S (towerCoordIdxOfFin S p))
    generalize towerCoordIdxOfFin S p = q
    rcases q with q | l
    · exact towerChart_isAdmissibleQuotient_residueCoordLift hS hP hD hL hM hm eps (.inr (.inr q))
    · have hlt : S.numRoots + (l : ℕ) < S.dim := by have := l.2; have := hS.numRoots_le; omega
      show (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).IsAdmissibleQuotient (boundaryNat S (S.numRoots + l))
      unfold boundaryNat
      rw [dif_pos hlt]
      exact towerChart_isAdmissibleQuotient_n hSG hP hD hL hM hm eps _

end Foliation.AllRanks.Local.TowerCharts
