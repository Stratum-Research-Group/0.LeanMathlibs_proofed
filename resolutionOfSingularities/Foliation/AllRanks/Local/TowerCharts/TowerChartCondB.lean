import Foliation.AllRanks.Local.TowerCharts.TowerChartLowerCoords

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations RuleLists GradedData TowerCharts Polynomial

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {S : StrictHenselianSetting k Ω E} {L : TowerChartList S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ}
  {D : Statement.RationalCharts.UniformizationData k Ω E}

theorem exists_coordinateConditionAt (hSG : IsGradedStandard S) (hD : SameTowerData S D) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) (hDn : DnIsLeadCoeff S L c) (eps : S.chartScaledHenselization c M →ₐ[k] Ω) (mp : ℕ)
    (qx : Fin S.frame.valueRank → Fin S.frame.valueRank → ℤ) (nexp : Fin D.numBoundary → Fin S.frame.valueRank → ℤ) (p : Fin (Fintype.card (TowerCoordIdx S))) :
    ∃ (rhp : Fin S.frame.valueRank → ℤ) (Pp : Polynomial (Algebra.adjoin k (Set.range (lowerTowerLift S p)))),
      ∀ (rh : Fin (Fintype.card (TowerCoordIdx S)) → Fin S.frame.valueRank → ℤ)
        (P : (p' : Fin (Fintype.card (TowerCoordIdx S))) → Polynomial (Algebra.adjoin k (Set.range (lowerTowerLift S p')))),
        rh p = rhp → P p = Pp →
        (towerChartOfRationalType S D c M eps mp qx nexp rh (numLowerTowerLifts S) (lowerTowerLift S) P).CoordinateConditionAt p ∧
        ∀ q : S.extendedTower.Index, towerCoordIdxOfFin S p = .inl q →
          ∀ a' : E, a' ∈ ((P p).map (algebraMap (Algebra.adjoin k (Set.range (lowerTowerLift S p))) E)).roots →
            ∃ b : Ω, b ∈ conjugates (S.lowerTowerField q.1.val) (c.center q) ∧ a' = S.residueEvalInv b := by
  have hS : S.IsStandardRings := hSG.toIsStandardRings
  have hP : HasSettingValuationFacts S := hasSettingValuationFacts_of_toIsStandardRings hS
  have hc : c.IsTowerChart := hm.1
  have h1 := hP.b2L1
  rcases hq : towerCoordIdxOfFin S p with q | l
  ·
    obtain ⟨n, hn⟩ := exists_eq_sum_zsmul_gam_of_mem_Lat c.toBaseChart (hc.radius_mem_lattice q)
    obtain ⟨Q, hQ, hQa, hQlc⟩ := hDn q
    refine ⟨n, Q.map (adjoinLowerTowerSetEquiv hS h1 hq).toRingHom, fun rh P hrh hPp => ⟨?_, ?_⟩⟩
    · have hj : q.1.val ≤ S.extendedTower.numBlocks := q.1.isLt.le
      have hu : (((towerChartOfRationalType S D c M eps mp qx nexp rh (numLowerTowerLifts S) (lowerTowerLift S) P).u p :
          S.chartScaledHenselization c M) : E) = S.residueEvalInv (c.normalizedCoord q) := by
        show ((toSubalgebraOrZero (S.chartScaledHenselization c M) (towerCoordU S c M (towerCoordIdxOfFin S p)) : S.chartScaledHenselization c M) : E) = _
        rw [hq]
        exact coe_toSubalgebraOrZero (up_u_mem_towerRing hS hP.c1L7 hc q)
      have hy : (towerChartOfRationalType S D c M eps mp qx nexp rh (numLowerTowerLifts S) (lowerTowerLift S) P).y p = S.towerCoordLift q := by
        show towerCoordY S (towerCoordIdxOfFin S p) = _
        rw [hq]; rfl
      have ha : (towerChartOfRationalType S D c M eps mp qx nexp rh (numLowerTowerLifts S) (lowerTowerLift S) P).center p = S.residueEvalInv (c.center q) := by
        show towerCoordCentre S c (towerCoordIdxOfFin S p) = _
        rw [hq]; rfl
      have hx : (towerChartOfRationalType S D c M eps mp qx nexp rh (numLowerTowerLifts S) (lowerTowerLift S) P).laurentMonomial
          ((towerChartOfRationalType S D c M eps mp qx nexp rh (numLowerTowerLifts S) (lowerTowerLift S) P).radiusExponent p) = S.liftedMonomial (c.radius q) := by
        show (towerChartOfRationalType S D c M eps mp qx nexp rh (numLowerTowerLifts S) (lowerTowerLift S) P).laurentMonomial (rh p) = _
        rw [hrh]; exact laurentMonomial_eq_X_of_eq_sum hS hP hc n hn
      have haK : c.center q ∈ algClosureInCompletion S.residueField := Foliation.Curves.LocalToGlobal.StrictHenselianSetting.center_mem_algClosureInCompletion_of_isTowerChart_of_isStandardRings hS h1 hc q
      have hyK : S.towerCoordLift q ∈ D.K := by rw [hD.K_eq]; exact residueCoordLift_mem_K hS (.inr (.inr q))
      have hPp' : (towerChartOfRationalType S D c M eps mp qx nexp rh (numLowerTowerLifts S) (lowerTowerLift S) P).centerPoly p =
          Q.map (adjoinLowerTowerSetEquiv hS h1 hq).toRingHom := hPp
      unfold Statement.RationalCharts.RationalChart.CoordinateConditionAt
      refine ⟨?_, ?_, ?_⟩
      · rw [hu, hx, hy, ha]; exact up_u_mul_X_eq_ly_sub_up_a hS hP hc q
      · rw [hy]; exact ⟨S.towerCoordLift q, hyK, 0, by simp⟩
      · by_cases ha0 : S.residueEvalInv (c.center q) = 0
        · left; rw [ha]; exact ha0
        right
        have hDnK : L.towerDenominator q (c.center q) ∈ algClosureInCompletion S.residueField := by
          rw [← hQlc]; exact (up_mem_adjoin_image hS h1 (lowerTowerSet_subset_Ka hS h1 q) _ Q.leadingCoeff.2).1
        refine ⟨by rw [hy]; exact hyK, fun i => ?_, algebraicIndependent_lowerTowerLift hS h1 p, ?_, ?_, ?_, ?_, ?_⟩
        · show S.residueCoordLift _ ∈ D.K
          rw [hD.K_eq]; exact residueCoordLift_mem_K hS _
        · rw [hPp']
          have := (MulEquiv.irreducible_iff (Polynomial.mapEquiv (adjoinLowerTowerSetEquiv hS h1 hq)).toMulEquiv (x := Q)).2 hQ
          exact this
        · have h := aeval_map_up hS h1 (lowerTowerSet_subset_Ka hS h1 q) (T := Algebra.adjoin k (Set.range (lowerTowerLift S p)))
            (adjoinLowerTowerSetEquiv hS h1 hq).toRingHom (fun z => rfl) Q haK
          rw [hQa, CodimOne.CurvesInputs.up_zero_of_coefficientFieldLifts_of_isStdRg h1 hS] at h
          rw [ha, hPp']; exact h
        · intro a' ha'
          rw [hPp'] at ha'
          obtain ⟨hconj, hup, hβK⟩ := exists_up_conj_eq_root_map hS h1 hq Q hQ hQa ha'
          rw [← hup]
          exact memLocalizationAwayXPrime_up_of_mem_rx hS hP hc hj hβK ((hm.2.2.2.2.1 q).2 _ hconj)
        · have hinjE : Function.Injective (algebraMap (Algebra.adjoin k (Set.range (lowerTowerLift S p))) E) :=
            fun x y h => Subtype.ext h
          have hlc : ((Q.map (adjoinLowerTowerSetEquiv hS h1 hq).toRingHom).map
              (algebraMap (Algebra.adjoin k (Set.range (lowerTowerLift S p))) E)).leadingCoeff = S.residueEvalInv (L.towerDenominator q (c.center q)) := by
            rw [Polynomial.leadingCoeff_map_of_injective hinjE,
              Polynomial.leadingCoeff_map_of_injective (f := (adjoinLowerTowerSetEquiv hS h1 hq).toRingHom) (adjoinLowerTowerSetEquiv hS h1 hq).injective,
              ← hQlc]
            rfl
          have hU : (towerChartOfRationalType S D c M eps mp qx nexp rh (numLowerTowerLifts S) (lowerTowerLift S) P).IsUnitMulLaurentMonomial
              (S.residueEvalInv (L.towerDenominator q (c.center q))) := isUnitMulLaurentMonomial_up_of_monoUnit hS hP hc hj hDnK (hm.2.2.2.2.1 q).1
          rw [← hlc] at hU
          rw [hPp']; exact hU
        · intro a' ha' a'' ha'' hne
          rw [hPp'] at ha' ha''
          obtain ⟨hconj', hup', hβK'⟩ := exists_up_conj_eq_root_map hS h1 hq Q hQ hQa ha'
          obtain ⟨hconj'', hup'', hβK''⟩ := exists_up_conj_eq_root_map hS h1 hq Q hQ hQa ha''
          have hβne : S.residueEval a' ≠ S.residueEval a'' := fun h => hne (by rw [← hup', ← hup'', h])
          obtain ⟨hmu, hEp⟩ := hm.2.2.2.2.2.1 q _ hconj' _ hconj'' hβne
          have hsub : a' - a'' = S.residueEvalInv (S.residueEval a' - S.residueEval a'') := by
            rw [CodimOne.CurvesInputs.up_sub_of_coefficientFieldLifts_of_isStdRg h1 hS hβK' hβK'', hup', hup'']
          rw [hsub, hx]
          exact ⟨isUnitMulLaurentMonomial_up_of_monoUnit hS hP hc hj (sub_mem hβK' hβK'') hmu,
            up_div_X_mem_or_X_div_up_mem hS hP hc hj (sub_mem hβK' hβK'') hmu (hc.radius_mem_lattice q) hEp⟩
    · intro q' hq' a' ha'
      cases hq'
      rw [hPp] at ha'
      obtain ⟨hconj, hup, -⟩ := exists_up_conj_eq_root_map hS h1 hq Q hQ hQa ha'
      exact ⟨_, hconj, hup.symm⟩
  ·
    have hlt : S.numRoots + (l : ℕ) < S.dim := by have := l.2; have := hS.numRoots_le; omega
    obtain ⟨n, hn⟩ := exists_eq_sum_zsmul_gam_of_mem_Lat c.toBaseChart (mem_divisibleValueGroup_and_Lat_of_meetsTowerChartRules hm hM ⟨S.numRoots + l, hlt⟩).2
    refine ⟨n, 0, fun rh P hrh _ => ⟨?_, fun q' hq' => by cases hq'⟩⟩
    have hom : scaledBoundaryNat S M (S.numRoots + l) = S.scaledParam M ⟨S.numRoots + l, hlt⟩ := by unfold scaledBoundaryNat; rw [dif_pos hlt]
    have hu : (((towerChartOfRationalType S D c M eps mp qx nexp rh (numLowerTowerLifts S) (lowerTowerLift S) P).u p :
        S.chartScaledHenselization c M) : E) = S.scaledParam M ⟨S.numRoots + l, hlt⟩ := by
      show ((toSubalgebraOrZero (S.chartScaledHenselization c M) (towerCoordU S c M (towerCoordIdxOfFin S p)) : S.chartScaledHenselization c M) : E) = _
      rw [hq]
      show ((toSubalgebraOrZero (S.chartScaledHenselization c M) (scaledBoundaryNat S M (S.numRoots + l)) : S.chartScaledHenselization c M) : E) = _
      rw [hom]
      exact coe_toSubalgebraOrZero (CodimOne.CurvesInputs.omega_mem_R c M _)
    have hy : (towerChartOfRationalType S D c M eps mp qx nexp rh (numLowerTowerLifts S) (lowerTowerLift S) P).y p = S.regularParams ⟨S.numRoots + l, hlt⟩ := by
      show towerCoordY S (towerCoordIdxOfFin S p) = _
      rw [hq]
      show boundaryNat S (S.numRoots + l) = _
      unfold boundaryNat; rw [dif_pos hlt]
    have ha : (towerChartOfRationalType S D c M eps mp qx nexp rh (numLowerTowerLifts S) (lowerTowerLift S) P).center p = 0 := by
      show towerCoordCentre S c (towerCoordIdxOfFin S p) = _
      rw [hq]; rfl
    have hx : (towerChartOfRationalType S D c M eps mp qx nexp rh (numLowerTowerLifts S) (lowerTowerLift S) P).laurentMonomial
        ((towerChartOfRationalType S D c M eps mp qx nexp rh (numLowerTowerLifts S) (lowerTowerLift S) P).radiusExponent p) = S.liftedMonomial (M ⟨S.numRoots + l, hlt⟩) := by
      show (towerChartOfRationalType S D c M eps mp qx nexp rh (numLowerTowerLifts S) (lowerTowerLift S) P).laurentMonomial (rh p) = _
      rw [hrh]; exact laurentMonomial_eq_X_of_eq_sum hS hP hc n hn
    unfold Statement.RationalCharts.RationalChart.CoordinateConditionAt
    refine ⟨?_, ?_, Or.inl ha⟩
    · rw [hu, hx, hy, ha, sub_zero]
      unfold scaledParam
      exact div_mul_cancel₀ _ (RuleLists.X_ne_zero_of_mem_divisibleValueGroup hS h1 (hM _))
    · rw [hy]
      obtain ⟨a, c0, hc0, hn'⟩ := hSG.regularParams_homogeneous ⟨S.numRoots + l, hlt⟩
      exact ⟨c0, by rw [hD.K_eq]; exact hc0, fun i => a ⟨i, lt_of_lt_of_le (lt_of_lt_of_eq i.2 hD.r'_eq) hS.numRoots_le⟩,
        by rw [hn', boundaryMonomial_eq_prod_boundary_pow hD a hS.numRoots_le]⟩

theorem towerChartCondBExists : TowerChartCondBExists (k := k) (Ω := Ω) (E := E) := by
  intro S hSG D hD L _ _ Cq _ c M hM hm hDn mp _ _
  have key := fun p => exists_coordinateConditionAt hSG hD hM hm hDn (evAlgHom hSG.toIsStandardRings (towerRing_le_Osh hSG.toIsStandardRings (hasSettingValuationFacts_of_toIsStandardRings hSG.toIsStandardRings) hM hm)) mp
    (scaledGamCoeff S c mp) (expLatticeCoeff S c M D.numBoundary) p
  choose rhf Pf hf using key
  refine ⟨rhf, numLowerTowerLifts S, lowerTowerLift S, Pf, fun p i => ⟨_, rfl⟩, fun p => (hf p rhf Pf rfl rfl).1, ?_⟩
  intro p q hq _ a' ha'
  exact (hf p rhf Pf rfl rfl).2 q hq a' ha'

end Foliation.AllRanks.Local.TowerCharts
