import Foliation.Curves.Local.BoundedCase.GoodChartBoundedAlgebraicTop

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem exists_forall_mem_of_monotone_threshold {ι : Type*} (s : Finset ι) (P : ι → ℝ → Prop)
    (mono : ∀ i ρ ρ', ρ ≤ ρ' → P i ρ → P i ρ') (hex : ∀ i ∈ s, ∃ ρ, P i ρ) :
    ∃ ρ, ∀ i ∈ s, P i ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ρ1, h1⟩ := hex a (Finset.mem_insert_self a s)
    obtain ⟨ρ2, h2⟩ := ih (fun i hi => hex i (Finset.mem_insert_of_mem hi))
    refine ⟨max ρ1 ρ2, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact mono _ _ _ (le_max_left _ _) h1
    · exact mono _ _ _ (le_max_right _ _) (h2 i hi)

open Classical in

noncomputable def finsetAtTopRules (T : BlockTower Ω) (S : Finset Ω) : RequirementRules T :=
  ⟨fun j _ => if j = T.numBlocks then S else ∅, fun _ _ => ∅, fun _ _ => ∅, fun _ _ => ∅⟩

theorem finsetAtTopRules_isAdmissible {T : BlockTower Ω} (S : Finset Ω) (hS : (↑S : Set Ω) ⊆ normLeOneIn (T.stageField F T.numBlocks)) :
    (finsetAtTopRules T S).IsAdmissible F := by
  refine ⟨fun j => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    ?_, ?_, ?_, ?_⟩
  · intro j d
    simp only [finsetAtTopRules]
    split_ifs with hj
    · subst hj; exact hS
    · simp
  · intro j d e he; simp [finsetAtTopRules] at he
  · intro j d e he; simp [finsetAtTopRules] at he
  · intro j d; simp [finsetAtTopRules]

theorem finset_subset_of_finsetAtTopRules_meets {T : BlockTower Ω} {S : Finset Ω} {c : TowerChart F T} (h : (finsetAtTopRules T S).Meets c) :
    (↑S : Set Ω) ⊆ c.stageRing T.numBlocks := by
  have := (h T.numBlocks le_rfl).1
  simpa [finsetAtTopRules] using this

structure DenseCase (K : IntermediateField k Ω) (F : MonomialFrame K) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K))
    (T : BlockTower Ω) {n : ℕ} (z : Fin n → Ω) where
  rhoPattern : ℝ → Fin n → ℝ
  patternShift : ℝ
  thickThreshold : ℝ
  caseThreshold : ℝ
  topRequirements : Finset Ω
  requirements : BlockData Ω n → ℝ → RequirementRules T
  thickConclusion : BlockData Ω n → TowerChart F T → ℝ → Prop
  finalGamma : ℝ → BlockData Ω n → ℝ → ℝ
  rhoPattern_mem_divisibleValueGroup : ∀ M ∈ divisibleValueGroup K, ∀ i, rhoPattern M i ∈ divisibleValueGroup K
  sub_patternShift_le_rhoPattern : ∀ M i, M - patternShift ≤ rhoPattern M i
  topRequirements_subset_ol : (↑topRequirements : Set Ω) ⊆ normLeOneIn (algClosureInCompletion K)
  requirements_isAdmissible : ∀ zd γ, (requirements zd γ).IsAdmissible F
  requirements_gammaOnlyAtLevelZero : ∀ zd, GammaOnlyAtLevelZero (requirements zd)
  exists_chart_thickConclusion : ∀ M ∈ divisibleValueGroup K, thickThreshold < M → ∀ zd : BlockData Ω n, IsBlockData K (T.stageField F T.numBlocks) z zd → zd.radius = rhoPattern M →
    ∀ Q : ℝ → RequirementRules T, (∀ γ, (Q γ).IsAdmissible F) → GammaOnlyAtLevelZero Q →
      ∃ (c0 : TowerChart F T) (γT : ℝ), c0.IsTowerChart ∧ (Q γT).Meets c0 ∧ thickConclusion zd c0 γT
  finalGamma_mem_divisibleValueGroup : ∀ M zd c0 γT, thickConclusion zd c0 γT → finalGamma M zd γT ∈ divisibleValueGroup K
  isChart_snocWith : ∀ M ∈ divisibleValueGroup K, ∀ zd : BlockData Ω n, IsBlockData K (T.stageField F T.numBlocks) z zd → zd.radius = rhoPattern M →
    ∀ (c0 : TowerChart F T) (γT : ℝ), c0.IsTowerChart → (requirements zd γT).Meets c0 →
      (TowerChart.snocWith (z := z) c0 zd).IsTowerChart
  finalGamma_mem_lat_and_good : ∀ M ∈ divisibleValueGroup K, caseThreshold < M → ∀ zd : BlockData Ω n, IsBlockData K (T.stageField F T.numBlocks) z zd →
    zd.radius = rhoPattern M → ∀ (c : TowerChart F (T.snoc z)) (γT : ℝ), c.IsTowerChart → c.lastBlockData = zd →
    (requirements zd γT).Meets c.restrict → thickConclusion zd c.restrict γT → (↑topRequirements : Set Ω) ⊆ c.stageRing (T.snoc z).numBlocks →
    finalGamma M zd γT ∈ c.lattice ∧
      ∃ θ : Derivation k ((T.snoc z).stageField F (T.snoc z).numBlocks) ((T.snoc z).stageField F (T.snoc z).numBlocks),
        (∀ h : (T.snoc z).stageField F (T.snoc z).numBlocks, (θ h : Ω) = F.valuePow (-(finalGamma M zd γT)) * derivationToFun D (h : Ω)) ∧
        IsGoodLogDerivation c θ

theorem goodChartExists_of_denseCase (hstd : IsStandardFramedSetup K F) {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} (hR1 : TopRequirementReducesToFiniteSet K F)
    {T : BlockTower Ω} {n : ℕ} {z : Fin n → Ω} (hn : 0 < n) (hTw : IsMaxThickTowerWithDenseBlock K F T z (T.snoc z))
    (B : DenseCase K F D T z) : GoodChartExists K F D := by
  classical
  refine ⟨T, n, z, T.snoc z, hTw, ?_⟩
  intro Q hQ hg
  have htopF : (T.snoc z).stageField F (T.snoc z).numBlocks = algClosureInCompletion K := hTw.2.2.2.2.2.2
  let d0 : (T.snoc z).Index → Ω × ℝ := fun _ => (0, 0)
  let top : Finset Ω := (Q 0).required (T.snoc z).numBlocks d0 ∪ B.topRequirements
  have htopO : (↑top : Set Ω) ⊆ normLeOneIn (algClosureInCompletion K) := by
    have h1 := (hQ 0).2.1 (T.snoc z).numBlocks d0
    rw [htopF] at h1
    simp only [top, Finset.coe_union]
    exact Set.union_subset h1 B.topRequirements_subset_ol

  have hR := hR1 hstd T n z hn hTw
  obtain ⟨ρ0, hρ0⟩ := exists_forall_mem_of_monotone_threshold top
    (fun h ρ => ∀ zd : BlockData Ω n, IsBlockData K (T.stageField F T.numBlocks) z zd → (∀ l, ρ < zd.radius l) →
      h ∈ blockHenselization F (T.stageField F T.numBlocks) z zd ∧ ∃ S : Finset Ω, (↑S : Set Ω) ⊆ normLeOneIn (T.stageField F T.numBlocks) ∧
        ∀ c : TowerChart F (T.snoc z), c.IsTowerChart → c.lastBlockData = zd → (↑S : Set Ω) ⊆ c.stageRing T.numBlocks →
          h ∈ c.stageRing (T.snoc z).numBlocks)
    (fun h ρ ρ' hle hP zd hzd hlt => hP zd hzd (fun l => lt_of_le_of_lt hle (hlt l)))
    (fun h hh => hR h (htopO hh))

  obtain ⟨M, hM, hMgt⟩ := exists_mem_divisibleValueGroup_gt hstd.1.2.2 (max (ρ0 + B.patternShift) (max B.thickThreshold B.caseThreshold))
  have hM1 : ρ0 + B.patternShift < M := lt_of_le_of_lt (le_max_left _ _) hMgt
  have hM2 : B.thickThreshold < M := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hMgt
  have hM3 : B.caseThreshold < M := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hMgt

  choose a ha hav using fun l => exists_nu_sub_gt_of_maxThick hTw.1 (hTw.2.2.1 l) (B.rhoPattern M l)
  let zd : BlockData Ω n := ⟨a, B.rhoPattern M⟩
  have hzd : IsBlockData K (T.stageField F T.numBlocks) z zd := fun l => ⟨ha l, B.rhoPattern_mem_divisibleValueGroup M hM l, hav l⟩
  have hρ : ∀ l, ρ0 < zd.radius l := fun l => by
    have := B.sub_patternShift_le_rhoPattern M l
    show ρ0 < B.rhoPattern M l
    linarith

  have hS := fun h (hh : h ∈ top) => ((hρ0 h hh) zd hzd hρ).2
  choose Sf hSfO hSfm using hS
  let Sall : Finset Ω := top.attach.biUnion (fun h => Sf h.1 h.2)
  have hSallO : (↑Sall : Set Ω) ⊆ normLeOneIn (T.stageField F T.numBlocks) := by
    intro x hx
    simp only [Sall, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion] at hx
    obtain ⟨h, -, hx⟩ := hx
    exact hSfO h.1 h.2 hx

  let Qt : ℝ → RequirementRules T := fun γT =>
    ((B.requirements zd γT).union ((Q (B.finalGamma M zd γT)).restrictTo zd)).union (finsetAtTopRules T Sall)
  have hQt : ∀ γT, (Qt γT).IsAdmissible F := fun γT =>
    RequirementRules.union_isAdmissible (RequirementRules.union_isAdmissible (B.requirements_isAdmissible zd γT)
      (RequirementRules.restrictTo_isAdmissible _ (hQ _) zd)) (finsetAtTopRules_isAdmissible Sall hSallO)
  have hgt : GammaOnlyAtLevelZero Qt := by
    intro γ γ' j hj
    have ho := B.requirements_gammaOnlyAtLevelZero zd γ γ' j hj
    have hq := hg (B.finalGamma M zd γ) (B.finalGamma M zd γ') j hj
    have hq' := hg (B.finalGamma M zd γ) (B.finalGamma M zd γ') (T.numBlocks + 1) (by omega)
    simp only [Qt, RequirementRules.union, RequirementRules.restrictTo, ho.1, ho.2.1, ho.2.2.1, ho.2.2.2, hq.1,
      hq.2.1, hq.2.2.1, hq.2.2.2, hq'.2.1, hq'.2.2.1, hq'.2.2.2, true_and]
  obtain ⟨c0, γT, hc0, hmeet, hTC⟩ := B.exists_chart_thickConclusion M hM hM2 zd hzd rfl Qt hQt hgt
  have hmOwn : (B.requirements zd γT).Meets c0 :=
    RequirementRules.meets_union_left (RequirementRules.meets_union_left hmeet)
  have hmQ : ((Q (B.finalGamma M zd γT)).restrictTo zd).Meets c0 :=
    RequirementRules.meets_union_right (RequirementRules.meets_union_left hmeet)
  have hmS : (↑Sall : Set Ω) ⊆ c0.stageRing T.numBlocks := finset_subset_of_finsetAtTopRules_meets (RequirementRules.meets_union_right hmeet)

  let c : TowerChart F (T.snoc z) := TowerChart.snocWith (z := z) c0 zd
  have hcr : c.restrict = c0 := TowerChart.restrict_snocWith c0 zd
  have hcl : c.lastBlockData = zd := TowerChart.lastBlockData_snocWith c0 zd
  have hc : c.IsTowerChart := B.isChart_snocWith M hM zd hzd rfl c0 γT hc0 hmOwn
  have hSc : (↑Sall : Set Ω) ⊆ c.stageRing T.numBlocks := by rw [← c.restrict_R_of_le T.numBlocks le_rfl, hcr]; exact hmS
  have htopR : ∀ h ∈ top, h ∈ c.stageRing (T.snoc z).numBlocks := by
    intro h hh
    refine hSfm h hh c hc hcl (fun x hx => hSc ?_)
    simp only [Sall, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion]
    exact ⟨⟨h, hh⟩, Finset.mem_attach _ _, hx⟩
  obtain ⟨hγL, θ, hθ, hgood⟩ := B.finalGamma_mem_lat_and_good M hM hM3 zd hzd rfl c γT hc hcl (by rw [hcr]; exact hmOwn)
    (by rw [hcr]; exact hTC) (fun x hx => htopR x (Finset.mem_union_right _ hx))
  refine ⟨c, hc, B.finalGamma M zd γT, B.finalGamma_mem_divisibleValueGroup M zd c0 γT hTC, hγL, ?_, θ, hθ, hgood⟩
  apply RequirementRules.meets_of_restrictTo
  · rw [hcl, hcr]; exact hmQ
  · have e1 : (Q (B.finalGamma M zd γT)).required (T.numBlocks + 1) c.dataPairs = (Q 0).required (T.snoc z).numBlocks d0 :=
      req_top_eq_of_gammaOnlyAtLevelZero Q hQ hg (by simp) _ _ _
    rw [e1]
    intro x hx
    exact htopR x (Finset.mem_union_left _ hx)

end Foliation.Curves.Local.BoundedCase
