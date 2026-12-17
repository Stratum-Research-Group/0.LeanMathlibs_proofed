import Foliation.Curves.Local.NormalModule.InfiniteBreadthBlockStatementsHold
import Foliation.Curves.Local.BoundedCase.InputStatementProofs
import Foliation.Curves.Local.BoundedCase.GoodChartUnbounded
import Foliation.AllRanks.Local.Recentring.CentreSeparatingConjugates

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.BoundedCase

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem exists_centred_unit_chart_of_not_isBoundedDerivation (hstd : IsStandardFramedSetup K F) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (hD : RestrictsToNonzeroDerivation K D)
    (hU : ¬ Curves.Local.BoundedCase.IsBoundedDerivation D) (T : BlockTower Ω) (hTm : T.IsMaximalThick F) (hTK : ∀ p, T.elemAt p ∈ K) {n : ℕ} (z : Fin n → Ω)
    (hzK : ∀ l, z l ∈ K) (hzO : ∀ l, ‖z l‖ ≤ 1) (hzi : AlgebraicIndependent (towerField F T) z)
    (hzs : ∀ a ∈ K, IsAlgebraic (IntermediateField.adjoin (towerField F T) (Set.range z)) a)
    (E0 : IntermediateField k Ω) (hE1 : T.stageField F T.numBlocks ≤ relAlgClosure E0) (hE2 : relAlgClosure E0 ≤ T.stageField F T.numBlocks) :
    0 < n ∧ IsBreadthBlock K (T.stageField F T.numBlocks) z ∧ (T.snoc z).stageField F (T.snoc z).numBlocks = algClosureInCompletion K ∧ ∃ e : ℝ, e ∈ divisibleValueGroup K ∧ ∀ (B : ℝ) (Q : ℝ → RequirementRules (T.snoc z)), (∀ γ, (Q γ).IsAdmissible F) → GammaOnlyAtLevelZero Q →
      ∃ Mz : ℝ, Mz ∈ divisibleValueGroup K ∧ B < Mz ∧ ∃ c : TowerChart F (T.snoc z), c.IsTowerChart ∧ e - Mz ∈ c.lattice ∧
        (Q (e - Mz)).Meets c ∧
        (∀ t, c.radius (T.lastIdx z t) = Mz ∧ ∀ a' : Ω, Polynomial.aeval a' (minpoly E0 (c.center (T.lastIdx z t))) = 0 →
            a' ≠ c.center (T.lastIdx z t) → addVal (c.center (T.lastIdx z t) - a') ≤ ((Mz : ℝ) : EReal)) ∧
        ∃ θ : Derivation k ((T.snoc z).stageField F (T.snoc z).numBlocks) ((T.snoc z).stageField F (T.snoc z).numBlocks), θ ∈ c.logDerivations ∧
          (∀ h : (T.snoc z).stageField F (T.snoc z).numBlocks, ((θ h : (T.snoc z).stageField F (T.snoc z).numBlocks) : Ω) =
            F.valuePow (Mz - e) * derivationToFun D (h : Ω)) ∧
          ∃ t, F.valuePow (Mz - e) * derivationToFun D (c.normalizedCoord (T.lastIdx z t)) ∈ c.stageRing (T.snoc z).numBlocks ∧
            F.valuePow (Mz - e) * derivationToFun D (c.normalizedCoord (T.lastIdx z t)) ≠ 0 ∧
            (F.valuePow (Mz - e) * derivationToFun D (c.normalizedCoord (T.lastIdx z t)))⁻¹ ∈ c.stageRing (T.snoc z).numBlocks := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, hD1, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h14,
    -, -, -, -, -, -, -, -, -, -⟩ := allStatements_of_std K F hstd
  obtain ⟨Rf, hRf⟩ := maxThickChartExists K F hstd T hTm
  let S : Curves.Local.NormalModule.DenseBlockData F := ⟨D, T, n, z, Rf⟩
  have hS : S.IsStandard := ⟨hstd, hD.apply_mem, hD.exists_apply_ne_zero, hTm, hTK, hzK, hzi, hzs, hRf⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exfalso
      have htop : T.stageField F T.numBlocks = algClosureInCompletion K := topFieldEqOfNoDenseBlock K F S hS hn
      apply hU
      have hb := h14.2.2 T hTm.1 hTm.2.1 (Curves.Local.BoundedCase.restrictDerivation htop.le D)
      unfold Curves.Local.BoundedCase.IsBoundedDerivation
      have e := derivationOrderOn_congr htop (f := fun h => Curves.Local.BoundedCase.restrictDerivation htop.le D h)
        (f' := fun a => ((D a : algClosureInCompletion K) : Ω)) (fun a => rfl)
      rwa [e] at hb
    · exact hn
  obtain ⟨hzb, -, htop0⟩ := S.isInfiniteBreadthBlock hS hn
  refine ⟨hn, hzb, htop0, ?_⟩
  obtain ⟨C, hC⟩ := coeffValuationBoundExists K F S hS
  have hunb : derivationOrderOn (algClosureInCompletion K) (fun a => S.derivationFn a) = ⊥ := by
    unfold Curves.Local.BoundedCase.IsBoundedDerivation at hU
    rw [not_lt, le_bot_iff] at hU
    rw [← hU]
    congr 1
    funext a
    simp only [Curves.Local.NormalModule.DenseBlockData.derivationFn, derivationToFun, dif_pos a.2]
    rfl
  obtain ⟨-, e, he, -, -, hmain⟩ := S.unboundedCaseGoodChartExists_of_isStandard hS (S.isInfiniteBreadthBlock hS hn) C hC hn hunb
  refine ⟨e, he, fun B Q hQ hg => ?_⟩
  let d0 : (T.snoc z).Index → Ω × ℝ := fun _ => (0, 0)
  let top := (Q 0).required (T.snoc z).numBlocks d0
  have htop : (T.snoc z).stageField F (T.snoc z).numBlocks = algClosureInCompletion K := htop0
  have htopO : (↑top : Set Ω) ⊆ normLeOneIn (algClosureInCompletion K) := by
    have := (hQ 0).2.1 (T.snoc z).numBlocks d0
    rwa [htop] at this
  obtain ⟨ρ0, -, hρ0⟩ := hmain hzO top htopO
  have hx : ((|e| + C + 1 : ℝ) : EReal) + Rf.totalGap ≠ ⊤ :=
    (EReal.add_lt_top (EReal.coe_ne_top _) (eta_ne_top_of_thick hTm.2.1 Rf)).ne
  obtain ⟨M, hM, hMgt⟩ := exists_mem_divisibleValueGroup_gt hstd.1.2.2
    (max B (max ρ0 (((|e| + C + 1 : ℝ) : EReal) + Rf.totalGap).toReal))
  have hMB : B < M := lt_of_le_of_lt (le_max_left _ _) hMgt
  have hMr : max ρ0 (((|e| + C + 1 : ℝ) : EReal) + Rf.totalGap).toReal < M := lt_of_le_of_lt (le_max_right _ _) hMgt

  have hcent : ∀ l, ∃ a ∈ T.stageField F T.numBlocks, ((M : ℝ) : EReal) < addVal (z l - a) ∧
      ∀ a' : Ω, Polynomial.aeval a' (minpoly E0 a) = 0 → a' ≠ a → addVal (a - a') ≤ ((M : ℝ) : EReal) := by
    intro l
    obtain ⟨a0, ha0, hav0⟩ := exists_nu_sub_gt_of_maxThick hTm (hzK l) M
    obtain ⟨a, haE, hav, hconj⟩ := Recentring.exists_centre_separating_conjugates K F hstd E0 (z l) M ⟨a0, hE1 ha0, hav0⟩
    exact ⟨a, hE2 haE, hav, hconj⟩
  choose a ha hav hconj using hcent
  let zd : BlockData Ω n := ⟨a, fun _ => M⟩
  have hzd : S.IsValidDenseData zd := fun l => ⟨ha l, hM, hav l⟩
  let γ := e - M
  have hγ : γ ∈ divisibleValueGroup K := (divisibleValueGroup K).sub_mem he hM
  let Q' : RequirementRules T := ((Q γ).restrictTo zd).union (RequirementRules.ofLatticeExponents T {γ})
  have hQ' : Q'.IsAdmissible F := RequirementRules.union_isAdmissible (RequirementRules.restrictTo_isAdmissible _ (hQ γ) zd)
    (RequirementRules.ofLatticeExponents_isAdmissible _ (by simpa using hγ))
  have hM2 : ((|e| + C + 1 : ℝ) : EReal) + S.flatChart.totalGap < (M : EReal) :=
    lt_of_le_of_lt (EReal.le_coe_toReal hx)
      (EReal.coe_lt_coe_iff.mpr (lt_of_le_of_lt (le_max_right _ _) hMr))
  obtain ⟨c, hadm, hmet, htopc, -, θ, hθL, hθ, -, l0, hu1, hu2, hu3⟩ :=
    hρ0 M hM (lt_of_le_of_lt (le_max_left _ _) hMr) hM2 zd hzd (fun _ => rfl) (toLowerLevelRequirements S Q')
      (toLowerLevelRequirements_valid hstd.2 hD1.2.2.1 S hQ')
  have hmeet := meets_of_toLowerLevelRequirements_met hmet
  have hz : ∀ t, c.center (T.lastIdx z t) = a t ∧ c.radius (T.lastIdx z t) = M := by
    intro t
    have h := hadm.lastBlockData_eq
    exact ⟨congrArg (fun d : BlockData Ω n => d.center t) h, congrArg (fun d : BlockData Ω n => d.radius t) h⟩
  have hu : ∀ t, c.normalizedCoord (T.lastIdx z t) = S.denseCoordinate zd t := by
    intro t
    rw [TowerChart.u_lastIdx, hadm.lastBlockData_eq]; rfl
  refine ⟨M, hM, hMB, c, hadm.isChart, ?_, ?_, fun t => ⟨(hz t).2, ?_⟩, θ, hθL, ?_, l0, ?_⟩
  · exact RequirementRules.ofLatticeExponents_meets (RequirementRules.meets_union_right hmeet) γ (Finset.mem_singleton_self _)
  · apply RequirementRules.meets_of_restrictTo
    · rw [hadm.lastBlockData_eq]; exact RequirementRules.meets_union_left hmeet
    · have e1 : (Q γ).required (T.numBlocks + 1) c.dataPairs = top := req_top_eq_of_gammaOnlyAtLevelZero Q hQ hg (by simp) γ _ _
      rw [e1]; exact htopc
  · rw [(hz t).1]; exact hconj t
  · intro h
    rw [hθ h]
    rfl
  · rw [hu l0]
    exact ⟨hu1, hu2, hu3⟩

end Foliation.AllRanks.Local.LieAlgebroid
