import Desingularization.WeakFactorization.ToricTowers.StageProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem tower_dominates_base {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : MonomialTowers.BlowupTower X π) :
    ∀ q, ∀ R ∈ T.spaces q, ∃ R0 ∈ X, _root_.Desingularization.LogRegularModels.Dominates R R0 := by
  intro q
  induction q using Fin.induction with
  | zero =>
    intro R hR
    rw [T.space_zero] at hR
    exact ⟨R, hR, dominates_refl R⟩
  | succ i ih =>
    intro R hR
    rw [T.blowup i, _root_.Desingularization.LogRegularModels.normalizedBlowup.eq_1] at hR
    obtain ⟨R1, hR1, j, hj, hj0, A, hA, hRA, hd⟩ := hR
    obtain ⟨R0, hR0, hd0⟩ := ih R1 hR1
    exact ⟨R0, hR0, dominates_comp hd hd0⟩

theorem over_tower_spaces {S : WallSideData k K L} {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T' : MonomialTowers.BlowupTower X π) (h : S.LiesOver X) :
    ∀ q, S.LiesOver (T'.spaces q) := by
  intro q R hR
  obtain ⟨R0, hR0, hd⟩ := tower_dominates_base T' q R hR
  obtain ⟨x, hx, hdx⟩ := h R0 hR0
  exact ⟨x, hx, dominates_comp hd hdx⟩

theorem resolution_spec_of_side_ok {S : WallSideData k K L} (h : S.Admissible) : IsChamberResolution S.fieldMap S.chamber S.restrictedSpace S.restrictedDivisor := by
  exact h.2.2.2.2.2.1

theorem regular_of_track {S : WallSideData k K L} {T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor} {r : ℕ} {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hCO : ∀ x ∈ S.wallSpace.space, GoodChart (S.chamberIndex x)) (hOv : S.LiesOver X) (htr : TrackedAlongTower S T r X D) : IsRegularSpace X := by
  intro R hR
  obtain ⟨x, hx, hd⟩ := hOv R hR
  obtain ⟨R0, hR0, -, -, a, -, W, -⟩ := htr x hx R hR hd
  exact ((hCO x hx).2.2 _ _ _ _ W).1

end

section
variable (k : Type u) [Field k] [PerfectField k]

theorem snc_tower (hPB : haveI := Desingularization.PerfectBaseField.of_perfectField k; MonomialTowers.PermissibleBlowup k) {K : Type u} [Field K] [Algebra k K]
    {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T' : MonomialTowers.BlowupTower X π) (h : MonomialTowers.SncSpace X π) : ∀ q, MonomialTowers.SncSpace (T'.spaces q) (T'.divisors q) := by
  intro q
  induction q using Fin.induction with
  | zero =>
    rw [T'.space_zero, T'.divisor_zero]
    exact h
  | succ i ih =>
    rw [T'.blowup i, T'.boundary i]
    exact (hPB K _ _ _ ih (T'.permissible i)).1

theorem snc_resolution_of_side_ok {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] {S : WallSideData k K L} (h : S.Admissible) :
    MonomialTowers.SncSpace S.restrictedSpace S.restrictedDivisor := by
  obtain ⟨h1, h2, h3, h4, -⟩ := resolution_spec_of_side_ok h
  exact ⟨h1, h2, h4, h3⟩

theorem pullback_pullback {K : Type u} [Field K] [Algebra k K] {Y X X' : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    {R R1 R0 : Subalgebra k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (hX' : _root_.Desingularization.LogRegularModels.IsNormalVariety X') (hR : R ∈ X')
    (hR1 : R1 ∈ X) (hR0 : R0 ∈ Y) (hd : _root_.Desingularization.LogRegularModels.Dominates R R1) (hd0 : _root_.Desingularization.LogRegularModels.Dominates R1 R0) :
    _root_.Desingularization.LogRegularModels.pullback X (_root_.Desingularization.LogRegularModels.pullback Y J) R = _root_.Desingularization.LogRegularModels.pullback Y J R := by
  have hu := dominated_point_unique k
  have hd' := dominates_comp hd hd0
  rw [pullback_eq_of_unique_dominated hR1 (fun R2 hR2 h2 => (hu K X X' R R1 R2 hX hX' hR hR1 hR2 hd h2).symm) hd,
    pullback_eq_of_unique_dominated hR0 (fun R2 hR2 h2 => (hu K Y X R1 R0 R2 hY hX hR1 hR0 hR2 hd0 h2).symm) hd0,
    pullback_eq_of_unique_dominated hR0 (fun R2 hR2 h2 => (hu K Y X' R R0 R2 hY hX' hR hR0 hR2 hd' h2).symm) hd',
    span_span_of_le hd.1]

theorem track_tower (hInv : InvariantStep' k) (hHP : LevelPersists k) (hKU : KappaLifts k) (hCF : CoefficientFamilyLift k) (hLU : LogMonomialLift k)
    (hPB : haveI := Desingularization.PerfectBaseField.of_perfectField k; MonomialTowers.PermissibleBlowup k) (hC : GoodChartOfIsChartAt k)
    {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] {S : WallSideData k K L}
    {T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor} {r : ℕ} (hy : TowerHypotheses S T r) {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T' : MonomialTowers.BlowupTower X D)
    (hsnc : MonomialTowers.SncSpace X D) (hOv : S.LiesOver X) (htr : TrackedAlongTower S T r X D)
    (hkey : ∀ q : Fin T'.length, AnchoredKeyCondition S T r (T'.spaces q.castSucc) (T'.divisors q.castSucc) (T'.centers q)) :
    ∀ q, TrackedAlongTower S T r (T'.spaces q) (T'.divisors q) := by
  intro q
  induction q using Fin.induction with
  | zero =>
    rw [T'.space_zero, T'.divisor_zero]
    exact htr
  | succ i ih =>
    rw [T'.blowup i, T'.boundary i]
    exact (track_step k hInv hHP hKU hCF hLU hPB hC hy (snc_tower k hPB T' hsnc i.castSucc) (T'.permissible i)
      (over_tower_spaces T' hOv i.castSucc) ih (hkey i)).1

theorem principalization_step_of_stages (hLP : haveI := Desingularization.PerfectBaseField.of_perfectField k; MonomialTowers.MonomializationTower k)
    (hPB : haveI := Desingularization.PerfectBaseField.of_perfectField k; MonomialTowers.PermissibleBlowup k)
    (hInv : InvariantStep' k) (hHP : LevelPersists k) (hKU : KappaLifts k) (hCF : CoefficientFamilyLift k) (hLU : LogMonomialLift k)
    (hC : GoodChartOfIsChartAt k) (hLM : LocalMonomialStep k) (hKA : KeyConditionStep k) (hOf : CentersOffBaseStep k) (hDU : DoneIdealsLift k)
    (hIO : WeightIdealsTrivialAwayFromBase k) : PrincipalizationStep k := by
  intro K L _ _ _ _ S T r T1 done doneS Sg w hy hSg hcard hw hdone hdoneS hinv
  subst hdoneS
  obtain ⟨hAdm, hcoh, hbaseN, hrlt, hTreg, -, -, -, -⟩ := id hy
  obtain ⟨hlen, hcent, hreg1, hone1, hov1, htor1, -, -, htr1⟩ := id hinv
  have hsnc1 : MonomialTowers.SncSpace T1.last T1.lastDivisor :=
    snc_tower k hPB T1 (snc_resolution_of_side_ok k hAdm) (Fin.last _)
  obtain ⟨hII1, hII2⟩ := hLM K L S T r T1 done [] Sg w hy hSg hcard hw hinv
  obtain ⟨T', hoff, hcoord, hprin⟩ := hLP K T1.last T1.lastDivisor (pulledGradedIdeal S T Sg ↑w) hsnc1 hII1 hII2
  have hsncT' : ∀ q, MonomialTowers.SncSpace (T'.spaces q) (T'.divisors q) := snc_tower k hPB T' hsnc1
  have hovT' : ∀ q, S.LiesOver (T'.spaces q) := over_tower_spaces T' hov1
  have hkey := hKA K L S T r T1 done [] Sg w T' hy hSg hcard hw hinv (fun q => ⟨hsncT' q, hovT' q⟩) hcoord
  have htrT' : ∀ q, TrackedAlongTower S T r (T'.spaces q) (T'.divisors q) :=
    track_tower k hInv hHP hKU hCF hLU hPB hC hy T' hsnc1 hov1 htr1 hkey
  have hCO : ∀ x ∈ S.wallSpace.space, GoodChart (S.chamberIndex x) := fun x hx =>
    hC K L S.fieldMap S.baseSpace S.centerIdeal S.wallSpace x (S.chamberIndex x) hx (chart_at_of_side_ok hAdm hx).1
  have hregT' : ∀ q, IsRegularSpace (T'.spaces q) ∧ _root_.Desingularization.LogRegularModels.IsNormalVariety (T'.spaces q) :=
    fun q => ⟨regular_of_track hCO (hovT' q) (htrT' q), (hsncT' q).1⟩
  have hlift := hDU K L S T r T1 done [] T' hy hinv hdone (fun J hJ => by simp at hJ) (fun h => absurd rfl h)
    (fun q => ⟨hsncT' q, hovT' q, htrT' q⟩)
  have hpull : ∀ q, ∀ R ∈ T'.spaces q,
      _root_.Desingularization.LogRegularModels.pullback T1.last (pulledGradedIdeal S T Sg ↑w) R = pulledGradedIdeal S T Sg ↑w R := by
    intro q R hR
    obtain ⟨R1, hR1, hd1⟩ := tower_dominates_base T' q R hR
    obtain ⟨x, hx, hdx⟩ := hov1 R1 hR1
    obtain ⟨R0, hR0, hd0, -⟩ := htr1 x hx R1 hR1 hdx
    rw [pulledGradedIdeal.eq_1]
    exact pullback_pullback k (hTreg (Fin.last _)).2 (hreg1 (Fin.last _)).2 (hregT' q).2 hR hR1 hR0 hd1 hd0
  have hne : Sg.Nonempty := Finset.card_pos.mp (by omega)
  have hreg2 : ∀ q : Fin ((towerAppend T1 T').length + 1), IsRegularSpace ((towerAppend T1 T').spaces q) ∧
      _root_.Desingularization.LogRegularModels.IsNormalVariety ((towerAppend T1 T').spaces q) := by
    intro q
    rcases towerAppend_spaces_cases T1 T' q with ⟨q1, h1, -⟩ | ⟨q2, h2, -⟩
    · rw [h1]; exact hreg1 q1
    · rw [h2]; exact hregT' q2
  refine ⟨towerAppend T1 T', ?_, ?_, hreg2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show T.length ≤ T1.length + T'.length
    omega
  · intro q hq
    show towerAppendCenters T1 T' q = _
    rw [towerAppendCenters_of_lt T1 T' q (by omega)]
    exact hcent ⟨q.val, by omega⟩ hq
  · refine hOf K L S (towerAppend T1 T') T1.length hAdm hcoh hbaseN hreg2 ?_ ?_
    · intro q hq
      show LogResolution.RegularSystemMonomials.OneMemOfOneMem (towerAppendSpaces T1 T' q.castSucc) _ (towerAppendCenters T1 T' q)
      rw [towerAppendSpaces_of_le T1 T' q.castSucc (by simp; omega), towerAppendCenters_of_lt T1 T' q hq]
      exact hone1 ⟨q.val, hq⟩
    · intro q hq
      show ∀ R ∈ towerAppendSpaces T1 T' q.castSucc, 1 ∈ towerAppendDivisors T1 T' q.castSucc R →
        1 ∈ _root_.Desingularization.LogRegularModels.pullback S.baseSpace S.centerIdeal R → 1 ∈ towerAppendCenters T1 T' q R
      rw [towerAppendSpaces_of_ge T1 T' q.castSucc (by simp; omega), towerAppendDivisors_of_ge T1 T' q.castSucc (by simp; omega),
        towerAppendCenters_of_ge T1 T' q hq]
      intro R hR h1D h1B
      have hlen2 : (towerAppend T1 T').length = T1.length + T'.length := rfl
      have hq2 := q.isLt
      have hRi : R ∈ T'.spaces (⟨q.val - T1.length, by omega⟩ : Fin T'.length).castSucc := hR
      have hJ : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback T1.last (pulledGradedIdeal S T Sg ↑w) R := by
        rw [hpull _ R hRi]
        exact (hIO K L S T r _ _ hy (hregT' _).2 (hovT' _) (htrT' _) R hRi h1B Sg hSg hne w).1
      refine hoff ⟨q.val - T1.length, by omega⟩ R hRi ?_
      rw [mulIdeal.eq_1]
      exact Submodule.subset_span ⟨1, h1D, 1, hJ, (mul_one 1).symm⟩
  · rw [towerAppend_last]
    exact hovT' (Fin.last _)
  · intro hT q
    rcases towerAppend_spaces_cases T1 T' q with ⟨q1, h1, h1'⟩ | ⟨q2, h2, h2'⟩
    · rw [h1, h1']
      exact htor1 hT q1
    · rw [h2, h2']
      intro x hx R hR hd
      obtain ⟨R0, -, -, -, a, -, W, -⟩ := htrT' q2 x hx R hR hd
      exact ⟨W⟩
  · intro J hJ R hR
    rw [towerAppend_last] at hR
    rw [towerAppend_lastDivisor]
    rcases List.mem_cons.mp hJ with rfl | hJ'
    · obtain ⟨hp, hm⟩ := hprin R hR
      have e := hpull (Fin.last _) R hR
      rw [IsPrincipalAt.eq_1] at hp ⊢
      rw [_root_.Desingularization.LogRegularModels.IsMonomialIdeal.eq_1] at hm ⊢
      rw [e] at hp hm
      exact ⟨hp, hm⟩
    · exact hlift.1 J hJ' R hR
  · intro J hJ
    simp at hJ
  · rw [towerAppend_last, towerAppend_lastDivisor]
    exact htrT' (Fin.last _)

end

end Desingularization.WeakFactorization.ToricTowers
