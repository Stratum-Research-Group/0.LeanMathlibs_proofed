import Foliation.AllRanks.Local.TerminalTower.LieDerivativeBound
import Foliation.Curves.Local.ThickTowers.GradedLieOperator

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers

universe u

namespace Foliation.AllRanks.Local.TerminalTower

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section

theorem blockConditionsWithCoeff_mono {F : MonomialFrame K} {L : IntermediateField k Ω} {C : CyclicBlockData Ω} {m m' : ℕ}
    (h : m' ≤ m) (hS : BlockConditionsWithCoeff F L C m) : BlockConditionsWithCoeff F L C m' := fun l hl => hS l (by omega)

theorem blockAndLieNextConditions_mono {F : MonomialFrame K} {S : SplittingDatum K} {C : CyclicBlockData Ω} {m m' : ℕ} (h : m' ≤ m)
    (hS : BlockAndLieNextConditions K F S C m) : BlockAndLieNextConditions K F S C m' :=
  ⟨blockConditionsWithCoeff_mono h hS.1, fun l hl => hS.2 l (by omega)⟩

theorem exists_thickTower_of_blockConditionsWithCoeff (F : MonomialFrame K) (T : BlockTower Ω) (hT : T.IsBlockTower F) (hTh : T.IsThick F)
    (C : CyclicBlockData Ω) :
    ∀ m, BlockConditionsWithCoeff F (T.stageField F T.numBlocks) C m → ∃ T' : BlockTower Ω, T'.IsBlockTower F ∧ T'.IsThick F ∧
      T'.numBlocks = T.numBlocks + m ∧ (∀ j ≤ T.numBlocks, T'.stageField F j = T.stageField F j) ∧
      ∀ l ≤ m, T'.stageField F (T.numBlocks + l) = C.level (T.stageField F T.numBlocks) l
  | 0, _ => ⟨T, hT, hTh, rfl, fun _ _ => rfl, fun l hl => by
      obtain rfl : l = 0 := by omega
      rfl⟩
  | m + 1, hS => by
    obtain ⟨T', hT', hTh', hJ, hlow, hlev⟩ :=
      exists_thickTower_of_blockConditionsWithCoeff F T hT hTh C m (blockConditionsWithCoeff_mono (by omega) hS)
    obtain ⟨hblk, hB1, -⟩ := hS m (by omega)
    have htop : T'.stageField F T'.numBlocks = C.level (T.stageField F T.numBlocks) m := by rw [hJ]; exact hlev m le_rfl
    refine ⟨T'.snoc (C.blockFamily m), ?_, ?_, ?_, ?_, ?_⟩
    · exact (T'.isTower_snoc_iff (C.blockFamily m) F).2 ⟨hT', by rw [htop]; exact hblk⟩
    · refine BlockTower.thick_snoc F T' (C.blockFamily m) hTh' fun t => ?_
      rw [htop]
      show breadth _ (C.elem m t) ≠ ⊤
      rw [hB1 t]; exact EReal.coe_ne_top _
    · show T'.numBlocks + 1 = T.numBlocks + (m + 1); omega
    · intro j hj; rw [T'.L_snoc_of_le (C.blockFamily m) F j (by omega), hlow j hj]
    · intro l hl
      rcases Nat.lt_or_ge l (m + 1) with h | h
      · rw [T'.L_snoc_of_le (C.blockFamily m) F (T.numBlocks + l) (by omega), hlev l (by omega)]
      · obtain rfl : l = m + 1 := by omega
        rw [show T.numBlocks + (m + 1) = T'.numBlocks + 1 by omega, T'.L_snoc_succ (C.blockFamily m) F, htop]
        rfl

theorem levels_in_thickTower_of_isStandard {F : MonomialFrame K} {S : SplittingDatum K} (hS : S.IsStandard F) {C : CyclicBlockData Ω} {m : ℕ}
    (hSB : BlockConditionsWithCoeff F S.baseField C m) : ∃ T' : BlockTower Ω, T'.IsBlockTower F ∧ T'.IsThick F ∧
      ∃ j0 : ℕ, j0 + m = T'.numBlocks ∧ ∀ l ≤ m, T'.stageField F (j0 + l) = C.level S.baseField l := by
  obtain ⟨T, hT, hTh, htop⟩ := hS.exists_thick_tower
  rw [← htop] at hSB
  obtain ⟨T', hT', hTh', hJ, -, hlev⟩ := exists_thickTower_of_blockConditionsWithCoeff F T hT hTh C m hSB
  exact ⟨T', hT', hTh', T.numBlocks, hJ.symm, fun l hl => by rw [hlev l hl, htop]⟩

theorem isThickTowerPair_level {F : MonomialFrame K} {S : SplittingDatum K} (hS : S.IsStandard F) {C : CyclicBlockData Ω} {m : ℕ}
    (hSB : BlockConditionsWithCoeff F S.baseField C m) {l l' : ℕ} (h : l ≤ l') (hl' : l' ≤ m) :
    IsThickTowerPair F (C.level S.baseField l) (C.level S.baseField l') := by
  obtain ⟨T', hT', hTh', j0, hJ, hlev⟩ := levels_in_thickTower_of_isStandard hS hSB
  exact ⟨T', hT', hTh', j0 + l, j0 + l', by omega, by omega, hlev l (by omega), hlev l' hl'⟩

theorem isMember_level {F : MonomialFrame K} {S : SplittingDatum K} (hS : S.IsStandard F) {C : CyclicBlockData Ω} {m : ℕ}
    (hSB : BlockConditionsWithCoeff F S.baseField C m) {l : ℕ} (hl : l ≤ m) : IsThickTowerMember F (C.level S.baseField l) := by
  obtain ⟨T', hT', hTh', j0, hJ, hlev⟩ := levels_in_thickTower_of_isStandard hS hSB
  exact ⟨T', hT', hTh', j0 + l, by omega, hlev l hl⟩

def IsAbstractGradedLieOperator {L M : IntermediateField k Ω} (m : ℕ) (μ : ℕ → ℝ)
    (R : BoundedDifferentials L →ₗ[Ω] BoundedDifferentials M) (E : BoundedDifferentials L → BoundedDifferentials L) (l : ℝ)
    (N : GradedPiece M l →+ GradedPiece M l) : Prop :=
  ∀ (ω' : BoundedDifferentials M) (hω' : (l : EReal) ≤ differentialVal M ω') (ω : BoundedDifferentials L),
    R ω = ω' → (∀ i < m, ((l - μ i / 2 : ℝ) : EReal) < differentialVal L ω) →
    ∃ h2 : ((l : ℝ) : EReal) ≤ differentialVal M (R (E ω)), N (gradedPieceMk hω') = gradedPieceMk h2

theorem exists_unique_abstractGradedLieOperator {L M : IntermediateField k Ω} (m : ℕ) (μ : ℕ → ℝ) (μh : ℝ)
    (D' : Derivation k Ω Ω) (R : BoundedDifferentials L →ₗ[Ω] BoundedDifferentials M) (E : BoundedDifferentials L → BoundedDifferentials L)
    (hμh0 : 0 < μh) (hμh_le : ∀ i < m, μh ≤ μ i)
    (Eadd : ∀ ω1 ω2 : BoundedDifferentials L, E (ω1 + ω2) = E ω1 + E ω2)
    (Esub : ∀ ω1 ω2 : BoundedDifferentials L, E (ω1 - ω2) = E ω1 - E ω2) (E0 : E 0 = 0)
    (Esmul : ∀ (g : Ω) (ω : BoundedDifferentials L), E (g • ω) = D' g • ω + g • E ω)
    (hker : ∀ ω : BoundedDifferentials L, R ω = 0 → ω ∈ spanDifferentials L M)
    (hlift0 : ∀ (ω' : BoundedDifferentials M) (lam e : ℝ), (lam : EReal) ≤ differentialVal M ω' → 0 < e →
      ∃ ω, R ω = ω' ∧ ((lam - e : ℝ) : EReal) < differentialVal L ω)
    (LAx : ∀ δ ∈ spanDifferentials L M, ∀ c : ℝ, (∀ i < m, ((c - μ i / 2 : ℝ) : EReal) < differentialVal L δ) →
      ((c + μh / 2 : ℝ) : EReal) < differentialVal M (R (E δ)))
    (P1 : ∀ (ω : BoundedDifferentials L) (a : ℝ), (a : EReal) ≤ differentialVal L ω → ((a : ℝ) : EReal) ≤ differentialVal M (R (E ω))) :
    (∀ l : ℝ, ∃! N : GradedPiece M l →+ GradedPiece M l, IsAbstractGradedLieOperator m μ R E l N) ∧
    ∀ (l : ℝ) (g : Ω), g ≠ 0 →
      ∀ (N : GradedPiece M l →+ GradedPiece M l) (N' : GradedPiece M (l + addValReal g) →+ GradedPiece M (l + addValReal g)),
      IsAbstractGradedLieOperator m μ R E l N → IsAbstractGradedLieOperator m μ R E (l + addValReal g) N' →
      ∀ (ω' ρ : BoundedDifferentials M) (hω' : (l : EReal) ≤ differentialVal M ω')
        (hρ : ((l : ℝ) : EReal) ≤ differentialVal M ρ), N (gradedPieceMk hω') = gradedPieceMk hρ →
      ∀ hin : ((l + addValReal g : ℝ) : EReal) ≤ differentialVal M (g • ω'),
        ∃ hout : ((l + addValReal g : ℝ) : EReal) ≤ differentialVal M (D' g • ω' + g • ρ),
          N' (gradedPieceMk hin) = gradedPieceMk hout := by
  classical
  unfold IsAbstractGradedLieOperator

  have Gsub : ∀ (c : ℝ) (ω1 ω2 : BoundedDifferentials L), (∀ i < m, ((c - μ i / 2 : ℝ) : EReal) < differentialVal L ω1) →
      (∀ i < m, ((c - μ i / 2 : ℝ) : EReal) < differentialVal L ω2) →
      ∀ i < m, ((c - μ i / 2 : ℝ) : EReal) < differentialVal L (ω1 - ω2) :=
    fun c ω1 ω2 h1 h2 i hi => lt_of_lt_of_le (lt_min (h1 i hi) (h2 i hi)) (differentialVal_sub _ _ _)
  have Gadd : ∀ (c : ℝ) (ω1 ω2 : BoundedDifferentials L), (∀ i < m, ((c - μ i / 2 : ℝ) : EReal) < differentialVal L ω1) →
      (∀ i < m, ((c - μ i / 2 : ℝ) : EReal) < differentialVal L ω2) →
      ∀ i < m, ((c - μ i / 2 : ℝ) : EReal) < differentialVal L (ω1 + ω2) :=
    fun c ω1 ω2 h1 h2 i hi => lt_of_lt_of_le (lt_min (h1 i hi) (h2 i hi)) (differentialVal_add _ _ _)
  have Gmono : ∀ (c c' : ℝ) (ω : BoundedDifferentials L), c' ≤ c →
      (∀ i < m, ((c - μ i / 2 : ℝ) : EReal) < differentialVal L ω) →
      ∀ i < m, ((c' - μ i / 2 : ℝ) : EReal) < differentialVal L ω :=
    fun c c' ω hc h i hi => lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith)) (h i hi)
  have Gzero : ∀ c : ℝ, ∀ i < m, ((c - μ i / 2 : ℝ) : EReal) < differentialVal L (0 : BoundedDifferentials L) :=
    fun c i _ => by rw [Curves.Local.ThickTowers.differentialVal_zero]; exact EReal.coe_lt_top _
  have hlift : ∀ (lam : ℝ) (ω' : BoundedDifferentials M), (lam : EReal) ≤ differentialVal M ω' →
      ∃ ω, R ω = ω' ∧ ∀ i < m, ((lam - μ i / 2 : ℝ) : EReal) < differentialVal L ω := by
    intro lam ω' hl
    obtain ⟨ω, h1, h2⟩ := hlift0 ω' lam (μh / 2) hl (half_pos hμh0)
    exact ⟨ω, h1, fun i hi =>
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [hμh_le i hi])) h2⟩

  have C1 : ∀ (lam : ℝ) (ω' : BoundedDifferentials M), (lam : EReal) ≤ differentialVal M ω' → ∀ ω, R ω = ω' →
      (∀ i < m, ((lam - μ i / 2 : ℝ) : EReal) < differentialVal L ω) →
      ((lam : ℝ) : EReal) ≤ differentialVal M (R (E ω)) := by
    intro lam ω' hl ω hω hG
    refine ereal_coe_le_of_forall_sub_mul_le (c := 1) (half_pos hμh0) zero_le_one fun e he he' => ?_
    obtain ⟨ω2, hω2, hv2⟩ := hlift0 ω' lam e hl he
    have hG2 : ∀ i < m, ((lam - μ i / 2 : ℝ) : EReal) < differentialVal L ω2 := fun i hi =>
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [hμh_le i hi])) hv2
    have hδ : ω - ω2 ∈ spanDifferentials L M := hker _ (by rw [map_sub, hω, hω2, sub_self])
    have h1 := LAx _ hδ lam (Gsub lam ω ω2 hG hG2)
    have h2 := P1 ω2 (lam - e) hv2.le
    have e1 : R (E ω) = R (E (ω - ω2)) + R (E ω2) := by rw [← map_add, ← Eadd, sub_add_cancel]
    rw [e1]
    refine le_trans (le_min ?_ ?_) (differentialVal_add _ _ _)
    · exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) h1.le
    · exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) h2

  have C2 : ∀ (lam : ℝ) (ω1 ω2 : BoundedDifferentials L),
      (∀ i < m, ((lam - μ i / 2 : ℝ) : EReal) < differentialVal L ω1) →
      (∀ i < m, ((lam - μ i / 2 : ℝ) : EReal) < differentialVal L ω2) →
      (lam : EReal) < differentialVal M (R ω1 - R ω2) →
      ((lam : ℝ) : EReal) < differentialVal M (R (E ω1) - R (E ω2)) := by
    intro lam ω1 ω2 hG1 hG2 hlt
    obtain ⟨z, hz1, hz2⟩ := EReal.exists_between_coe_real hlt
    rw [EReal.coe_lt_coe_iff] at hz1
    obtain ⟨ω3, hω3, hG3⟩ := hlift z (R ω1 - R ω2) hz2.le
    have h3 := C1 z _ hz2.le ω3 hω3 hG3
    have hδ : ω1 - ω2 - ω3 ∈ spanDifferentials L M := hker _ (by rw [map_sub, map_sub, hω3, sub_self])
    have h4 := LAx _ hδ lam (Gsub lam _ _ (Gsub lam _ _ hG1 hG2) (Gmono z lam ω3 hz1.le hG3))
    have e1 : R (E ω1) - R (E ω2) = R (E (ω1 - ω2 - ω3)) + R (E ω3) := by
      rw [← map_sub, ← map_add, ← Esub, ← Eadd, sub_add_cancel]
    rw [e1]
    refine lt_of_lt_of_le (lt_min ?_ ?_) (differentialVal_add _ _ _)
    · exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith)) h4
    · exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) h3
  have hclass : ∀ (lam : ℝ) (ω1 ω2 : BoundedDifferentials L),
      (∀ i < m, ((lam - μ i / 2 : ℝ) : EReal) < differentialVal L ω1) →
      (∀ i < m, ((lam - μ i / 2 : ℝ) : EReal) < differentialVal L ω2) → R ω1 = R ω2 →
      ((lam : ℝ) : EReal) < differentialVal M (R (E ω1) - R (E ω2)) := by
    intro lam ω1 ω2 hG1 hG2 he
    refine C2 lam ω1 ω2 hG1 hG2 ?_
    rw [he, sub_self, Curves.Local.ThickTowers.differentialVal_zero]; exact EReal.coe_lt_top _
  choose! Lf hLf hLG using hlift
  refine ⟨fun lam => ?_, ?_⟩
  ·
    let f0 : filtrationGe M lam →+ GradedPiece M lam :=
      { toFun := fun x => gradedPieceMk (C1 lam x.1 x.2 (Lf lam x.1) (hLf lam x.1 x.2) (hLG lam x.1 x.2))
        map_zero' := by
          rw [gradedPieceMk_eq_zero_iff]
          have h := C2 lam (Lf lam 0) 0 (hLG lam 0 (by rw [Curves.Local.ThickTowers.differentialVal_zero]; exact le_top)) (Gzero lam)
            (by rw [hLf lam 0 (by rw [Curves.Local.ThickTowers.differentialVal_zero]; exact le_top), map_zero, sub_zero, Curves.Local.ThickTowers.differentialVal_zero];
                exact EReal.coe_lt_top _)
          rwa [E0, map_zero, sub_zero] at h
        map_add' := by
          intro x y
          show _ = QuotientAddGroup.mk _ + QuotientAddGroup.mk _
          rw [← QuotientAddGroup.mk_add]
          show gradedPieceMk _ = gradedPieceMk (ω := R (E (Lf lam x.1)) + R (E (Lf lam y.1)))
            (le_trans (le_min (C1 lam x.1 x.2 _ (hLf lam x.1 x.2) (hLG lam x.1 x.2))
              (C1 lam y.1 y.2 _ (hLf lam y.1 y.2) (hLG lam y.1 y.2))) (differentialVal_add _ _ _))
          rw [gradedPieceMk_eq_iff, ← map_add, ← Eadd]
          apply hclass lam
          · exact hLG lam _ (x + y).2
          · exact Gadd lam _ _ (hLG lam x.1 x.2) (hLG lam y.1 y.2)
          · rw [map_add, hLf lam _ (x + y).2, hLf lam x.1 x.2, hLf lam y.1 y.2]; rfl }
    have hker0 : (filtrationGt M lam).addSubgroupOf (filtrationGe M lam) ≤ f0.ker := by
      intro x hx
      rw [AddMonoidHom.mem_ker]
      rw [AddSubgroup.mem_addSubgroupOf] at hx
      show gradedPieceMk _ = 0
      rw [gradedPieceMk_eq_zero_iff]
      have h := C2 lam (Lf lam x.1) 0 (hLG lam x.1 x.2) (Gzero lam)
        (by rw [hLf lam x.1 x.2, map_zero, sub_zero]; exact hx)
      rwa [E0, map_zero, sub_zero] at h
    refine ⟨QuotientAddGroup.lift _ f0 hker0, ?_, ?_⟩
    · intro ω' hω' ω hω hG
      refine ⟨C1 lam ω' hω' ω hω hG, ?_⟩
      show f0 ⟨ω', hω'⟩ = _
      show gradedPieceMk _ = gradedPieceMk _
      rw [gradedPieceMk_eq_iff]
      exact hclass lam _ _ (hLG lam ω' hω') hG (by rw [hLf lam ω' hω', hω])
    · intro N' hN'
      ext x
      obtain ⟨h1, e1⟩ := hN' x.1 x.2 (Lf lam x.1) (hLf lam x.1 x.2) (hLG lam x.1 x.2)
      show N' (gradedPieceMk x.2) = f0 x
      rw [e1]
      rfl
  ·
    intro lam g hg N N' hN hN' ω' ρ hω' hρ hNρ hin
    obtain ⟨h2, e2⟩ := hN ω' hω' (Lf lam ω') (hLf lam ω' hω') (hLG lam ω' hω')
    rw [e2, gradedPieceMk_eq_iff, ← Curves.Local.ThickTowers.differentialVal_neg, neg_sub] at hNρ
    have hG' : ∀ i < m, ((lam + addValReal g - μ i / 2 : ℝ) : EReal) < differentialVal L (g • Lf lam ω') := by
      intro i hi
      rw [Curves.Local.ThickTowers.differentialVal_smul _ _ hg, nu_eq_neg_log_norm hg]
      have := ereal_coe_add_lt_add_left (g := addValReal g) (hLG lam ω' hω' i hi)
      rwa [show addValReal g + (lam - μ i / 2) = lam + addValReal g - μ i / 2 by ring] at this
    obtain ⟨h3, e3⟩ := hN' (g • ω') hin (g • Lf lam ω') (by rw [map_smul, hLf lam ω' hω']) hG'
    have e4 : R (E (g • Lf lam ω')) = D' g • ω' + g • R (E (Lf lam ω')) := by
      rw [Esmul, map_add, map_smul, map_smul, hLf lam ω' hω']
    have hdiff : ((lam + addValReal g : ℝ) : EReal) <
        differentialVal M ((D' g • ω' + g • ρ) - R (E (g • Lf lam ω'))) := by
      rw [e4, add_sub_add_left_eq_sub, ← smul_sub, Curves.Local.ThickTowers.differentialVal_smul _ _ hg, nu_eq_neg_log_norm hg]
      have := ereal_coe_add_lt_add_left (g := addValReal g) hNρ
      rwa [show addValReal g + lam = lam + addValReal g by ring] at this
    have hout : ((lam + addValReal g : ℝ) : EReal) ≤ differentialVal M (D' g • ω' + g • ρ) := by
      have e5 : D' g • ω' + g • ρ =
          R (E (g • Lf lam ω')) + ((D' g • ω' + g • ρ) - R (E (g • Lf lam ω'))) := by abel
      rw [e5]; exact le_trans (le_min h3 hdiff.le) (differentialVal_add _ _ _)
    refine ⟨hout, ?_⟩
    rw [e3, gradedPieceMk_eq_iff, ← Curves.Local.ThickTowers.differentialVal_neg, neg_sub]
    exact hdiff

end

theorem gradedLieOperatorExistsUnique (F : MonomialFrame K) (S : SplittingDatum K) : GradedLieOperatorExistsUnique F S := by
  intro hS C m hSj
  classical
  have hB := hSj.1
  have hD : S.splitting ∈ Curves.Local.Derivations.boundedDerivations k Ω := hS.splitting_mem_boundedDerivations
  have hDL : ∀ x ∈ S.baseField, S.splitting x ∈ S.baseField := hS.splitting_mapsTo_baseField
  have hφ : ((0 : ℝ) : EReal) ≤ derivationOrder S.splitting := by rw [EReal.coe_zero]; exact hS.phi_splitting_nonneg
  have hp : IsThickTowerPair F S.baseField (C.level S.baseField m) := isThickTowerPair_level hS hB (Nat.zero_le m) le_rfl
  have hLM : S.baseField ≤ C.level S.baseField m := level_mono C S.baseField (Nat.zero_le m)
  have hker : ∀ ω : BoundedDifferentials S.baseField, restrictForm S.baseField (C.level S.baseField m) ω = 0 → ω ∈ spanDifferentials S.baseField (C.level S.baseField m) :=
    fun ω h => by rw [← (restrictForm_surjective_ker_eq_spanDifferentials hS.omegaFacts hp).2.1]; exact h

  obtain ⟨μh, hμh0, hμh_le, hμh_w⟩ : ∃ μh : ℝ, 0 < μh ∧ (∀ i < m, μh ≤ C.μ i) ∧
      (0 < m → ∃ i < m, C.μ i = μh) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero i), fun h => absurd h (lt_irrefl 0)⟩
    · have hne : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr hm⟩
      obtain ⟨l0, hl0, hμ0⟩ := Finset.exists_mem_eq_inf' hne C.μ
      have hle : ∀ i < m, C.μ l0 ≤ C.μ i := fun i hi => by
        rw [← hμ0]; exact Finset.inf'_le _ (Finset.mem_range.mpr hi)
      exact ⟨C.μ l0, (hB l0 (Finset.mem_range.mp hl0)).2.2.2.2.2.1, hle,
        fun _ => ⟨l0, Finset.mem_range.mp hl0, rfl⟩⟩
  have hμs : ((μh : ℝ) : EReal) ≤ C.infMu m := by
    unfold CyclicBlockData.infMu
    exact le_iInf₂ fun l hl => EReal.coe_le_coe_iff.mpr (hμh_le l hl)

  have LAx : ∀ δ ∈ spanDifferentials S.baseField (C.level S.baseField m), ∀ c : ℝ,
      (∀ i < m, ((c - C.μ i / 2 : ℝ) : EReal) < differentialVal S.baseField δ) →
      ((c + μh / 2 : ℝ) : EReal) <
        differentialVal (C.level S.baseField m) (restrictForm S.baseField (C.level S.baseField m) (lieDerivative S.baseField S.splitting δ)) := by
    intro δ hδ c hG
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h' : δ ∈ spanDifferentials S.baseField S.baseField := hδ
      rw [spanDifferentials_self_eq_bot] at h'
      rw [(Submodule.mem_bot Ω).mp h', lieDerivative_zero_of_mem_boundedDerivations hD hDL, map_zero, Curves.Local.ThickTowers.differentialVal_zero]
      exact EReal.coe_lt_top _
    · obtain ⟨i, hi, hμi⟩ := hμh_w hm
      have h1 := hG i hi
      rw [hμi] at h1
      obtain ⟨z, hz1, hz2⟩ := EReal.exists_between_coe_real h1
      have h2 := lieDerivativeResBound F S hS C m hSj δ hδ z hz2.le
      have h3 : (z : EReal) + ((μh : ℝ) : EReal) ≤ (z : EReal) + C.infMu m := add_le_add le_rfl hμs
      rw [← EReal.coe_add] at h3
      rw [EReal.coe_lt_coe_iff] at hz1
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) (h3.trans h2)

  have P1 : ∀ (ω : BoundedDifferentials S.baseField) (a : ℝ), (a : EReal) ≤ differentialVal S.baseField ω →
      ((a : ℝ) : EReal) ≤ differentialVal (C.level S.baseField m) (restrictForm S.baseField (C.level S.baseField m) (lieDerivative S.baseField S.splitting ω)) :=
    fun ω a ha => by
      have h := le_trans (le_differentialVal_lieDerivative hD hDL ha hφ) (differentialVal_le_differentialVal_restrictForm_of_le hLM _)
      rwa [add_zero] at h
  have hlift0 : ∀ (ω' : BoundedDifferentials (C.level S.baseField m)) (lam e : ℝ), (lam : EReal) ≤ differentialVal (C.level S.baseField m) ω' →
      0 < e → ∃ ω, restrictForm S.baseField (C.level S.baseField m) ω = ω' ∧ ((lam - e : ℝ) : EReal) < differentialVal S.baseField ω :=
    fun ω' lam e hl he => exists_lift_sub_lt_differentialVal hS.omegaFacts hp hl he
  have Eadd : ∀ ω1 ω2 : BoundedDifferentials S.baseField, lieDerivative S.baseField S.splitting (ω1 + ω2) = lieDerivative S.baseField S.splitting ω1 + lieDerivative S.baseField S.splitting ω2 :=
    lieDerivative_add hD hDL
  have Esub : ∀ ω1 ω2 : BoundedDifferentials S.baseField, lieDerivative S.baseField S.splitting (ω1 - ω2) = lieDerivative S.baseField S.splitting ω1 - lieDerivative S.baseField S.splitting ω2 :=
    fun ω1 ω2 => by
      have := Eadd (ω1 - ω2) ω2
      rw [sub_add_cancel] at this
      rw [this, add_sub_cancel_right]
  have E0 : lieDerivative S.baseField S.splitting 0 = 0 := lieDerivative_zero_of_mem_boundedDerivations hD hDL
  have Esmul : ∀ (g : Ω) (ω : BoundedDifferentials S.baseField),
      lieDerivative S.baseField S.splitting (g • ω) = S.splitting g • ω + g • lieDerivative S.baseField S.splitting ω := lieDerivative_smul hD hDL
  exact exists_unique_abstractGradedLieOperator m C.μ μh S.splitting (restrictForm S.baseField (C.level S.baseField m)) (lieDerivative S.baseField S.splitting) hμh0 hμh_le
    Eadd Esub E0 Esmul hker hlift0 LAx P1

end

end Foliation.AllRanks.Local.TerminalTower
