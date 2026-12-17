import Foliation.CodimOne.CurvesInputs.PartialDerivativesBasis
import Foliation.Curves.Local.NormalModule.UnboundedCaseLemmas
import Foliation.Curves.Local.Derivations.LocalTheoryComplete
import Foliation.Curves.Local.Derivations.HenselisedBlockRing
import Foliation.Curves.Local.ThickTowers.AdaptedChartConclusion
import Foliation.CodimOne.CurvesInputs.EvaluationDerivationChainRule

universe u

namespace Foliation.CodimOne.CurvesInputs
open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section Setup
variable (S : DenseBlockData F) (hstd : Statement.IsStandardDenseData S)
include hstd

theorem frame_hypotheses_of_std : HenselizationInNormalForm K ∧ DerivationPreservesHenselizationIn K ∧ BlockRingHenselisationAndEvaluation K F ∧ ChartDerivationsMonomialAndBounded K F ∧ MaxThickTowerDerivationStructure K F ∧ TowerFieldsBasicFacts K F ∧ ValueGroupAndRankBounds K F := by
  obtain ⟨-, h2b, -, -, -, -, h2f, -, -, hd1, -, -, -, h4p, -, -, -, -, -, -, -, -, -, -, -, -, -, h14, h15,
    -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std K F hstd.std
  exact ⟨h2b, h2f, h4p, h14, h15, hB, hd1⟩

theorem towerFieldsBasicFacts_of_std : TowerFieldsBasicFacts K F := (frame_hypotheses_of_std S hstd).2.2.2.2.2.1

theorem towerTopField_le_Ka_of_std : S.towerTopField ≤ algClosureInCompletion K := DenseBlockData.towerTopField_le_Ka_of_dFree S hstd (towerFieldsBasicFacts_of_std S hstd)

theorem xpow_mem_towerTopField {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : F.valuePow γ ∈ S.towerTopField :=
  ((towerFieldsBasicFacts_of_std S hstd).2.2.2.1 S.tower hstd.maxThick.1 0 S.tower.numBlocks (Nat.zero_le _)).1 ((towerFieldsBasicFacts_of_std S hstd).1 γ hγ)

theorem isBaseField_towerTopField : IsBaseField F S.towerTopField :=
  ⟨relAlgClosure_L_eq_self S.tower _, S.tower.L_mono F (Nat.zero_le _), towerTopField_le_Ka_of_std S hstd⟩

theorem z_algebraicIndependent_over_towerTopField : AlgebraicIndependent S.towerTopField S.denseBlock := by
  have hBb := towerFieldsBasicFacts_of_std S hstd
  set L := S.towerTopField
  have hK1L := DenseBlockData.baseWithTower_le_towerTopField_of_dFree S hstd hBb
  let iKL : Algebra S.baseWithTower L := (IntermediateField.inclusion hK1L).toRingHom.toAlgebra
  have : IsScalarTower S.baseWithTower L Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic S.baseWithTower L := ⟨fun y => by
    have h1 : IsAlgebraic S.baseWithTower (y : Ω) := by
      have hy : (y : Ω) ∈ relAlgClosure S.baseWithTower := (DenseBlockData.towerTopField_eq_relAlgClosure_baseWithTower_of_dFree S hstd hBb) ▸ y.2
      exact (Curves.Local.NormalModule.mem_relAlgClosure_iff _ _).1 hy
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom S.baseWithTower L Ω)
      (algebraMap L Ω).injective).1 h1⟩
  exact AlgebraicIndependent.extendScalars L hstd.z_indep

theorem isBreadthBlock_towerTopField_z (hc2 : 0 < S.trdeg) : IsBreadthBlock K S.towerTopField S.denseBlock := by
  have htop : ∀ l, breadth S.towerTopField (S.denseBlock l) = ⊤ := fun l => hstd.maxThick.2.2 _ (hstd.z_mem l)
  refine ⟨hc2, fun t => DenseBlockData.field_le_Ka (hstd.z_mem t), z_algebraicIndependent_over_towerTopField S hstd, fun t => ?_⟩
  rw [htop t]
  exact (eq_top_iff.2 ((htop t).symm.le.trans (Curves.Local.NormalModule.br_mono_field (le_relAlgClosureAdjoin _ _) _))).symm

theorem relAlgClosureAdjoin_towerTopField_z_le_Ka : relAlgClosureAdjoin S.towerTopField (Set.range S.denseBlock) ≤ algClosureInCompletion K := by
  apply relAlgClosure_le_relAlgClosure_of_le_relAlgClosure
  rw [IntermediateField.adjoin_le_iff]
  refine Set.union_subset (fun x hx => (towerTopField_le_Ka_of_std S hstd) hx) ?_
  rintro _ ⟨l, rfl⟩; exact Curves.Local.NormalModule.le_relAlgClosure K (hstd.z_mem l)

theorem norm_algebraMap_le_one_of_std : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1 := norm_algebraMap_le_one_of_isCompletedAlgClosureSetup hstd.std.1.2.2

theorem divisibleValueGroup_ne_bot : divisibleValueGroup K ≠ ⊥ := by
  have hF := hstd.std.2
  have hr := one_le_r hstd.std.1.2.2 hF
  intro hbot
  have h0 : addValReal (F.valueCoord ⟨0, hr⟩) ∈ divisibleValueGroup K :=
    Submodule.subset_span ⟨F.valueCoord ⟨0, hr⟩, ⟨hF.valueCoord_mem _, hF.valueCoord_ne_zero _⟩, rfl⟩
  rw [hbot, Submodule.mem_bot] at h0
  exact hF.valueCoord_linearIndependent.ne_zero ⟨0, hr⟩ h0

theorem exists_mem_divisibleValueGroup_ge_nonneg (t : ℝ) : ∃ γ ∈ divisibleValueGroup K, t ≤ γ ∧ 0 ≤ γ := by
  obtain ⟨N, hN, h1, -⟩ := exists_mem_divisibleValueGroup_Ioc (divisibleValueGroup_ne_bot S hstd) (lt_add_one (max t 0))
  exact ⟨N, hN, (le_max_left _ _).trans h1.le, (le_max_right _ _).trans h1.le⟩

end Setup

section ThetaZ
variable (S : DenseBlockData F) (hstd : Statement.IsStandardDenseData S)
include hstd

theorem exists_theta_extension_killing_z (e : S.FlatCoordIndex) : ∃ θ : Derivation k (algClosureInCompletion K) (algClosureInCompletion K),
    (∀ a : S.towerTopField, derivationToFun θ a = ((S.basisDerivation e a : S.towerTopField) : Ω)) ∧ ∀ l, derivationToFun θ (S.denseBlock l) = 0 := by
  have hBb := towerFieldsBasicFacts_of_std S hstd
  have h15 := (frame_hypotheses_of_std S hstd).2.2.2.2.1
  have hle := towerTopField_le_Ka_of_std S hstd
  have hdz : S.PartialDenseExists := DenseBlockData.partialDenseExists_of_dFree S hstd hBb
  haveI : CharZero Ω := Curves.Local.NormalModule.charZero_of_std hstd.std
  let θ0 : Derivation k S.towerTopField Ω := (Algebra.linearMap S.towerTopField Ω).compDer (S.basisDerivation e)
  obtain ⟨θh, ⟨-, hθext⟩, -⟩ := (h15.2.2.1 S.tower hstd.maxThick).1 θ0
  let δ : Derivation k (algClosureInCompletion K) Ω := derivationRestrictKa K θh - ∑ l, θh (S.denseBlock l) • S.partialDenseDerivation l
  have hδapp : ∀ a : algClosureInCompletion K, δ a = θh a - ∑ l, θh (S.denseBlock l) * S.partialDenseDerivation l a := by
    intro a
    simp only [δ, Derivation.sub_apply, derivationRestrictKa_apply, sum_derivation_apply_Ka, Derivation.smul_apply, smul_eq_mul]
  have hδL : ∀ a : algClosureInCompletion K, ∀ ha : (a : Ω) ∈ S.towerTopField, δ a = ((S.basisDerivation e ⟨a, ha⟩ : S.towerTopField) : Ω) := by
    intro a ha
    rw [hδapp, Finset.sum_eq_zero (fun l _ => by rw [partialDenseDerivation_eq_zero_of_mem_towerTopField S hdz l a ha, mul_zero]), sub_zero]
    exact hθext ⟨a, ha⟩
  have hδz : ∀ l, δ (zInKa S hstd l) = 0 := by
    intro l
    rw [hδapp]
    simp only [partialDenseDerivation_zInKa S hstd hdz, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    exact sub_self _
  obtain ⟨Θ, hΘ⟩ := exists_derivation_codRestrict_of_algebraic_adjoin (algClosureInCompletion K) ((S.towerTopField : Set Ω) ∪ Set.range S.denseBlock)
    (Set.union_subset (fun x hx => hle hx) (by rintro _ ⟨l, rfl⟩; exact intermediateField_le_Ka (hstd.z_mem l)))
    (fun a ha => isAlgebraic_adjoin_towerTopField_z S hstd hBb ⟨a, ha⟩) δ (by
      rintro a (ha | ⟨l, hl⟩)
      · rw [hδL a ha]; exact hle (S.basisDerivation e ⟨a, ha⟩).2
      · have : a = zInKa S hstd l := Subtype.ext hl.symm
        rw [this, hδz]; exact zero_mem _)
  refine ⟨Θ, fun a => ?_, fun l => ?_⟩
  · rw [derivationToFun_eq_coe_apply Θ ⟨a, hle a.2⟩, hΘ, hδL _ a.2]
  · rw [show S.denseBlock l = ((zInKa S hstd l : algClosureInCompletion K) : Ω) from rfl, derivationToFun_eq_coe_apply, hΘ, hδz]

theorem basisDerivationKillingDense_spec (e : S.FlatCoordIndex) : (∀ a : S.towerTopField, derivationToFun (S.basisDerivationKillingDense e) a = ((S.basisDerivation e a : S.towerTopField) : Ω)) ∧
    ∀ l, derivationToFun (S.basisDerivationKillingDense e) (S.denseBlock l) = 0 := by
  have hex := exists_theta_extension_killing_z S hstd e
  unfold DenseBlockData.basisDerivationKillingDense; rw [dif_pos hex]; exact Classical.choose_spec hex

theorem norm_derivationToFun_theta_le (e : S.FlatCoordIndex) (b : Ω) : ‖derivationToFun (S.basisDerivation e) b‖ ≤ Real.exp S.flatChart.totalGap.toReal * ‖b‖ := by
  have h14 := (frame_hypotheses_of_std S hstd).2.2.2.1
  have hphi := h14.2.1 S.tower hstd.maxThick.1 hstd.maxThick.2.1 S.flatChart hstd.Rf_isChart e
  obtain ⟨η0, hη0⟩ := exists_real_eta_of_thick hstd.std hstd.maxThick.1 hstd.maxThick.2.1 hstd.Rf_isChart
  rw [hη0] at hphi ⊢
  rw [EReal.toReal_coe]
  have := norm_apply_le_of_nu_bound (derivationToFun (S.basisDerivation e)) (derivationToFun_zero _) (-η0) (fun x hx => ?_) b
  · simpa only [neg_neg] using this
  by_cases hxL : x ∈ S.towerTopField
  · have h2 : derivationOrderOn (S.tower.stageField F S.tower.numBlocks) (fun h => ((S.flatChart.basisDerivation e h : S.tower.stageField F S.tower.numBlocks) : Ω)) ≤
        addVal (((S.flatChart.basisDerivation e ⟨x, hxL⟩ : S.tower.stageField F S.tower.numBlocks) : Ω)) - addVal x := by
      unfold derivationOrderOn
      exact iInf_le_of_le ⟨x, hxL⟩ (iInf_le_of_le (fun h0 => hx (congrArg Subtype.val h0)) le_rfl)
    have h1 : ((-η0 : ℝ) : EReal) ≤ addVal (derivationToFun (S.basisDerivation e) x) - addVal x := by
      rw [derivationToFun_of_mem _ hxL]
      exact le_trans (by rw [EReal.coe_neg]; exact hphi) h2
    rw [Curves.Local.NormalModule.nu_eq_neg_log_norm hx] at h1 ⊢
    exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).mp h1
  · have : derivationToFun (S.basisDerivation e) x = 0 := by unfold derivationToFun; rw [dif_neg hxL]
    rw [this]; simp [addVal]

end ThetaZ

section Helpers
variable (S : DenseBlockData F) (hstd : Statement.IsStandardDenseData S)
include hstd

theorem xpow_mem_normLeOneIn_towerTopField {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) (h0 : 0 ≤ γ) : F.valuePow γ ∈ normLeOneIn S.towerTopField :=
  ⟨xpow_mem_towerTopField S hstd hγ, norm_xpow_le_one hstd.std.2 hγ h0⟩

theorem xpow_mul_mem_normLeOneIn_towerTopField {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) {q : Ω} (hq : q ∈ S.towerTopField) (hn : ‖q‖ ≤ Real.exp γ) :
    F.valuePow γ * q ∈ normLeOneIn S.towerTopField := by
  refine ⟨mul_mem (xpow_mem_towerTopField S hstd hγ) hq, ?_⟩
  rw [norm_mul, Curves.Local.Derivations.norm_xpow hstd.std.2 hγ]
  calc Real.exp (-γ) * ‖q‖ ≤ Real.exp (-γ) * Real.exp γ := by gcongr
    _ = 1 := by rw [← Real.exp_add]; simp

theorem derivation_finsetSum_apply_Ka {ι : Type*} (s : Finset ι) (f : ι → Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (a : algClosureInCompletion K) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

theorem partialDenseExists_of_std : S.PartialDenseExists := DenseBlockData.partialDenseExists_of_dFree S hstd (towerFieldsBasicFacts_of_std S hstd)

end Helpers

noncomputable def zetaDerivationCoeff (S : DenseBlockData F) (zd : BlockData Ω S.trdeg) (e : S.FlatCoordIndex) (l : Fin S.trdeg) : Ω :=
  derivationToFun (S.basisDerivation e) (zd.center l) + S.denseCoordinate zd l * derivationToFun (S.basisDerivation e) (F.valuePow (zd.radius l))

theorem zetaDerivationCoeff_eq (S : DenseBlockData F) (zd : BlockData Ω S.trdeg) (e : S.FlatCoordIndex) (l : Fin S.trdeg) : zetaDerivationCoeff S zd e l =
    derivationToFun (S.basisDerivation e) (zd.center l) + S.denseCoordinate zd l * derivationToFun (S.basisDerivation e) (F.valuePow (zd.radius l)) := rfl

section Dense
variable (S : DenseBlockData F) (hstd : Statement.IsStandardDenseData S) {zd : BlockData Ω S.trdeg} (hzd : S.IsValidDenseData zd) (hc2 : 0 < S.trdeg)
include hstd hzd hc2

theorem zData_adjoin_henselisation_props : AlgebraicIndependent S.towerTopField (zd.normalizedCoord F S.denseBlock) ∧
    (∀ s ∈ Algebra.adjoin k (normLeOneIn S.towerTopField ∪ Set.range (zd.normalizedCoord F S.denseBlock)), ‖s‖ ≤ 1) ∧
    IsHenselizationOf (Algebra.adjoin k (normLeOneIn S.towerTopField ∪ Set.range (zd.normalizedCoord F S.denseBlock))) (blockHenselization F S.towerTopField S.denseBlock zd) ∧
    (blockHenselization F S.towerTopField S.denseBlock zd : Set Ω) ⊆ normLeOneIn (relAlgClosureAdjoin S.towerTopField (Set.range S.denseBlock)) ∧
    IsLocalEvaluation (blockHenselization F S.towerTopField S.denseBlock zd) (normLeOneIn S.towerTopField) (Set.range (zd.normalizedCoord F S.denseBlock)) (blockEvaluation F S.towerTopField S.denseBlock zd) ∧
    ∀ f, IsLocalEvaluation (blockHenselization F S.towerTopField S.denseBlock zd) (normLeOneIn S.towerTopField) (Set.range (zd.normalizedCoord F S.denseBlock)) f →
      ∀ a ∈ blockHenselization F S.towerTopField S.denseBlock zd, f a = blockEvaluation F S.towerTopField S.denseBlock zd a :=
  (frame_hypotheses_of_std S hstd).2.2.1 S.towerTopField (isBaseField_towerTopField S hstd) S.denseBlock (isBreadthBlock_towerTopField_z S hstd hc2) zd hzd

theorem mem_Ka_of_mem_Az {x : Ω} (hx : x ∈ S.denseHenselAlgebra zd) : x ∈ algClosureInCompletion K :=
  relAlgClosureAdjoin_towerTopField_z_le_Ka S hstd ((zData_adjoin_henselisation_props S hstd hzd hc2).2.2.2.1 hx).1

theorem mem_Az_of_mem_normLeOneIn {x : Ω} (hx : x ∈ normLeOneIn S.towerTopField) : x ∈ S.denseHenselAlgebra zd := Curves.Local.NormalModule.subset_henselizationIn _ (Or.inl hx)

theorem zeta_mem_Az (l : Fin S.trdeg) : S.denseCoordinate zd l ∈ S.denseHenselAlgebra zd := Curves.Local.NormalModule.subset_henselizationIn _ (Or.inr ⟨l, rfl⟩)

theorem zeta_mem_Ka (l : Fin S.trdeg) : S.denseCoordinate zd l ∈ algClosureInCompletion K := mem_Ka_of_mem_Az S hstd hzd hc2 (zeta_mem_Az S hstd hzd hc2 l)

theorem evA_of_mem_normLeOneIn {b : Ω} (hb : b ∈ normLeOneIn S.towerTopField) : blockEvaluation F S.towerTopField S.denseBlock zd b = b :=
  (zData_adjoin_henselisation_props S hstd hzd hc2).2.2.2.2.1.2.1 b hb (mem_Az_of_mem_normLeOneIn S hstd hzd hc2 hb)

theorem evA_zeta (l : Fin S.trdeg) : blockEvaluation F S.towerTopField S.denseBlock zd (S.denseCoordinate zd l) = 0 :=
  (zData_adjoin_henselisation_props S hstd hzd hc2).2.2.2.2.1.2.2.1 _ ⟨l, rfl⟩

theorem evA_add_of_mem_Az {a b : Ω} (ha : a ∈ S.denseHenselAlgebra zd) (hb : b ∈ S.denseHenselAlgebra zd) :
    blockEvaluation F S.towerTopField S.denseBlock zd (a + b) = blockEvaluation F S.towerTopField S.denseBlock zd a + blockEvaluation F S.towerTopField S.denseBlock zd b :=
  ((zData_adjoin_henselisation_props S hstd hzd hc2).2.2.2.2.1.2.2.2.1 a ha b hb).1

theorem evA_mul_of_mem_Az {a b : Ω} (ha : a ∈ S.denseHenselAlgebra zd) (hb : b ∈ S.denseHenselAlgebra zd) :
    blockEvaluation F S.towerTopField S.denseBlock zd (a * b) = blockEvaluation F S.towerTopField S.denseBlock zd a * blockEvaluation F S.towerTopField S.denseBlock zd b :=
  ((zData_adjoin_henselisation_props S hstd hzd hc2).2.2.2.2.1.2.2.2.1 a ha b hb).2

theorem evA_mem_normLeOneIn_of_mem_Az {a : Ω} (ha : a ∈ S.denseHenselAlgebra zd) : blockEvaluation F S.towerTopField S.denseBlock zd a ∈ normLeOneIn S.towerTopField :=
  (zData_adjoin_henselisation_props S hstd hzd hc2).2.2.2.2.1.1 a ha

theorem evA_mul_left_of_mem_normLeOneIn {p a : Ω} (hp : p ∈ normLeOneIn S.towerTopField) (ha : a ∈ S.denseHenselAlgebra zd) :
    blockEvaluation F S.towerTopField S.denseBlock zd (p * a) = p * blockEvaluation F S.towerTopField S.denseBlock zd a := by
  rw [evA_mul_of_mem_Az S hstd hzd hc2 (mem_Az_of_mem_normLeOneIn S hstd hzd hc2 hp) ha, evA_of_mem_normLeOneIn S hstd hzd hc2 hp]

theorem zetaDerivationCoeff_mem_Ka (e : S.FlatCoordIndex) (l : Fin S.trdeg) : zetaDerivationCoeff S zd e l ∈ algClosureInCompletion K :=
  add_mem (towerTopField_le_Ka_of_std S hstd (derivationToFun_mem _ _))
    (mul_mem (zeta_mem_Ka S hstd hzd hc2 l) (towerTopField_le_Ka_of_std S hstd (derivationToFun_mem _ _)))

noncomputable def zetaExtendedDerivation (e : S.FlatCoordIndex) : Derivation k (algClosureInCompletion K) (algClosureInCompletion K) :=
  S.basisDerivationKillingDense e + ∑ l, (⟨zetaDerivationCoeff S zd e l, zetaDerivationCoeff_mem_Ka S hstd hzd hc2 e l⟩ : algClosureInCompletion K) • S.partialDense l

theorem zetaExtendedDerivation_apply (e : S.FlatCoordIndex) {x : Ω} (hx : x ∈ algClosureInCompletion K) :
    derivationToFun (zetaExtendedDerivation S hstd hzd hc2 e) x =
      derivationToFun (S.basisDerivationKillingDense e) x + ∑ l, zetaDerivationCoeff S zd e l * S.partialDenseFn l x := by
  unfold DenseBlockData.partialDenseFn
  rw [derivationToFun_of_mem _ hx, derivationToFun_of_mem _ hx]
  simp only [derivationToFun_of_mem _ hx, zetaExtendedDerivation, Derivation.add_apply, derivation_finsetSum_apply_Ka S hstd,
    Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_add, IntermediateField.coe_sum,
    IntermediateField.coe_mul]

theorem zetaExtendedDerivation_of_mem_towerTopField (e : S.FlatCoordIndex) {b : Ω} (hb : b ∈ S.towerTopField) :
    derivationToFun (zetaExtendedDerivation S hstd hzd hc2 e) b = derivationToFun (S.basisDerivation e) b := by
  rw [zetaExtendedDerivation_apply S hstd hzd hc2 e (towerTopField_le_Ka_of_std S hstd hb)]
  have h1 := (basisDerivationKillingDense_spec S hstd e).1 ⟨b, hb⟩
  have h2 : ∀ l, S.partialDenseFn l b = 0 := fun l => (dz_spec_of_partialDenseExists S (partialDenseExists_of_std S hstd) l).1 ⟨b, hb⟩
  simp only [h2, mul_zero, Finset.sum_const_zero, add_zero]
  rw [derivationToFun_of_mem _ hb]; exact h1

theorem zetaExtendedDerivation_z (e : S.FlatCoordIndex) (m : Fin S.trdeg) :
    derivationToFun (zetaExtendedDerivation S hstd hzd hc2 e) (S.denseBlock m) = zetaDerivationCoeff S zd e m := by
  rw [zetaExtendedDerivation_apply S hstd hzd hc2 e (intermediateField_le_Ka (hstd.z_mem m)), (basisDerivationKillingDense_spec S hstd e).2 m, zero_add]
  have h2 : ∀ l, S.partialDenseFn l (S.denseBlock m) = if m = l then 1 else 0 :=
    fun l => (dz_spec_of_partialDenseExists S (partialDenseExists_of_std S hstd) l).2 m
  simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem zeta_mul_xpow_rho (m : Fin S.trdeg) :
    S.denseCoordinate zd m * F.valuePow (zd.radius m) = S.denseBlock m - zd.center m := by
  have hne := hstd.std.2.valuePow_ne_zero _ (hzd m).2.1
  show (S.denseBlock m - zd.center m) / F.valuePow (zd.radius m) * F.valuePow (zd.radius m) = _
  exact div_mul_cancel₀ _ hne

theorem zetaExtendedDerivation_zeta (e : S.FlatCoordIndex) (m : Fin S.trdeg) : derivationToFun (zetaExtendedDerivation S hstd hzd hc2 e) (S.denseCoordinate zd m) = 0 := by
  set θ := zetaExtendedDerivation S hstd hzd hc2 e
  have hX : F.valuePow (zd.radius m) ∈ S.towerTopField := xpow_mem_towerTopField S hstd (hzd m).2.1
  have hXK := towerTopField_le_Ka_of_std S hstd hX
  have haK := towerTopField_le_Ka_of_std S hstd (hzd m).1
  have hne := hstd.std.2.valuePow_ne_zero _ (hzd m).2.1
  have e1 := derivationToFun_mul θ (zeta_mem_Ka S hstd hzd hc2 m) hXK
  rw [zeta_mul_xpow_rho S hstd hzd hc2 m, derivationToFun_sub θ (intermediateField_le_Ka (hstd.z_mem m)) haK,
    zetaExtendedDerivation_z, zetaExtendedDerivation_of_mem_towerTopField S hstd hzd hc2 e (hzd m).1, zetaExtendedDerivation_of_mem_towerTopField S hstd hzd hc2 e hX, zetaDerivationCoeff_eq] at e1
  have : F.valuePow (zd.radius m) * derivationToFun θ (S.denseCoordinate zd m) = 0 := by linear_combination -e1
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hne
  · exact h

theorem dzf_zeta_mul_xpow_rho (l m : Fin S.trdeg) :
    S.partialDenseFn l (S.denseCoordinate zd m) * F.valuePow (zd.radius m) = if m = l then 1 else 0 := by
  have hX : F.valuePow (zd.radius m) ∈ S.towerTopField := xpow_mem_towerTopField S hstd (hzd m).2.1
  have hXK := towerTopField_le_Ka_of_std S hstd hX
  have haK := towerTopField_le_Ka_of_std S hstd (hzd m).1
  have hsp := dz_spec_of_partialDenseExists S (partialDenseExists_of_std S hstd) l
  have e1 := derivationToFun_mul (S.partialDense l) (zeta_mem_Ka S hstd hzd hc2 m) hXK
  rw [zeta_mul_xpow_rho S hstd hzd hc2 m, derivationToFun_sub (S.partialDense l) (intermediateField_le_Ka (hstd.z_mem m)) haK,
    hsp.2 m, hsp.1 ⟨_, (hzd m).1⟩, hsp.1 ⟨_, hX⟩] at e1
  unfold DenseBlockData.partialDenseFn
  rw [mul_comm]; linear_combination -e1

end Dense

theorem xpow_mul_derivationToFun_theta_mem_normLeOneIn (S : DenseBlockData F) (hstd : Statement.IsStandardDenseData S) (e : S.FlatCoordIndex) {c : ℝ} (hc : c ∈ divisibleValueGroup K)
    (hcη : S.flatChart.totalGap.toReal ≤ c) {y : Ω} (hy : y ∈ normLeOneIn S.towerTopField) :
    F.valuePow c * derivationToFun (S.basisDerivation e) y ∈ normLeOneIn S.towerTopField := by
  refine xpow_mul_mem_normLeOneIn_towerTopField S hstd hc (derivationToFun_mem _ _) ?_
  calc ‖derivationToFun (S.basisDerivation e) y‖ ≤ Real.exp S.flatChart.totalGap.toReal * ‖y‖ := norm_derivationToFun_theta_le S hstd e y
    _ ≤ Real.exp S.flatChart.totalGap.toReal * 1 := by gcongr; exact hy.2
    _ ≤ Real.exp c := by rw [mul_one]; exact Real.exp_le_exp.2 hcη

section Dense2
variable (S : DenseBlockData F) (hstd : Statement.IsStandardDenseData S) {zd : BlockData Ω S.trdeg} (hzd : S.IsValidDenseData zd) (hc2 : 0 < S.trdeg)
include hstd hzd hc2

theorem adjoin_normLeOneIn_u_norm_le_isIntegrallyClosed_henselizationIn_eq : (∀ s ∈ Algebra.adjoin k (normLeOneIn S.towerTopField ∪ Set.range (zd.normalizedCoord F S.denseBlock)), ‖s‖ ≤ 1) ∧
    IsIntegrallyClosed (Algebra.adjoin k (normLeOneIn S.towerTopField ∪ Set.range (zd.normalizedCoord F S.denseBlock))) ∧
    henselizationIn k ((Algebra.adjoin k (normLeOneIn S.towerTopField ∪ Set.range (zd.normalizedCoord F S.denseBlock)) : Subalgebra k Ω) : Set Ω) =
      S.denseHenselAlgebra zd := by
  have hk := norm_algebraMap_le_one_of_std S hstd
  have hL := zData_adjoin_henselisation_props S hstd hzd hc2
  have hindB : AlgebraicIndependent (integerSubalgebra S.towerTopField hk) (zd.normalizedCoord F S.denseBlock) :=
    algebraicIndependent_of_coe_subset (B := integerSubalgebra S.towerTopField hk) (L := S.towerTopField) (fun x hx => hx.1) hL.1
  have := isIntegrallyClosed_integerSubalgebra S.towerTopField hk
  exact ⟨hL.2.1, isIntegrallyClosed_adjoin_union_algebraicIndependent (B := integerSubalgebra S.towerTopField hk) hindB, henselizationIn_adjoin _⟩

theorem derivationToFun_mem_Az_of_generators (θ : Derivation k (algClosureInCompletion K) (algClosureInCompletion K))
    (hgen : ∀ x ∈ normLeOneIn S.towerTopField ∪ Set.range (zd.normalizedCoord F S.denseBlock), derivationToFun θ x ∈ S.denseHenselAlgebra zd) :
    ∀ x ∈ S.denseHenselAlgebra zd, derivationToFun θ x ∈ S.denseHenselAlgebra zd := by
  obtain ⟨hnorm, hIC, hAeq⟩ := adjoin_normLeOneIn_u_norm_le_isIntegrallyClosed_henselizationIn_eq S hstd hzd hc2
  have hE2f := (frame_hypotheses_of_std S hstd).2.1
  set Sg := Algebra.adjoin k (normLeOneIn S.towerTopField ∪ Set.range (zd.normalizedCoord F S.denseBlock)) with hSgdef
  have hSgA : ∀ x ∈ Sg, x ∈ S.denseHenselAlgebra zd := fun x hx => by rw [← hAeq]; exact Curves.Local.NormalModule.subset_henselizationIn _ hx
  have hSg : ∀ x (hx : x ∈ Sg), derivationToFun θ x ∈ S.denseHenselAlgebra zd := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hgen x hx
    | algebraMap r =>
      have hr : algebraMap k Ω r ∈ algClosureInCompletion K := IntermediateField.algebraMap_mem _ r
      rw [derivationToFun_of_mem θ hr]
      have : (⟨algebraMap k Ω r, hr⟩ : algClosureInCompletion K) = algebraMap k (algClosureInCompletion K) r := rfl
      rw [this, Derivation.map_algebraMap]; exact zero_mem _
    | add x y hx hy ihx ihy =>
      rw [derivationToFun_add θ (mem_Ka_of_mem_Az S hstd hzd hc2 (hSgA x hx)) (mem_Ka_of_mem_Az S hstd hzd hc2 (hSgA y hy))]
      exact add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      rw [derivationToFun_mul θ (mem_Ka_of_mem_Az S hstd hzd hc2 (hSgA x hx)) (mem_Ka_of_mem_Az S hstd hzd hc2 (hSgA y hy))]
      exact add_mem (mul_mem (hSgA x hx) ihy) (mul_mem (hSgA y hy) ihx)
  have key := hE2f hstd.std.1 Sg hnorm hIC (algClosureInCompletion K) θ
    (by rw [hAeq]; exact fun x hx => mem_Ka_of_mem_Az S hstd hzd hc2 hx)
    (fun s hs => by rw [hAeq, ← derivationToFun_coe]; exact hSg _ hs)
  intro x hx
  have := key ⟨x, mem_Ka_of_mem_Az S hstd hzd hc2 hx⟩ (by rw [hAeq]; exact hx)
  rw [hAeq] at this
  rw [derivationToFun_of_mem θ (mem_Ka_of_mem_Az S hstd hzd hc2 hx)]; exact this

theorem xpow_mul_zetaExtendedDerivation_mem_Az (e : S.FlatCoordIndex) {c : ℝ} (hc : c ∈ divisibleValueGroup K) (hcη : S.flatChart.totalGap.toReal ≤ c) :
    ∀ x ∈ S.denseHenselAlgebra zd, F.valuePow c * derivationToFun (zetaExtendedDerivation S hstd hzd hc2 e) x ∈ S.denseHenselAlgebra zd := by
  let θc : Derivation k (algClosureInCompletion K) (algClosureInCompletion K) :=
    (⟨F.valuePow c, towerTopField_le_Ka_of_std S hstd (xpow_mem_towerTopField S hstd hc)⟩ : algClosureInCompletion K) • zetaExtendedDerivation S hstd hzd hc2 e
  have hθc : ∀ x ∈ algClosureInCompletion K, derivationToFun θc x = F.valuePow c * derivationToFun (zetaExtendedDerivation S hstd hzd hc2 e) x := by
    intro x hx; rw [derivationToFun_of_mem _ hx, derivationToFun_of_mem _ hx]; rfl
  intro x hx
  rw [← hθc x (mem_Ka_of_mem_Az S hstd hzd hc2 hx)]
  refine derivationToFun_mem_Az_of_generators S hstd hzd hc2 θc (fun y hy => ?_) x hx
  rcases hy with hy | ⟨l, rfl⟩
  · rw [hθc y (towerTopField_le_Ka_of_std S hstd hy.1), zetaExtendedDerivation_of_mem_towerTopField S hstd hzd hc2 e hy.1]
    exact mem_Az_of_mem_normLeOneIn S hstd hzd hc2 (xpow_mul_derivationToFun_theta_mem_normLeOneIn S hstd e hc hcη hy)
  · rw [show zd.normalizedCoord F S.denseBlock l = S.denseCoordinate zd l from rfl, hθc _ (zeta_mem_Ka S hstd hzd hc2 l), zetaExtendedDerivation_zeta, mul_zero]
    exact zero_mem _

theorem xpow_mul_dzf_mem_Az (l : Fin S.trdeg) : ∀ x ∈ S.denseHenselAlgebra zd, F.valuePow (zd.radius l) * S.partialDenseFn l x ∈ S.denseHenselAlgebra zd := by
  have hρ := (hzd l).2.1
  let θc : Derivation k (algClosureInCompletion K) (algClosureInCompletion K) :=
    (⟨F.valuePow (zd.radius l), towerTopField_le_Ka_of_std S hstd (xpow_mem_towerTopField S hstd hρ)⟩ : algClosureInCompletion K) • S.partialDense l
  have hθc : ∀ x ∈ algClosureInCompletion K, derivationToFun θc x = F.valuePow (zd.radius l) * S.partialDenseFn l x := by
    intro x hx; unfold DenseBlockData.partialDenseFn; rw [derivationToFun_of_mem _ hx, derivationToFun_of_mem _ hx]; rfl
  intro x hx
  rw [← hθc x (mem_Ka_of_mem_Az S hstd hzd hc2 hx)]
  refine derivationToFun_mem_Az_of_generators S hstd hzd hc2 θc (fun y hy => ?_) x hx
  rcases hy with hy | ⟨m, rfl⟩
  · rw [hθc y (towerTopField_le_Ka_of_std S hstd hy.1)]
    have : S.partialDenseFn l y = 0 := (dz_spec_of_partialDenseExists S (partialDenseExists_of_std S hstd) l).1 ⟨y, hy.1⟩
    rw [this, mul_zero]; exact zero_mem _
  · rw [show zd.normalizedCoord F S.denseBlock m = S.denseCoordinate zd m from rfl, hθc _ (zeta_mem_Ka S hstd hzd hc2 m)]
    have e1 := dzf_zeta_mul_xpow_rho S hstd hzd hc2 l m
    by_cases hml : m = l
    · subst hml
      rw [if_pos rfl] at e1
      rw [mul_comm, e1]; exact one_mem _
    · rw [if_neg hml] at e1
      have hne := hstd.std.2.valuePow_ne_zero _ (hzd m).2.1
      rcases mul_eq_zero.1 e1 with h | h
      · rw [h, mul_zero]; exact zero_mem _
      · exact absurd h hne

theorem evA_xpow_mul_zetaExtendedDerivation (e : S.FlatCoordIndex) {c : ℝ} (hc : c ∈ divisibleValueGroup K) (hcη : S.flatChart.totalGap.toReal ≤ c) :
    ∀ a ∈ S.denseHenselAlgebra zd, F.valuePow c * derivationToFun (S.basisDerivation e) (blockEvaluation F S.towerTopField S.denseBlock zd a) =
      blockEvaluation F S.towerTopField S.denseBlock zd (F.valuePow c * derivationToFun (zetaExtendedDerivation S hstd hzd hc2 e) a) := by
  obtain ⟨hnorm, hIC, hAeq⟩ := adjoin_normLeOneIn_u_norm_le_isIntegrallyClosed_henselizationIn_eq S hstd hzd hc2
  set Sg := Algebra.adjoin k (normLeOneIn S.towerTopField ∪ Set.range (zd.normalizedCoord F S.denseBlock)) with hSgdef
  have hpres := xpow_mul_zetaExtendedDerivation_mem_Az S hstd hzd hc2 e hc hcη
  have hHA : IsDominatedHenselianSubring (S.denseHenselAlgebra zd) := (zData_adjoin_henselisation_props S hstd hzd hc2).2.2.1.2.1
  have hH : IsDominatedHenselianSubring (henselizationIn k (Sg : Set Ω)) := by rw [hAeq]; exact hHA
  have hevL : ∀ a ∈ S.denseHenselAlgebra zd, (blockEvaluation F S.towerTopField S.denseBlock zd) a ∈ S.towerTopField := fun a ha => (evA_mem_normLeOneIn_of_mem_Az S hstd hzd hc2 ha).1
  have hAK := fun {a : Ω} (ha : a ∈ S.denseHenselAlgebra zd) => mem_Ka_of_mem_Az S hstd hzd hc2 ha
  have hev1 : (blockEvaluation F S.towerTopField S.denseBlock zd) 1 = 1 := evA_of_mem_normLeOneIn S hstd hzd hc2 (show (1 : Ω) ∈ normLeOneIn S.towerTopField from ⟨one_mem _, by simp⟩)
  let δ : Ω → Ω := fun a => F.valuePow c * derivationToFun (S.basisDerivation e) ((blockEvaluation F S.towerTopField S.denseBlock zd) a) - (blockEvaluation F S.towerTopField S.denseBlock zd) (F.valuePow c * derivationToFun (zetaExtendedDerivation S hstd hzd hc2 e) a)
  have hδ : ∀ a ∈ S.denseHenselAlgebra zd, ∀ b ∈ S.denseHenselAlgebra zd, δ (a + b) = δ a + δ b ∧ δ (a * b) = (blockEvaluation F S.towerTopField S.denseBlock zd) a * δ b + (blockEvaluation F S.towerTopField S.denseBlock zd) b * δ a := by
    intro a ha b hb
    constructor
    · show F.valuePow c * derivationToFun (S.basisDerivation e) ((blockEvaluation F S.towerTopField S.denseBlock zd) (a + b)) - (blockEvaluation F S.towerTopField S.denseBlock zd) (F.valuePow c * derivationToFun (zetaExtendedDerivation S hstd hzd hc2 e) (a + b)) =
        (F.valuePow c * derivationToFun (S.basisDerivation e) ((blockEvaluation F S.towerTopField S.denseBlock zd) a) - (blockEvaluation F S.towerTopField S.denseBlock zd) (F.valuePow c * derivationToFun (zetaExtendedDerivation S hstd hzd hc2 e) a)) +
        (F.valuePow c * derivationToFun (S.basisDerivation e) ((blockEvaluation F S.towerTopField S.denseBlock zd) b) - (blockEvaluation F S.towerTopField S.denseBlock zd) (F.valuePow c * derivationToFun (zetaExtendedDerivation S hstd hzd hc2 e) b))
      rw [evA_add_of_mem_Az S hstd hzd hc2 ha hb, derivationToFun_add _ (hevL a ha) (hevL b hb),
        derivationToFun_add (zetaExtendedDerivation S hstd hzd hc2 e) (hAK ha) (hAK hb),
        show F.valuePow c * (derivationToFun (zetaExtendedDerivation S hstd hzd hc2 e) a + derivationToFun (zetaExtendedDerivation S hstd hzd hc2 e) b) =
          F.valuePow c * derivationToFun (zetaExtendedDerivation S hstd hzd hc2 e) a + F.valuePow c * derivationToFun (zetaExtendedDerivation S hstd hzd hc2 e) b by ring,
        evA_add_of_mem_Az S hstd hzd hc2 (hpres a ha) (hpres b hb)]
      ring
    · show F.valuePow c * derivationToFun (S.basisDerivation e) ((blockEvaluation F S.towerTopField S.denseBlock zd) (a * b)) - (blockEvaluation F S.towerTopField S.denseBlock zd) (F.valuePow c * derivationToFun (zetaExtendedDerivation S hstd hzd hc2 e) (a * b)) =
        (blockEvaluation F S.towerTopField S.denseBlock zd) a * (F.valuePow c * derivationToFun (S.basisDerivation e) ((blockEvaluation F S.towerTopField S.denseBlock zd) b) - (blockEvaluation F S.towerTopField S.denseBlock zd) (F.valuePow c * derivationToFun (zetaExtendedDerivation S hstd hzd hc2 e) b)) +
        (blockEvaluation F S.towerTopField S.denseBlock zd) b * (F.valuePow c * derivationToFun (S.basisDerivation e) ((blockEvaluation F S.towerTopField S.denseBlock zd) a) - (blockEvaluation F S.towerTopField S.denseBlock zd) (F.valuePow c * derivationToFun (zetaExtendedDerivation S hstd hzd hc2 e) a))
      have e5 : F.valuePow c * (a * derivationToFun (zetaExtendedDerivation S hstd hzd hc2 e) b + b * derivationToFun (zetaExtendedDerivation S hstd hzd hc2 e) a) =
          a * (F.valuePow c * derivationToFun (zetaExtendedDerivation S hstd hzd hc2 e) b) + b * (F.valuePow c * derivationToFun (zetaExtendedDerivation S hstd hzd hc2 e) a) := by ring
      rw [evA_mul_of_mem_Az S hstd hzd hc2 ha hb, derivationToFun_mul _ (hevL a ha) (hevL b hb),
        derivationToFun_mul (zetaExtendedDerivation S hstd hzd hc2 e) (hAK ha) (hAK hb), e5,
        evA_add_of_mem_Az S hstd hzd hc2 (mul_mem ha (hpres b hb)) (mul_mem hb (hpres a ha)),
        evA_mul_of_mem_Az S hstd hzd hc2 ha (hpres b hb), evA_mul_of_mem_Az S hstd hzd hc2 hb (hpres a ha)]
      ring
  have hδOL : ∀ y ∈ normLeOneIn S.towerTopField, δ y = 0 := by
    intro y hy
    show F.valuePow c * derivationToFun (S.basisDerivation e) ((blockEvaluation F S.towerTopField S.denseBlock zd) y) - (blockEvaluation F S.towerTopField S.denseBlock zd) (F.valuePow c * derivationToFun (zetaExtendedDerivation S hstd hzd hc2 e) y) = 0
    rw [evA_of_mem_normLeOneIn S hstd hzd hc2 hy, zetaExtendedDerivation_of_mem_towerTopField S hstd hzd hc2 e hy.1,
      evA_of_mem_normLeOneIn S hstd hzd hc2 (xpow_mul_derivationToFun_theta_mem_normLeOneIn S hstd e hc hcη hy), sub_self]
  have hSgA : ∀ x ∈ Sg, x ∈ S.denseHenselAlgebra zd := fun x hx => by rw [← hAeq]; exact Curves.Local.NormalModule.subset_henselizationIn _ hx
  have hδS : ∀ s ∈ Sg, δ s = 0 := by
    intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨l, rfl⟩
      · exact hδOL x hx
      · show F.valuePow c * derivationToFun (S.basisDerivation e) ((blockEvaluation F S.towerTopField S.denseBlock zd) (zd.normalizedCoord F S.denseBlock l)) - (blockEvaluation F S.towerTopField S.denseBlock zd) (F.valuePow c * derivationToFun (zetaExtendedDerivation S hstd hzd hc2 e) (zd.normalizedCoord F S.denseBlock l)) = 0
        rw [show zd.normalizedCoord F S.denseBlock l = S.denseCoordinate zd l from rfl, evA_zeta S hstd hzd hc2, zetaExtendedDerivation_zeta, mul_zero,
          derivationToFun_zero, mul_zero, evA_of_mem_normLeOneIn S hstd hzd hc2 (show (0 : Ω) ∈ normLeOneIn S.towerTopField from ⟨zero_mem _, by simp⟩),
          sub_self]
    | algebraMap r =>
      exact hδOL _ ⟨IntermediateField.algebraMap_mem _ r, norm_algebraMap_le_one_of_std S hstd r⟩
    | add x y hx hy ihx ihy =>
      rw [(hδ x (hSgA x hx) y (hSgA y hy)).1, ihx, ihy, add_zero]
    | mul x y hx hy ihx ihy =>
      rw [(hδ x (hSgA x hx) y (hSgA y hy)).2, ihx, ihy, mul_zero, mul_zero, add_zero]
  have key := evDerivation_eq_zero_on_henselizationIn_of_zero_on_subalgebra K hstd.std.1 (frame_hypotheses_of_std S hstd).1 Sg hnorm hIC hH (blockEvaluation F S.towerTopField S.denseBlock zd)
    (by rw [hAeq]; exact fun a ha b hb => ⟨evA_add_of_mem_Az S hstd hzd hc2 ha hb, evA_mul_of_mem_Az S hstd hzd hc2 ha hb⟩)
    hev1
    (by
      rw [hAeq]; intro a ha h1
      have hinv := hHA.1.2 a ha h1
      have ha0 : a ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
      have := evA_mul_of_mem_Az S hstd hzd hc2 ha hinv
      rw [mul_inv_cancel₀ ha0, hev1] at this
      exact left_ne_zero_of_mul_eq_one this.symm)
    δ (by rw [hAeq]; exact hδ) hδS
  intro a ha
  have := key a (by rw [hAeq]; exact ha)
  exact sub_eq_zero.1 this

end Dense2

end Foliation.CodimOne.CurvesInputs
