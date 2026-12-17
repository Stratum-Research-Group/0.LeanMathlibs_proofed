import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.FiniteSupportNilpotency
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GroupMovingSeriesExistence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GroupMovingSeries
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.FixingFlatRank
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldFiniteRank
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.coeff_add RealHahnSeriesField.coeff_sub RealHahnSeriesField.norm_le_exp_iff RealHahnSeriesField.norm_lt_exp_iff StabilizedHasFlatSupportRankLeTrdeg FiniteSupportAndConnectedSubgroupsNilpotent CoeffsInBaseField CoeffsInBaseField.toAlgEquiv_coeffActionRestrict_apply CoeffsInBaseField.exists_gradedTrivial_move_fixing_closure CoeffsInBaseField.exists_radius_mul_inv_mem_boundedDisplacementStabilizer hahnField_isAlgClosed hahnField_sphericallyComplete stabilizedHasFlatSupportRankLeTrdeg finiteSupportAndConnectedSubgroupsNilpotent finiteSupportAndConnectedSubgroupsNilpotent_of_solvableConnectedTorsionIsNilpotent
universe u v w x

namespace CompatibleResidueGround
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.coeff_add RealHahnSeriesField.coeff_sub RealHahnSeriesField.norm_le_exp_iff RealHahnSeriesField.norm_lt_exp_iff StabilizedHasFlatSupportRankLeTrdeg FiniteSupportAndConnectedSubgroupsNilpotent CoeffsInBaseField CoeffsInBaseField.toAlgEquiv_coeffActionRestrict_apply CoeffsInBaseField.exists_gradedTrivial_move_fixing_closure CoeffsInBaseField.exists_radius_mul_inv_mem_boundedDisplacementStabilizer hahnField_isAlgClosed hahnField_sphericallyComplete stabilizedHasFlatSupportRankLeTrdeg finiteSupportAndConnectedSubgroupsNilpotent finiteSupportAndConnectedSubgroupsNilpotent_of_solvableConnectedTorsionIsNilpotent
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.BasePointStabilizer
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.LeastCoefficient
variable {k₀ k : Type u} {K : Type w} {κ₀ : Type x} {κ : Type v} [Field k₀] [Field k] [Field K] [Field κ₀] [Field κ] [TeichmullerSeries.Parameters κ]
  [Algebra k K] [Algebra k₀ κ₀] [Algebra κ₀ κ] [Algebra k₀ κ] [IsScalarTower k₀ κ₀ κ] [Algebra k (OfResidueField κ)]
  [hT : CompatibleResidueGround k₀ k κ]

theorem residueAction_fixes_apply {P : K →ₐ[k] OfResidueField κ} (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ))
    (σ : κ ≃ₐ[κ₀] κ) (f : K) : toAlgEquiv (hT.coeffAutOfPoint P hP σ) (P f) = P f :=
  DFunLike.congr_fun (hT.coeffAut_comp_eq_of_coeff_mem_range P hP σ) f

omit hT in
theorem conj_mem_rel {P : K →ₐ[k] OfResidueField κ} {a : gradedStabilizer P} (ha : ∀ f, toAlgEquiv a (P f) = P f) {T : Set K}
    {γ : equivariantPerms P} {g : gradedStabilizer P} (h : (γ, g) ∈ basePointStabilizer P T) : (a • γ, a * g * a⁻¹) ∈ basePointStabilizer P T := by
  have ha' : ∀ f, (toAlgEquiv a).symm (P f) = P f := fun f => by rw [AlgEquiv.symm_apply_eq, ha]
  refine ⟨conj_mem_gradedTrivial (a : isometries k (OfResidueField κ)).2 h.1, ?_, fun t ht => ?_⟩
  · change a • γ.1 (a⁻¹ • (a * g * a⁻¹) • basePoint P) = _
    have h2 : γ.1 (g • basePoint P) = basePoint P := h.2.1
    rw [mul_smul, mul_smul, inv_smul_smul, smul_basePoint_eq_of_forall_apply_eq (g := a⁻¹) ha', h2, smul_basePoint_eq_of_forall_apply_eq ha]
  · change toAlgEquiv a (toAlgEquiv g ((toAlgEquiv a).symm (P t))) = _
    have h2 : toAlgEquiv g (P t) = P t := h.2.2 t ht
    rw [ha', h2, ha]

theorem exists_radius_translates_mem_rel [IsAlgClosed κ] {P : K →ₐ[k] OfResidueField κ}
    (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)) {T : Set K} (t : K) {A : Set κ}
    (hA : (algebraicMatroid κ₀ κ).closure A = A) {γ : equivariantPerms P} {g : gradedStabilizer P} (h : (γ, g) ∈ basePointStabilizer P T) :
    ∃ s : ℝ, ∃ hs : 0 ≤ s,
      (∀ e : OfResidueField κ, ‖e‖ < s → ∃ h, (1, h) ∈ basePointStabilizer P T ∧ toAlgEquiv h (P t) = P t + e) ∧
      ∀ σ σ' : κ ≃ₐ[κ₀] κ, (∀ a ∈ A, σ a = a) → (∀ a ∈ A, σ' a = a) →
        hT.coeffAutOfPoint P hP σ • γ * (hT.coeffAutOfPoint P hP σ' • γ)⁻¹ ∈
          (boundedDisplacementStabilizer P T (P t) s hs).map (MonoidHom.fst _ _) := by
  set b := (toAlgEquiv g).symm (P t) with hb
  have main : ∀ s : ℝ, ∀ hs : 0 ≤ s, (∀ σ : κ ≃ₐ[κ₀] κ, (∀ a ∈ A, σ a = a) →
      ‖toAlgEquiv (hT.coeffAutOfPoint P hP σ) b - b‖ ≤ s) →
      ∀ σ σ' : κ ≃ₐ[κ₀] κ, (∀ a ∈ A, σ a = a) → (∀ a ∈ A, σ' a = a) →
        hT.coeffAutOfPoint P hP σ • γ * (hT.coeffAutOfPoint P hP σ' • γ)⁻¹ ∈
          (boundedDisplacementStabilizer P T (P t) s hs).map (MonoidHom.fst _ _) := by
    intro s hs H σ σ' hσ hσ'
    have h1 := H σ hσ
    have h2 := H σ' hσ'
    have h3 := residueAction_fixes_apply hP σ
    have h4 := residueAction_fixes_apply hP σ'
    generalize hT.coeffAutOfPoint P hP σ = a at *
    generalize hT.coeffAutOfPoint P hP σ' = a' at *
    refine ⟨_, ⟨mul_mem (conj_mem_rel h3 h) (inv_mem (conj_mem_rel h4 h)), ?_⟩, rfl⟩
    have e : ∀ c : gradedStabilizer P, (∀ f, toAlgEquiv c (P f) = P f) → toAlgEquiv (c * g * c⁻¹)⁻¹ (P t) = toAlgEquiv c b := by
      intro c hc
      have : (toAlgEquiv c).symm (P t) = P t := by rw [AlgEquiv.symm_apply_eq, hc]
      rw [mul_inv_rev, mul_inv_rev, inv_inv]
      change toAlgEquiv c ((toAlgEquiv g).symm ((toAlgEquiv c).symm (P t))) = _
      rw [this]
    change ‖toAlgEquiv (a * g * a⁻¹) (toAlgEquiv (a' * g * a'⁻¹)⁻¹ (P t)) - P t‖ ≤ s
    rw [← norm_toAlgEquiv_apply (a * g * a⁻¹)⁻¹, map_sub, e a h3, e a' h4, ← AlgEquiv.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, AlgEquiv.one_apply]
    exact (norm_sub_le_max _ b _).trans (max_le h2 (by rwa [norm_sub_rev]))
  by_cases hc : ∀ δ, b.coeff δ ∈ (algebraicMatroid κ₀ κ).closure A
  · refine ⟨0, le_rfl, fun e he => absurd he (norm_nonneg e).not_gt, main 0 _ fun σ hσ => ?_⟩
    have : toAlgEquiv (hT.coeffAutOfPoint P hP σ) b = b := hT.coeffAut_apply_eq_of_coeff_invariant σ fun δ => hσ _ (hA ▸ hc δ)
    simp [this]
  obtain ⟨c, h1, h2⟩ := CompatibleResidueGround.exists_gradedTrivial_map_eq_of_not_coeff_mem_closure (k := k) hc
  refine ⟨Real.exp (-c), (Real.exp_pos _).le, fun e he => ?_, main _ _ fun σ hσ => ?_⟩
  · have he' : ‖(toAlgEquiv g).symm e‖ < Real.exp (-c) := (norm_toAlgEquiv_apply g⁻¹ e).trans_lt he
    obtain ⟨ρ, hρ, h3, h4⟩ := h2 (b + (toAlgEquiv g).symm e) fun δ hδ => by
      have h0 := TeichmullerSeries.norm_sub_lt_exp_neg_iff.1 (show ‖(b + (toAlgEquiv g).symm e) - b‖ < Real.exp (-c) by rwa [add_sub_cancel_left]) δ hδ
      exact h0
    have h5 : ∀ f, toAlgEquiv (ofMemSubgroup P hρ) (P f) = P f := fun f => h4 _ fun δ => by
      obtain ⟨c, hc⟩ := hP f δ
      rw [← hc]
      exact algebraMap_mem_closure A c
    have h6 : (1, ofMemSubgroup P hρ) ∈ basePointStabilizer P T := ⟨hρ, smul_basePoint_eq_of_forall_apply_eq h5, fun t _ => h5 t⟩
    have h7 := mul_mem (mul_mem h h6) (inv_mem h)
    refine ⟨g * ofMemSubgroup P hρ * g⁻¹, by simpa using h7, ?_⟩
    change toAlgEquiv g (ρ b) = _
    rw [h3, map_add, hb, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  · refine TeichmullerSeries.norm_sub_le_exp_neg_iff.2 fun δ hδ => ?_
    exact hσ _ (hA ▸ h1 δ hδ)

end CompatibleResidueGround
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.BasePointStabilizer
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.LeastCoefficient
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
open scoped commutatorElement in
theorem powSubgroup_le_map_rel_insert_of_norm_lt_one {k K F : Type*} [Field k] [Field K] [NormedField F] [IsUltrametricDist F] [Algebra k K] [Algebra k F]
    (p : ℕ) (hp1 : ‖(p : F)‖ < 1) (P : K →ₐ[k] F) (T : Set K) (t : K) (s : ℝ) (hs : 0 ≤ s)
    (H : Subgroup (equivariantPerms P))
    (hE : ∀ e : F, ‖e‖ < s → ∃ h, (1, h) ∈ basePointStabilizer P T ∧ toAlgEquiv h (P t) = P t + e)
    (hH : H ≤ (boundedDisplacementStabilizer P T (P t) s hs).map (MonoidHom.fst _ _)) :
    powSupCommutator p H ≤ (basePointStabilizer P (insert t T)).map (MonoidHom.fst _ _) := by
  have key : ∀ x : boundedDisplacementStabilizer P T (P t) s hs, displacementHom P T (P t) s hs x = 1 →
      x.1.1 ∈ (basePointStabilizer P (insert t T)).map (MonoidHom.fst _ _) := by
    rintro ⟨⟨γ, g⟩, hx⟩ h
    rcases (QuotientAddGroup.eq_zero_iff (N := openDisc F s) _).1 h with h | h
    · obtain ⟨h', h1, h2⟩ := hE (toAlgEquiv g (P t) - P t) h
      have h3 := mul_mem (inv_mem h1) hx.1
      refine ⟨_, ⟨h3.1, h3.2.1, ?_⟩, by simp⟩
      rintro u (rfl | hu)
      · change (toAlgEquiv h').symm (toAlgEquiv g (P u)) = _
        rw [AlgEquiv.symm_apply_eq, h2, add_sub_cancel]
      · exact h3.2.2 u hu
    · refine ⟨_, ⟨hx.1.1, hx.1.2.1, ?_⟩, rfl⟩
      rintro u (rfl | hu)
      · exact sub_eq_zero.1 h
      · exact hx.1.2.2 u hu
  refine sup_le ((Subgroup.closure_le _).2 ?_) (Subgroup.commutator_le.2 fun a ha b hb => ?_)
  · rintro _ ⟨h, hh, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hH hh
    refine key (⟨x, hx⟩ ^ p) ?_
    rw [map_pow]
    change Multiplicative.ofAdd (p • ((toAlgEquiv x.2 (P t) - P t : F) : F ⧸ openDisc F s)) = 1
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    refine congrArg Multiplicative.ofAdd ((QuotientAddGroup.eq_zero_iff _).2 ?_)
    by_cases h0 : toAlgEquiv x.2 (P t) - P t = 0
    · exact Or.inr (by rw [h0, mul_zero])
    · refine Or.inl ?_
      rw [norm_mul]
      exact (mul_lt_of_lt_one_left (norm_pos_iff.2 h0) hp1).trans_le hx.2
  · obtain ⟨x, hx, rfl⟩ := hH ha
    obtain ⟨y, hy, rfl⟩ := hH hb
    refine key ⁅(⟨x, hx⟩ : boundedDisplacementStabilizer P T (P t) s hs), ⟨y, hy⟩⁆ ?_
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

theorem finiteSupportConnectedNilpotent_of_torsionIsNilpotent (hc : ConnectedSubgroupDimMonotone.{v, v, max v w}) (he : ConnectedSubgroupCommutatorClosed.{v, v, max v w})
    (hn : SolvableConnectedTorsionIsNilpotent.{v, v, max v w}) : FiniteSupportConnectedNilpotent.{u, v, w, x} := by
  intro k₀ k K κ₀ κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p hp _ hT n hn' hinf P hP
  have := hT
  letI : MulDistribMulAction (κ ≃ₐ[κ₀] κ) (equivariantPerms P) :=
    MulDistribMulAction.compHom (equivariantPerms P) (hT.coeffAutOfPoint P hP)
  have : IsAlgClosed (OfResidueField κ) := ofResidueFieldIsAlgClosed κ
  have hS := ofResidueFieldSphericallyComplete κ
  have hp1 : ‖((p : ℕ) : OfResidueField κ)‖ < 1 := by
    have : CharP κ p := charP_of_injective_algebraMap (algebraMap k₀ κ).injective p
    rw [CharP.eq κ this (TeichmullerSeries.Parameters.char : CharP κ (TeichmullerSeries.Parameters.p κ))]
    exact TeichmullerSeries.norm_natCast_p_lt_one
  have hG := algebraicMatroidIsHomogeneous κ₀ κ hinf
  have hF : HasBoundedSupport (κ ≃ₐ[κ₀] κ) (algebraicMatroid κ₀ κ) (equivariantPerms P) n := by
    intro γ
    obtain ⟨A, h1, h2, h3⟩ := existsFixingFlatRankLe k₀ k K κ₀ κ hT n hn' P hP (γ.1 (basePoint P)) fun g hg hf => by
      have := equivariantPerms_apply_smul γ (g := ofMemSubgroup P hg) hg (basePoint P)
      rw [smul_basePoint_eq_of_forall_apply_eq (g := ofMemSubgroup P hg) hf] at this
      exact (congrArg Subtype.val this).symm
    refine ⟨A, h1, h2, fun σ hσ => equivariantPerms_ext_of_apply_basePoint hS ?_⟩
    change hT.coeffAutOfPoint P hP σ • γ.1 ((hT.coeffAutOfPoint P hP σ)⁻¹ • basePoint P) = _
    rw [← map_inv, smul_basePoint_eq_of_forall_apply_eq (CompatibleResidueGround.residueAction_fixes_apply hP σ⁻¹)]
    exact Subtype.ext (h3 σ fun a ha => hσ ha)
  refine ⟨hF, fun H hH => ?_⟩
  classical
  have hconn : ∀ j, IsConnectedSubgroup (κ ≃ₐ[κ₀] κ) (algebraicMatroid κ₀ κ) ((powSupCommutator p)^[j] H) := by
    intro j
    induction j with
    | zero => exact hH
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (he κ _ _ hG _ n hF _ ih).2.2 p
  have key : ∀ s : Finset K, (powSupCommutator p)^[s.card] H ≤ (basePointStabilizer P s).map (MonoidHom.fst _ _) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun γ _ => by simpa using mem_basePointStabilizer_empty_map_fst hS γ
    | insert t s ht ih =>
      rw [Finset.card_insert_of_notMem ht, Function.iterate_succ_apply', Finset.coe_insert]
      obtain ⟨A, g₀, hA, e⟩ := hconn s.card
      rw [e] at ih ⊢
      obtain ⟨⟨y, hy⟩, -, -, h4, -⟩ := (genericsOfConnectedSubgroup κ _ _ hG _ n hF A g₀ hA).2 A hA subset_rfl
      obtain ⟨⟨_, g⟩, hg, rfl⟩ := ih hy.1
      obtain ⟨r, hr, h1, h2⟩ := CompatibleResidueGround.exists_radius_translates_mem_rel hP t hA.1.closure hg
      refine powSubgroup_le_map_rel_insert_of_norm_lt_one p hp1 P s t r hr _ h1 ?_
      rw [← h4 _ hy]
      refine (Subgroup.closure_le _).2 ?_
      rintro _ ⟨_, ⟨σ, hσ, rfl⟩, _, ⟨σ', hσ', rfl⟩, rfl⟩
      exact h2 σ σ' ((_root_.mem_fixingSubgroup_iff _).1 hσ) ((_root_.mem_fixingSubgroup_iff _).1 hσ')
  obtain ⟨s, hs, halg⟩ := exists_finset_card_le_trdeg_isAlgebraic k K hn'
  have hbot := (hc κ _ _ hG _ n hF _ (hconn s.card)).2.2
    ((basePointStabilizer_map_fst_finite hS P halg).subset (key s))
  obtain ⟨h1, h2⟩ := isSolvable_and_pow_eq_one_of_powSupCommutator_iterate_eq_bot p _ H hbot
  refine ⟨hn κ _ _ hG _ n hF p _ hp.out H hH h1 h2, fun h hh => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [pow_add, pow_mul, h2 h hh, one_pow]

theorem powSubgroup_le_relStabilizer : FiniteSupportConnectedNilpotent.{u, v, w, x} := finiteSupportConnectedNilpotent_of_torsionIsNilpotent connectedSubgroupDimMonotone connectedSubgroupCommutatorClosed solvableConnectedTorsionIsNilpotent

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
