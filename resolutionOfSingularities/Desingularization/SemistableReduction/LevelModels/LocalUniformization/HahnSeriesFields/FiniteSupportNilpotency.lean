import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.FlatSupportRankBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.BasePointStabilizer
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AlgebraicCoefficientClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.TypeStabilizer
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ConnectedSubgroup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ConnectedSubgroupCommutator
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.SolvableTorsionNilpotent
open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
universe u v w x

namespace CoeffsInBaseField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.BasePointStabilizer

variable {k₀ k : Type u} {K : Type w} {κ₀ : Type x} {κ : Type v} [Field k₀] [Field k] [Field K] [Field κ₀] [Field κ]
  [Algebra k K] [Algebra k₀ κ₀] [Algebra κ₀ κ] [Algebra k₀ κ] [IsScalarTower k₀ κ₀ κ] [Algebra k₀ k] [Algebra k (RealHahnSeriesField κ)]
  [hT : CoeffsInBaseField k₀ k κ]

theorem toAlgEquiv_coeffActionRestrict_apply {P : K →ₐ[k] RealHahnSeriesField κ} (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ))
    (σ : κ ≃ₐ[κ₀] κ) (f : K) : toAlgEquiv (hT.coeffActionRestrict P hP σ) (P f) = P f :=
  DFunLike.congr_fun (hT.coeffAction_comp_eq_self P hP σ) f

omit hT in
theorem smul_conj_mem_basePointStabilizer {P : K →ₐ[k] RealHahnSeriesField κ} {a : gradedStabilizer P} (ha : ∀ f, toAlgEquiv a (P f) = P f) {T : Set K}
    {γ : equivariantPerms P} {g : gradedStabilizer P} (h : (γ, g) ∈ basePointStabilizer P T) : (a • γ, a * g * a⁻¹) ∈ basePointStabilizer P T := by
  have ha' : ∀ f, (toAlgEquiv a).symm (P f) = P f := fun f => by rw [AlgEquiv.symm_apply_eq, ha]
  refine ⟨conj_mem_gradedTrivial (a : isometries k (RealHahnSeriesField κ)).2 h.1, ?_, fun t ht => ?_⟩
  · change a • γ.1 (a⁻¹ • (a * g * a⁻¹) • basePoint P) = _
    have h2 : γ.1 (g • basePoint P) = basePoint P := h.2.1
    rw [mul_smul, mul_smul, inv_smul_smul, smul_basePoint_eq_of_forall_apply_eq (g := a⁻¹) ha', h2, smul_basePoint_eq_of_forall_apply_eq ha]
  · change toAlgEquiv a (toAlgEquiv g ((toAlgEquiv a).symm (P t))) = _
    have h2 : toAlgEquiv g (P t) = P t := h.2.2 t ht
    rw [ha', h2, ha]

theorem exists_radius_mul_inv_mem_boundedDisplacementStabilizer [IsAlgClosed κ] {P : K →ₐ[k] RealHahnSeriesField κ}
    (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)) {T : Set K} (t : K) {A : Set κ}
    (hA : (algebraicMatroid κ₀ κ).closure A = A) {γ : equivariantPerms P} {g : gradedStabilizer P} (h : (γ, g) ∈ basePointStabilizer P T) :
    ∃ s : ℝ, ∃ hs : 0 ≤ s,
      (∀ e : RealHahnSeriesField κ, ‖e‖ < s → ∃ h, (1, h) ∈ basePointStabilizer P T ∧ toAlgEquiv h (P t) = P t + e) ∧
      ∀ σ σ' : κ ≃ₐ[κ₀] κ, (∀ a ∈ A, σ a = a) → (∀ a ∈ A, σ' a = a) →
        hT.coeffActionRestrict P hP σ • γ * (hT.coeffActionRestrict P hP σ' • γ)⁻¹ ∈
          (boundedDisplacementStabilizer P T (P t) s hs).map (MonoidHom.fst _ _) := by
  set b := (toAlgEquiv g).symm (P t) with hb
  have main : ∀ s : ℝ, ∀ hs : 0 ≤ s, (∀ σ : κ ≃ₐ[κ₀] κ, (∀ a ∈ A, σ a = a) →
      ‖toAlgEquiv (hT.coeffActionRestrict P hP σ) b - b‖ ≤ s) →
      ∀ σ σ' : κ ≃ₐ[κ₀] κ, (∀ a ∈ A, σ a = a) → (∀ a ∈ A, σ' a = a) →
        hT.coeffActionRestrict P hP σ • γ * (hT.coeffActionRestrict P hP σ' • γ)⁻¹ ∈
          (boundedDisplacementStabilizer P T (P t) s hs).map (MonoidHom.fst _ _) := by
    intro s hs H σ σ' hσ hσ'
    have h1 := H σ hσ
    have h2 := H σ' hσ'
    have h3 := toAlgEquiv_coeffActionRestrict_apply hP σ
    have h4 := toAlgEquiv_coeffActionRestrict_apply hP σ'
    generalize hT.coeffActionRestrict P hP σ = a at *
    generalize hT.coeffActionRestrict P hP σ' = a' at *
    refine ⟨_, ⟨mul_mem (smul_conj_mem_basePointStabilizer h3 h) (inv_mem (smul_conj_mem_basePointStabilizer h4 h)), ?_⟩, rfl⟩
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
    have : toAlgEquiv (hT.coeffActionRestrict P hP σ) b = b := hT.coeffAction_apply_eq_self_of_coeff_invariant σ fun δ => hσ _ (hA ▸ hc δ)
    simp [this]
  obtain ⟨c, h1, h2⟩ := CoeffsInBaseField.exists_gradedTrivial_move_fixing_closure (k := k) hc
  refine ⟨Real.exp (-c), (Real.exp_pos _).le, fun e he => ?_, main _ _ fun σ hσ => ?_⟩
  · have he' : ‖(toAlgEquiv g).symm e‖ < Real.exp (-c) := (norm_toAlgEquiv_apply g⁻¹ e).trans_lt he
    obtain ⟨ρ, hρ, h3, h4⟩ := h2 (b + (toAlgEquiv g).symm e) fun δ hδ => by
      rw [RealHahnSeriesField.coeff_add, RealHahnSeriesField.norm_lt_exp_iff.1 he' δ hδ, add_zero]
    have h5 : ∀ f, toAlgEquiv (ofMemSubgroup P hρ) (P f) = P f := fun f => h4 _ fun δ => by
      obtain ⟨c, hc⟩ := hP f δ
      rw [← hc]
      exact algebraMap_mem_closure A c
    have h6 : (1, ofMemSubgroup P hρ) ∈ basePointStabilizer P T := ⟨hρ, smul_basePoint_eq_of_forall_apply_eq h5, fun t _ => h5 t⟩
    have h7 := mul_mem (mul_mem h h6) (inv_mem h)
    refine ⟨g * ofMemSubgroup P hρ * g⁻¹, by simpa using h7, ?_⟩
    change toAlgEquiv g (ρ b) = _
    rw [h3, map_add, hb, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  · refine RealHahnSeriesField.norm_le_exp_iff.2 fun δ hδ => ?_
    rw [RealHahnSeriesField.coeff_sub, sub_eq_zero]
    exact hσ _ (hA ▸ h1 δ hδ)

end CoeffsInBaseField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.BasePointStabilizer Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

theorem finiteSupportAndConnectedSubgroupsNilpotent_of_solvableConnectedTorsionIsNilpotent (hc : ConnectedSubgroupDimMonotone.{v, v, max v w}) (he : ConnectedSubgroupCommutatorClosed.{v, v, max v w})
    (hn : SolvableConnectedTorsionIsNilpotent.{v, v, max v w}) : FiniteSupportAndConnectedSubgroupsNilpotent.{u, v, w, x} := by
  intro k₀ k K κ₀ κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p hp _ hT n hn' hinf P hP
  have := hT
  letI : MulDistribMulAction (κ ≃ₐ[κ₀] κ) (equivariantPerms P) :=
    MulDistribMulAction.compHom (equivariantPerms P) (hT.coeffActionRestrict P hP)
  have : IsAlgClosed (RealHahnSeriesField κ) := hahnField_isAlgClosed κ
  have hS := hahnField_sphericallyComplete κ
  have : CharP (RealHahnSeriesField κ) p := charP_of_injective_algebraMap (algebraMap k₀ (RealHahnSeriesField κ)).injective p
  have hG := algebraicMatroidIsHomogeneous κ₀ κ hinf
  have hF : HasBoundedSupport (κ ≃ₐ[κ₀] κ) (algebraicMatroid κ₀ κ) (equivariantPerms P) n := by
    intro γ
    obtain ⟨A, h1, h2, h3⟩ := stabilizedHasFlatSupportRankLeTrdeg k₀ k K κ₀ κ hT n hn' P hP (γ.1 (basePoint P)) fun g hg hf => by
      have := equivariantPerms_apply_smul γ (g := ofMemSubgroup P hg) hg (basePoint P)
      rw [smul_basePoint_eq_of_forall_apply_eq (g := ofMemSubgroup P hg) hf] at this
      exact (congrArg Subtype.val this).symm
    refine ⟨A, h1, h2, fun σ hσ => equivariantPerms_ext_of_apply_basePoint hS ?_⟩
    change hT.coeffActionRestrict P hP σ • γ.1 ((hT.coeffActionRestrict P hP σ)⁻¹ • basePoint P) = _
    rw [← map_inv, smul_basePoint_eq_of_forall_apply_eq (CoeffsInBaseField.toAlgEquiv_coeffActionRestrict_apply hP σ⁻¹)]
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
      obtain ⟨r, hr, h1, h2⟩ := CoeffsInBaseField.exists_radius_mul_inv_mem_boundedDisplacementStabilizer hP t hA.1.closure hg
      refine powSupCommutator_le_basePointStabilizer_insert p P s t r hr _ h1 ?_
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

theorem finiteSupportAndConnectedSubgroupsNilpotent : FiniteSupportAndConnectedSubgroupsNilpotent.{u, v, w, x} := finiteSupportAndConnectedSubgroupsNilpotent_of_solvableConnectedTorsionIsNilpotent connectedSubgroupDimMonotone connectedSubgroupCommutatorClosed solvableConnectedTorsionIsNilpotent

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
