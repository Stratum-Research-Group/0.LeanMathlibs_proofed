import Desingularization.HahnEmbedding.FixingPairSubgroup
import Desingularization.SemistableReduction.EquivariantFamilies.SupportRankBound
import Desingularization.HahnEmbedding.TypeStabilizer

open Set

namespace Desingularization.SemistableReduction.EquivariantActions
universe u v w x

namespace FixingPairSubgroup
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.AbsorbingWords.HahnSeriesApproximation

variable {k K κ₀ κ : Type*} [Field k] [Field K] [Field κ₀] [Field κ]
  [Algebra k K] [Algebra k κ₀] [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ]

theorem autHom_coeffAutHomToStabilizer_apply {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ))
    (σ : κ ≃ₐ[κ₀] κ) (f : K) : Desingularization.AbsorbingWords.FixingPairSubgroups.autHom (Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHomToStabilizer P hP σ) (P f) = P f :=
  DFunLike.congr_fun (Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHom_comp_of_coeff_mem_range P hP σ) f

theorem conj_mem_fixingPairSubgroup {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {a : Desingularization.AbsorbingWords.isometricAutStabilizer P} (ha : ∀ f, Desingularization.AbsorbingWords.FixingPairSubgroups.autHom a (P f) = P f) {T : Set K}
    {γ : Desingularization.AbsorbingWords.equivariantPerm P} {g : Desingularization.AbsorbingWords.isometricAutStabilizer P} (h : (γ, g) ∈ Desingularization.AbsorbingWords.FixingPairSubgroups.fixingPairSubgroup P T) : (a • γ, a * g * a⁻¹) ∈ Desingularization.AbsorbingWords.FixingPairSubgroups.fixingPairSubgroup P T := by
  have ha' : ∀ f, (Desingularization.AbsorbingWords.FixingPairSubgroups.autHom a).symm (P f) = P f := fun f => by rw [AlgEquiv.symm_apply_eq, ha]
  refine ⟨Desingularization.AbsorbingWords.conj_mem_grTrivialAut (a : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)).2 h.1, ?_, fun t ht => ?_⟩
  · change a • γ.1 (a⁻¹ • (a * g * a⁻¹) • Desingularization.AbsorbingWords.FixingPairSubgroups.basePoint P) = _
    have h2 : γ.1 (g • Desingularization.AbsorbingWords.FixingPairSubgroups.basePoint P) = Desingularization.AbsorbingWords.FixingPairSubgroups.basePoint P := h.2.1
    rw [mul_smul, mul_smul, inv_smul_smul, Desingularization.AbsorbingWords.FixingPairSubgroups.smul_basePoint_eq_of_forall_autHom_apply_eq (g := a⁻¹) ha', h2, Desingularization.AbsorbingWords.FixingPairSubgroups.smul_basePoint_eq_of_forall_autHom_apply_eq ha]
  · change Desingularization.AbsorbingWords.FixingPairSubgroups.autHom a (Desingularization.AbsorbingWords.FixingPairSubgroups.autHom g ((Desingularization.AbsorbingWords.FixingPairSubgroups.autHom a).symm (P t))) = _
    have h2 : Desingularization.AbsorbingWords.FixingPairSubgroups.autHom g (P t) = P t := h.2.2 t ht
    rw [ha', h2, ha]

theorem exists_radius_boundedFixingPairSubgroup [IsAlgClosed κ] {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)) {T : Set K} (t : K) {A : Set κ}
    (hA : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).closure A = A) {γ : Desingularization.AbsorbingWords.equivariantPerm P} {g : Desingularization.AbsorbingWords.isometricAutStabilizer P} (h : (γ, g) ∈ Desingularization.AbsorbingWords.FixingPairSubgroups.fixingPairSubgroup P T) :
    ∃ s : ℝ, ∃ hs : 0 ≤ s,
      (∀ e : Desingularization.AbsorbingWords.RealHahnSeries κ, ‖e‖ < s → ∃ h, (1, h) ∈ Desingularization.AbsorbingWords.FixingPairSubgroups.fixingPairSubgroup P T ∧ Desingularization.AbsorbingWords.FixingPairSubgroups.autHom h (P t) = P t + e) ∧
      ∀ σ σ' : κ ≃ₐ[κ₀] κ, (∀ a ∈ A, σ a = a) → (∀ a ∈ A, σ' a = a) →
        Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHomToStabilizer P hP σ • γ * (Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHomToStabilizer P hP σ' • γ)⁻¹ ∈
          (Desingularization.AbsorbingWords.FixingPairSubgroups.boundedFixingPairSubgroup P T (P t) s hs).map (MonoidHom.fst _ _) := by
  set b := (Desingularization.AbsorbingWords.FixingPairSubgroups.autHom g).symm (P t) with hb
  have main : ∀ s : ℝ, ∀ hs : 0 ≤ s, (∀ σ : κ ≃ₐ[κ₀] κ, (∀ a ∈ A, σ a = a) →
      ‖Desingularization.AbsorbingWords.FixingPairSubgroups.autHom (Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHomToStabilizer P hP σ) b - b‖ ≤ s) →
      ∀ σ σ' : κ ≃ₐ[κ₀] κ, (∀ a ∈ A, σ a = a) → (∀ a ∈ A, σ' a = a) →
        Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHomToStabilizer P hP σ • γ * (Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHomToStabilizer P hP σ' • γ)⁻¹ ∈
          (Desingularization.AbsorbingWords.FixingPairSubgroups.boundedFixingPairSubgroup P T (P t) s hs).map (MonoidHom.fst _ _) := by
    intro s hs H σ σ' hσ hσ'
    have h1 := H σ hσ
    have h2 := H σ' hσ'
    have h3 := autHom_coeffAutHomToStabilizer_apply hP σ
    have h4 := autHom_coeffAutHomToStabilizer_apply hP σ'
    generalize Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHomToStabilizer P hP σ = a at *
    generalize Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHomToStabilizer P hP σ' = a' at *
    refine ⟨_, ⟨mul_mem (conj_mem_fixingPairSubgroup h3 h) (inv_mem (conj_mem_fixingPairSubgroup h4 h)), ?_⟩, rfl⟩
    have e : ∀ c : Desingularization.AbsorbingWords.isometricAutStabilizer P, (∀ f, Desingularization.AbsorbingWords.FixingPairSubgroups.autHom c (P f) = P f) → Desingularization.AbsorbingWords.FixingPairSubgroups.autHom (c * g * c⁻¹)⁻¹ (P t) = Desingularization.AbsorbingWords.FixingPairSubgroups.autHom c b := by
      intro c hc
      have : (Desingularization.AbsorbingWords.FixingPairSubgroups.autHom c).symm (P t) = P t := by rw [AlgEquiv.symm_apply_eq, hc]
      rw [mul_inv_rev, mul_inv_rev, inv_inv]
      change Desingularization.AbsorbingWords.FixingPairSubgroups.autHom c ((Desingularization.AbsorbingWords.FixingPairSubgroups.autHom g).symm ((Desingularization.AbsorbingWords.FixingPairSubgroups.autHom c).symm (P t))) = _
      rw [this]
    change ‖Desingularization.AbsorbingWords.FixingPairSubgroups.autHom (a * g * a⁻¹) (Desingularization.AbsorbingWords.FixingPairSubgroups.autHom (a' * g * a'⁻¹)⁻¹ (P t)) - P t‖ ≤ s
    rw [← Desingularization.AbsorbingWords.FixingPairSubgroups.norm_autHom_apply (a * g * a⁻¹)⁻¹, map_sub, e a h3, e a' h4, ← AlgEquiv.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, AlgEquiv.one_apply]
    exact (Desingularization.AbsorbingWords.HahnSeriesApproximation.norm_sub_le_max_norm_sub _ b _).trans (max_le h2 (by rwa [norm_sub_rev]))
  by_cases hc : ∀ δ, b.coeff δ ∈ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).closure A
  · refine ⟨0, le_rfl, fun e he => absurd he (norm_nonneg e).not_gt, main 0 _ fun σ hσ => ?_⟩
    have : Desingularization.AbsorbingWords.FixingPairSubgroups.autHom (Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHomToStabilizer P hP σ) b = b := Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHom_apply_eq_self k σ fun δ => hσ _ (hA ▸ hc δ)
    simp [this]
  obtain ⟨c, h1, h2⟩ := Desingularization.AbsorbingWords.FixingPairSubgroups.exists_grTrivialAut_map_eq_of_coeff_not_mem_closure k hc
  refine ⟨Real.exp (-c), (Real.exp_pos _).le, fun e he => ?_, main _ _ fun σ hσ => ?_⟩
  · have he' : ‖(Desingularization.AbsorbingWords.FixingPairSubgroups.autHom g).symm e‖ < Real.exp (-c) := (Desingularization.AbsorbingWords.FixingPairSubgroups.norm_autHom_apply g⁻¹ e).trans_lt he
    obtain ⟨ρ, hρ, h3, h4⟩ := h2 (b + (Desingularization.AbsorbingWords.FixingPairSubgroups.autHom g).symm e) fun δ hδ => by
      rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_add, Desingularization.AbsorbingWords.RealHahnSeries.norm_lt_exp_neg_iff.1 he' δ hδ, add_zero]
    have h5 : ∀ f, Desingularization.AbsorbingWords.FixingPairSubgroups.autHom (Desingularization.AbsorbingWords.FixingPairSubgroups.ofMem P hρ) (P f) = P f := fun f => h4 _ fun δ => by
      obtain ⟨c, hc⟩ := hP f δ
      rw [← hc]
      exact Desingularization.AbsorbingWords.FixingPairSubgroups.algebraMap_mem_algebraicMatroid_closure A c
    have h6 : (1, Desingularization.AbsorbingWords.FixingPairSubgroups.ofMem P hρ) ∈ Desingularization.AbsorbingWords.FixingPairSubgroups.fixingPairSubgroup P T := ⟨hρ, Desingularization.AbsorbingWords.FixingPairSubgroups.smul_basePoint_eq_of_forall_autHom_apply_eq h5, fun t _ => h5 t⟩
    have h7 := mul_mem (mul_mem h h6) (inv_mem h)
    refine ⟨g * Desingularization.AbsorbingWords.FixingPairSubgroups.ofMem P hρ * g⁻¹, by simpa using h7, ?_⟩
    change Desingularization.AbsorbingWords.FixingPairSubgroups.autHom g (ρ b) = _
    rw [h3, map_add, hb, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  · refine Desingularization.AbsorbingWords.RealHahnSeries.norm_le_exp_neg_iff.2 fun δ hδ => ?_
    rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_sub, sub_eq_zero]
    exact hσ _ (hA ▸ h1 δ hδ)

end FixingPairSubgroup
open Desingularization.SemistableReduction.EquivariantActions.FixingPairSubgroup Desingularization.AbsorbingWords.FixingPairSubgroups Desingularization.AbsorbingWords.AlgebraicClosureMatroid

theorem connectedSubgroupNilpotentExponent_of_commutatorPow (hc : Desingularization.AbsorbingWords.ConnectedSubgroupDimStrictMono.{v, v, max v w}) (he : Desingularization.AbsorbingWords.ConnectedSubgroupCommutatorPow.{v, v, max v w})
    (hn : Desingularization.AbsorbingWords.NilpotentOfSolvablePrimePowExponent.{v, v, max v w}) : Desingularization.AbsorbingWords.ConnectedSubgroupNilpotentExponent.{u, v, w, x} := by
  intro k K κ₀ κ _ _ _ _ _ _ _ _ _ _ _ p hp _ n hn' hinf P hP
  letI : MulDistribMulAction (κ ≃ₐ[κ₀] κ) (Desingularization.AbsorbingWords.equivariantPerm P) :=
    MulDistribMulAction.compHom (Desingularization.AbsorbingWords.equivariantPerm P) (Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHomToStabilizer P hP)
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hS := Desingularization.AbsorbingWords.hahnSeriesSphericallyComplete κ
  have : CharP (Desingularization.AbsorbingWords.RealHahnSeries κ) p := charP_of_injective_algebraMap (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ)).injective p
  have hG := Desingularization.AbsorbingWords.algebraicMatroidGeometry κ₀ κ hinf
  have hF : Desingularization.AbsorbingWords.HasBoundedRankSupport (κ ≃ₐ[κ₀] κ) (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ) (Desingularization.AbsorbingWords.equivariantPerm P) n := by
    intro γ
    obtain ⟨A, h1, h2, h3⟩ := exists_support_rank_le_trdeg k K κ₀ κ n hn' P hP (γ.1 (Desingularization.AbsorbingWords.FixingPairSubgroups.basePoint P)) fun g hg hf => by
      have := Desingularization.AbsorbingWords.FixingPairSubgroups.equivariantPerm_apply_smul γ (g := Desingularization.AbsorbingWords.FixingPairSubgroups.ofMem P hg) hg (Desingularization.AbsorbingWords.FixingPairSubgroups.basePoint P)
      rw [Desingularization.AbsorbingWords.FixingPairSubgroups.smul_basePoint_eq_of_forall_autHom_apply_eq (g := Desingularization.AbsorbingWords.FixingPairSubgroups.ofMem P hg) hf] at this
      exact (congrArg Subtype.val this).symm
    refine ⟨A, h1, h2, fun σ hσ => Desingularization.AbsorbingWords.FixingPairSubgroups.equivariantPerm_ext_of_apply_basePoint hS ?_⟩
    change Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHomToStabilizer P hP σ • γ.1 ((Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHomToStabilizer P hP σ)⁻¹ • Desingularization.AbsorbingWords.FixingPairSubgroups.basePoint P) = _
    rw [← map_inv, Desingularization.AbsorbingWords.FixingPairSubgroups.smul_basePoint_eq_of_forall_autHom_apply_eq (autHom_coeffAutHomToStabilizer_apply hP σ⁻¹)]
    exact Subtype.ext (h3 σ fun a ha => hσ ha)
  refine ⟨hF, fun H hH => ?_⟩
  classical
  have hconn : ∀ j, Desingularization.AbsorbingWords.IsConnected (κ ≃ₐ[κ₀] κ) (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ) ((Desingularization.AbsorbingWords.FixingPairSubgroups.powSupCommutator p)^[j] H) := by
    intro j
    induction j with
    | zero => exact hH
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (he κ _ _ hG _ n hF _ ih).2.2 p
  have key : ∀ s : Finset K, (Desingularization.AbsorbingWords.FixingPairSubgroups.powSupCommutator p)^[s.card] H ≤ (Desingularization.AbsorbingWords.FixingPairSubgroups.fixingPairSubgroup P s).map (MonoidHom.fst _ _) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun γ _ => by simpa using Desingularization.AbsorbingWords.FixingPairSubgroups.mem_map_fst_fixingPairSubgroup_empty hS γ
    | insert t s ht ih =>
      rw [Finset.card_insert_of_notMem ht, Function.iterate_succ_apply', Finset.coe_insert]
      obtain ⟨A, g₀, hA, e⟩ := hconn s.card
      rw [e] at ih ⊢
      obtain ⟨⟨y, hy⟩, -, -, h4, -⟩ := (Desingularization.AbsorbingWords.connectedHullGenericProperties κ _ _ hG _ n hF A g₀ hA).2 A hA subset_rfl
      obtain ⟨⟨_, g⟩, hg, rfl⟩ := ih hy.1
      obtain ⟨r, hr, h1, h2⟩ := exists_radius_boundedFixingPairSubgroup hP t hA.1.closure hg
      refine Desingularization.AbsorbingWords.FixingPairSubgroups.powSupCommutator_le_fixingPairSubgroup_insert p P s t r hr _ h1 ?_
      rw [← h4 _ hy]
      refine (Subgroup.closure_le _).2 ?_
      rintro _ ⟨_, ⟨σ, hσ, rfl⟩, _, ⟨σ', hσ', rfl⟩, rfl⟩
      exact h2 σ σ' ((mem_fixingSubgroup_iff _).1 hσ) ((mem_fixingSubgroup_iff _).1 hσ')
  obtain ⟨s, hs, halg⟩ := Desingularization.AbsorbingWords.FixingPairSubgroups.exists_finset_card_le_isAlgebraic_of_trdeg_le k K hn'
  have hbot := (hc κ _ _ hG _ n hF _ (hconn s.card)).2.2
    ((Desingularization.AbsorbingWords.FixingPairSubgroups.finite_map_fst_fixingPairSubgroup_of_isAlgebraic hS P halg).subset (key s))
  obtain ⟨h1, h2⟩ := Desingularization.AbsorbingWords.FixingPairSubgroups.isSolvable_and_pow_eq_one_of_powSupCommutator_iterate_eq_bot p _ H hbot
  refine ⟨hn κ _ _ hG _ n hF p _ hp.out H hH h1 h2, fun h hh => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [pow_add, pow_mul, h2 h hh, one_pow]

end Desingularization.SemistableReduction.EquivariantActions
