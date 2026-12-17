import Desingularization.LogResolution.ThickLocalUniformization.FlatSupportBound
import Desingularization.LogResolution.HahnFieldEmbeddings.FixingPairSubgroup
import Desingularization.HahnEmbedding.ConnectedSubgroupCommutator
import Desingularization.HahnEmbedding.SolvablePrimePowerExponent
open Set

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.AdditiveWords.FixingPairSubgroup Desingularization.AbsorbingWords.FixingPairSubgroups
universe u v w x

theorem finiteSupportAndNilpotentOfFibers : FiniteSupportAndNilpotentOfCountableFibers.{u, v, w, x} := by
  intro k K κ₀ κ _ _ _ _ _ _ _ _ _ _ p hp _ n t hinf P hP hfib
  letI : MulDistribMulAction (κ ≃ₐ[κ₀] κ) (Desingularization.AbsorbingWords.equivariantPerm P) :=
    MulDistribMulAction.compHom (Desingularization.AbsorbingWords.equivariantPerm P) (Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHomToStabilizer P hP)
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hS := Desingularization.AbsorbingWords.hahnSeriesSphericallyComplete κ
  have : CharP (Desingularization.AbsorbingWords.RealHahnSeries κ) p := charP_of_injective_algebraMap (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ)).injective p
  have hG := Desingularization.AbsorbingWords.algebraicMatroidGeometry κ₀ κ hinf
  have hfix : ∀ (γ : Desingularization.AbsorbingWords.equivariantPerm P) (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)), (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ) →
      (∀ f, (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (P f) = P f) →
      g • (γ.1 (Desingularization.AbsorbingWords.FixingPairSubgroups.basePoint P) : Desingularization.AbsorbingWords.EmbeddingClass k K (Desingularization.AbsorbingWords.RealHahnSeries κ)) = (γ.1 (Desingularization.AbsorbingWords.FixingPairSubgroups.basePoint P) : Desingularization.AbsorbingWords.EmbeddingClass k K (Desingularization.AbsorbingWords.RealHahnSeries κ)) := fun γ g hg hf => by
    have := Desingularization.AbsorbingWords.FixingPairSubgroups.equivariantPerm_apply_smul γ (g := Desingularization.AbsorbingWords.FixingPairSubgroups.ofMem P hg) hg (Desingularization.AbsorbingWords.FixingPairSubgroups.basePoint P)
    rw [Desingularization.AbsorbingWords.FixingPairSubgroups.smul_basePoint_eq_of_forall_autHom_apply_eq (g := Desingularization.AbsorbingWords.FixingPairSubgroups.ofMem P hg) hf] at this
    exact (congrArg Subtype.val this).symm
  have hact : ∀ (γ : Desingularization.AbsorbingWords.equivariantPerm P) (σ : κ ≃ₐ[κ₀] κ),
      Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHom k σ • (γ.1 (Desingularization.AbsorbingWords.FixingPairSubgroups.basePoint P) : Desingularization.AbsorbingWords.EmbeddingClass k K (Desingularization.AbsorbingWords.RealHahnSeries κ)) = (γ.1 (Desingularization.AbsorbingWords.FixingPairSubgroups.basePoint P) : Desingularization.AbsorbingWords.EmbeddingClass k K (Desingularization.AbsorbingWords.RealHahnSeries κ)) → σ • γ = γ := fun γ σ h => by
    refine Desingularization.AbsorbingWords.FixingPairSubgroups.equivariantPerm_ext_of_apply_basePoint hS ?_
    change Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHomToStabilizer P hP σ • γ.1 ((Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHomToStabilizer P hP σ)⁻¹ • Desingularization.AbsorbingWords.FixingPairSubgroups.basePoint P) = _
    rw [← map_inv, Desingularization.AbsorbingWords.FixingPairSubgroups.smul_basePoint_eq_of_forall_autHom_apply_eq (autHom_coeffAutHomToStabilizer_apply hP σ⁻¹)]
    exact Subtype.ext h
  have hF : Desingularization.AbsorbingWords.HasBoundedRankSupport (κ ≃ₐ[κ₀] κ) (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ) (Desingularization.AbsorbingWords.equivariantPerm P) n := by
    intro γ
    obtain ⟨A, h1, h2, h3⟩ := flatSupportBoundOfFibers k K κ₀ κ n t P hP (γ.1 (Desingularization.AbsorbingWords.FixingPairSubgroups.basePoint P)) (fun Q hQ => by
      obtain ⟨Q₀, h0, e0⟩ := (γ.1 (Desingularization.AbsorbingWords.FixingPairSubgroups.basePoint P)).2
      have hn : Desingularization.AbsorbingWords.IsNear Q₀ Q := Desingularization.AbsorbingWords.embeddingClass_eq_iff.1 (e0.symm.trans hQ.symm)
      exact hfib Q fun f => (hn.norm_eq f).trans (h0.norm_eq f)) (hfix γ)
    exact ⟨A, h1, h2, fun σ hσ => hact γ σ (h3 σ fun a ha => hσ ha)⟩
  refine ⟨hF, fun H hH => ?_⟩
  classical
  have hconn : ∀ j, Desingularization.AbsorbingWords.IsConnected (κ ≃ₐ[κ₀] κ) (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ) ((Desingularization.AbsorbingWords.FixingPairSubgroups.powSupCommutator p)^[j] H) := by
    intro j
    induction j with
    | zero => exact hH
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (Desingularization.AbsorbingWords.connectedSubgroupCommutatorPow κ _ _ hG _ n hF _ ih).2.2 p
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
      exact h2 σ σ' ((_root_.mem_fixingSubgroup_iff _).1 hσ) ((_root_.mem_fixingSubgroup_iff _).1 hσ')
  have hs : (Finset.univ.image t).card ≤ n := Finset.card_image_le.trans (by simp)
  have hbot : (Desingularization.AbsorbingWords.FixingPairSubgroups.powSupCommutator p)^[(Finset.univ.image t).card] H = ⊥ := by
    have hk := key (Finset.univ.image t)
    obtain ⟨A, g₀, hA, e⟩ := hconn (Finset.univ.image t).card
    rw [e] at hk ⊢
    have hall : ∀ γ ∈ Desingularization.AbsorbingWords.typeRatioSubgroup (κ ≃ₐ[κ₀] κ) A g₀, ∀ σ : κ ≃ₐ[κ₀] κ, (∀ a ∈ A, σ a = a) → σ • γ = γ := by
      intro γ hγ σ hσ
      obtain ⟨⟨γ', g⟩, hg, e'⟩ := hk (inv_mem hγ)
      have e'' : γ' = γ⁻¹ := e'
      subst e''
      have h0 : γ.1 (Desingularization.AbsorbingWords.FixingPairSubgroups.basePoint P) = g • Desingularization.AbsorbingWords.FixingPairSubgroups.basePoint P := by
        have h1 : γ.1.symm (g • Desingularization.AbsorbingWords.FixingPairSubgroups.basePoint P) = Desingularization.AbsorbingWords.FixingPairSubgroups.basePoint P := hg.2.1
        exact ((Equiv.symm_apply_eq _).1 h1).symm
      let Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ := (Desingularization.AbsorbingWords.FixingPairSubgroups.autHom g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp P
      have hQ : (γ.1 (Desingularization.AbsorbingWords.FixingPairSubgroups.basePoint P) : Desingularization.AbsorbingWords.EmbeddingClass k K (Desingularization.AbsorbingWords.RealHahnSeries κ)) = Desingularization.AbsorbingWords.embeddingClass Q := congrArg Subtype.val h0
      have hc := coeff_mem_closure_of_fixes_embeddingClass hP (hfib Q fun f => Desingularization.AbsorbingWords.FixingPairSubgroups.norm_autHom_apply g (P f))
        (fun g' hg' hf' => by rw [← hQ]; exact hfix γ g' hg' hf') (S := A) fun i δ => by
          have h2 : Q (t i) = P (t i) :=
            hg.2.2 (t i) (Finset.mem_coe.2 (Finset.mem_image_of_mem t (Finset.mem_univ i)))
          obtain ⟨c, hc⟩ := hP (t i) δ
          rw [h2, ← hc]
          exact Desingularization.AbsorbingWords.FixingPairSubgroups.algebraMap_mem_algebraicMatroid_closure A c
      refine hact γ σ ?_
      rw [hQ, Desingularization.AbsorbingWords.smul_embeddingClass]
      exact congrArg Desingularization.AbsorbingWords.embeddingClass (AlgHom.ext fun f => Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHom_apply_eq_self k σ fun δ => hσ _ (hA.1.closure ▸ hc f δ))
    obtain ⟨⟨y, hy⟩, -, -, h4, -⟩ := (Desingularization.AbsorbingWords.connectedHullGenericProperties κ _ _ hG _ n hF A g₀ hA).2 A hA subset_rfl
    rw [← h4 _ hy, eq_bot_iff]
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨_, ⟨σ, hσ, rfl⟩, _, ⟨σ', hσ', rfl⟩, rfl⟩
    rw [hall y hy.1 σ ((_root_.mem_fixingSubgroup_iff _).1 hσ), hall y hy.1 σ' ((_root_.mem_fixingSubgroup_iff _).1 hσ'),
      mul_inv_cancel]
    exact one_mem _
  obtain ⟨h1, h2⟩ := Desingularization.AbsorbingWords.FixingPairSubgroups.isSolvable_and_pow_eq_one_of_powSupCommutator_iterate_eq_bot p _ H hbot
  refine ⟨Desingularization.AbsorbingWords.nilpotent_of_solvable_primePow_exponent κ _ _ hG _ n hF p _ hp.out H hH h1 h2, fun h hh => ?_⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hs
  have e : p ^ n = p ^ (Finset.univ.image t).card * p ^ d := by rw [← pow_add, ← hd]
  rw [e, pow_mul, h2 h hh, one_pow]

end Desingularization.LogResolution.ThickLocalUniformization
