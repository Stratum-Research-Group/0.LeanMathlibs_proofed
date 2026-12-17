import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.LocalModelGluing
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
namespace ExistsIdealSheafComapEqOverFinitePoints

theorem support_inf_le_sup {Y : Scheme.{u}} (I J : Y.IdealSheafData) :
    (I ⊓ J).support ≤ I.support ⊔ J.support := by
  rw [← Scheme.IdealSheafData.support_mul]
  apply Scheme.IdealSheafData.support_antitone
  exact le_inf (fun U => Ideal.mul_le_inf.trans inf_le_left)
    (fun U => Ideal.mul_le_inf.trans inf_le_right)

theorem support_finsetInf_subset_biUnion {Y : Scheme.{u}} {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (a : ι → Y.IdealSheafData) :
    ((T.inf a).support : Set Y) ⊆ ⋃ t ∈ T, ((a t).support : Set Y) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert t T ht ih =>
    rw [Finset.inf_insert]
    intro y hy
    have h2 := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsIdealSheafComapEqOverFinitePoints.support_inf_le_sup (a t) (T.inf a) hy
    rw [← SetLike.mem_coe, TopologicalSpace.Closeds.coe_sup] at h2
    rw [Finset.set_biUnion_insert]
    rcases h2 with h | h
    · exact Or.inl h
    · exact Or.inr (ih h)

theorem comap_inf_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (I J : Y.IdealSheafData) : (I ⊓ J).comap f = I.comap f ⊓ J.comap f := by
  ext U : 2
  simp [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.comap_inf]

theorem comap_eq_top_of_forall_not_mem_support {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData)
    (h : ∀ x, f x ∉ I.support) : I.comap f = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap]
  ext x
  simp [h x]

end ExistsIdealSheafComapEqOverFinitePoints

theorem existsIdealSheafComapEqOverFinitePoints : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsIdealSheafComapEqOverFinitePoints.{u} := by
  classical
  intro B Y h T a' hcl hsupp
  refine ⟨T.inf a', ?_, ?_⟩
  · intro y hy
    have hmem := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsIdealSheafComapEqOverFinitePoints.support_finsetInf_subset_biUnion T a' hy
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨t, ht, hyt⟩ := hmem
    rw [hsupp t ht y hyt]
    exact ht
  · intro t ht
    set R := (T.erase t).inf a' with hR
    have hT : T.inf a' = a' t ⊓ R := by
      conv_lhs => rw [← Finset.insert_erase ht]
      rw [Finset.inf_insert]
    let O : Y.Opens := ⟨(R.support : Set Y)ᶜ, R.support.isClosed.isOpen_compl⟩
    have hrange : Set.range (Limits.pullback.fst h (B.fromSpecStalk t)) ⊆ (O : Set Y) := by
      intro y hy hyR
      have hsp : h y ⤳ t := by
        rw [Scheme.Pullback.range_fst, Scheme.range_fromSpecStalk] at hy
        exact hy
      have hmem := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsIdealSheafComapEqOverFinitePoints.support_finsetInf_subset_biUnion (T.erase t) a' hyR
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨t', ht', hyt'⟩ := hmem
      have ht'T := Finset.mem_of_mem_erase ht'
      have hne := Finset.ne_of_mem_erase ht'
      rw [hsupp t' ht'T y hyt'] at hsp
      exact hne (hsp.mem_closed (hcl t' ht'T) rfl).symm
    let l := IsOpenImmersion.lift O.ι (Limits.pullback.fst h (B.fromSpecStalk t))
      (by rw [Scheme.Opens.range_ι]; exact hrange)
    have hl : l ≫ O.ι = Limits.pullback.fst h (B.fromSpecStalk t) :=
      IsOpenImmersion.lift_fac _ _ _
    rw [hT, ← hl, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
      Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsIdealSheafComapEqOverFinitePoints.comap_inf_of_isOpenImmersion, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsIdealSheafComapEqOverFinitePoints.comap_eq_top_of_forall_not_mem_support O.ι R ?_, inf_top_eq]
    intro x hx
    exact x.2 hx

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
