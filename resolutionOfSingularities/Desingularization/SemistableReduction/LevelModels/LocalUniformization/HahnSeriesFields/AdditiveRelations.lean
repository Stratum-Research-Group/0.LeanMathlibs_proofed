import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.IdentityComponent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdditiveCharacters

open Set Polynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ConnectedSubgroup
universe u v

namespace EuclideanComposition
variable {κ : Type*} {Γ : Type*} [Group Γ] [MulAction Γ κ] {M : Matroid κ}
  {G : Type*} [Group G] [MulDistribMulAction Γ G] {n : ℕ} {B : Set κ} {H : Subgroup G}

def genericFilter (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (hB : IsFiniteRankFlat M B) (o : IsConnectedOver Γ B H) :
    Filter (Additive H) where
  sets := {U | ∃ D, IsFiniteRankFlat M D ∧ B ⊆ D ∧ ∀ a : Additive H, IsGenericOver Γ M D H a.toMul.1 → a ∈ U}
  univ_sets := ⟨B, hB, subset_rfl, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨D, h1, h2, h3⟩ h => ⟨D, h1, h2, fun a ha => h (h3 a ha)⟩
  inter_sets := fun ⟨_, h1, h2, h3⟩ ⟨_, h1', h2', h3'⟩ =>
    have f := (h1.isRkFinite.union h1'.isRkFinite).closure
    ⟨_, isFiniteRankFlat_closure (h1.isRkFinite.union h1'.isRkFinite), h2.trans (subset_closure_of_subset hG.ground subset_union_left),
      fun a ha => ⟨h3 a ((o.mono hG hF hB h1 h2).isGenericOver_of_superset hG hF h1 f
        (subset_closure_of_subset hG.ground subset_union_left) ha), h3' a ((o.mono hG hF hB h1' h2').isGenericOver_of_superset hG hF
        h1' f (subset_closure_of_subset hG.ground subset_union_right) ha)⟩⟩

lemma genericFilter_neBot (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (hB : IsFiniteRankFlat M B) (o : IsConnectedOver Γ B H) :
    (genericFilter hG hF hB o).NeBot := Filter.forall_mem_nonempty_iff_neBot.1 fun _ ⟨D, h1, h2, h3⟩ => by
  obtain ⟨x, hx⟩ := (o.mono hG hF hB h1 h2).exists_isGenericOver hG hF h1
  exact ⟨Additive.ofMul ⟨x, hx.1⟩, h3 _ hx⟩

lemma genericFilter_tendsto_add (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (hB : IsFiniteRankFlat M B) (o : IsConnectedOver Γ B H)
    (c : Additive H) : Filter.Tendsto (· + c) (genericFilter hG hF hB o) (genericFilter hG hF hB o) := by
  rintro U ⟨D, h1, h2, h3⟩
  have f := h1.isRkFinite.union (isRkFinite_leastSupport hG hF c.toMul.1)
  have s : D ⊆ M.closure (D ∪ leastSupport Γ M c.toMul.1) := subset_closure_of_subset hG.ground subset_union_left
  refine ⟨_, isFiniteRankFlat_closure f, h2.trans s, fun a ha => h3 _
    ((o.mono hG hF hB h1 h2).isGenericOver_of_superset hG hF h1 f.closure s ⟨(a + c).toMul.2, ?_⟩)⟩
  exact (relRank_mul_right hG hF f.closure (subset_closure_of_subset hG.ground (subset_closure_of_subset hG.ground subset_union_right))
    a.toMul.1).trans ha.2

end EuclideanComposition

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EuclideanComposition Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

section
variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
  (p : ℕ) [Fact p.Prime] [CharP κ p] {ι : Type*} [Fintype ι]
  {C : Subgroup (Multiplicative (ι → κ))}

theorem exists_additive_relation_of_not_algebraicIndependent (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) {B : Set κ}
    (hB : IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) B) (o : IsConnectedOver (κ ≃ₐ[L] κ) B C)
    {x : Multiplicative (ι → κ)} (hx : IsGenericOver (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) B C x)
    {σ : Type*} [Fintype σ] (e : σ → ι)
    (hd : ¬ AlgebraicIndependent (matroidClosureField L B) fun j => x.toAdd (e j)) :
    ∃ χ : σ → κ[X], χ ≠ 0 ∧ ∀ c ∈ C, evalCharacter p χ (fun j => c.toAdd (e j)) = 0 := by
  have hG := algebraicMatroidIsHomogeneous L κ hinf
  have hF := hasBoundedSupport_pi (L := L) (κ := κ) (ι := ι)
  rw [algebraicIndependent_iff] at hd
  push Not at hd
  obtain ⟨P, hP, P0⟩ := hd
  have := genericFilter_neBot hG hF hB o
  obtain ⟨χ, h0, h⟩ := exists_evalCharacter_eq_zero_of_eventually_eval_eq_zero p (A := Additive C) (σ := σ)
    (AddMonoidHom.mk' (fun a j => a.toMul.1.toAdd (e j)) fun _ _ => rfl) (genericFilter hG hF hB o)
    (genericFilter_tendsto_add hG hF hB o) (P₀ := MvPolynomial.map (algebraMap (matroidClosureField L B) κ) P)
    (fun h => P0 (MvPolynomial.map_injective _ (algebraMap _ κ).injective (by simpa using h)))
    ⟨B, hB, subset_rfl, fun a ha => by
      obtain ⟨τ, hτ, e'⟩ := o.mem_typeOrbit_of_isGenericOver hG hF hB hx ha
      have key : ∀ Q : MvPolynomial σ (matroidClosureField L B),
          MvPolynomial.aeval (fun j => τ (x.toAdd (e j))) Q =
            τ (MvPolynomial.aeval (fun j => x.toAdd (e j)) Q) := fun Q => by
        induction Q using MvPolynomial.induction_on with
        | C a =>
          simp only [MvPolynomial.algHom_C]
          refine (mem_fixingSubgroup_iff.1 hτ _ ?_).symm
          exact ((coe_matroidClosureField B).trans hB.closure_eq).subset a.2
        | add a b ha hb => simp only [map_add, ha, hb]
        | mul_X a j ha => simp only [map_mul, ha, MvPolynomial.aeval_X]
      change MvPolynomial.eval (fun j => a.toMul.1.toAdd (e j)) _ = 0
      rw [← e', MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
      exact (key P).trans (by rw [hP, map_zero])⟩
  exact ⟨χ, h0, fun c hc => h (Additive.ofMul ⟨c, hc⟩)⟩

lemma eRk_union_range_of_algebraicIndependent {B : Set κ} {σ : Type*} [Fintype σ] {y : σ → κ}
    (h : AlgebraicIndependent (matroidClosureField L B) y) :
    (AlgebraicIndependent.matroid L κ).eRk (B ∪ range y) =
      (AlgebraicIndependent.matroid L κ).eRk B + Fintype.card σ := by
  rw [eRk_union_eq_eRk_add_eRk_matroidClosureField, (AlgebraicIndependent.matroid_indep_iff.2 h.to_subtype_range).eRk_eq_encard,
    ← image_univ, h.injective.encard_image]
  simp

theorem exists_additive_relation_of_genericDim_lt (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (hC : IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C) {σ : Type*}
    [Fintype σ] (e : σ → ι)
    (hd : genericDim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C < Fintype.card σ) :
    ∃ χ : σ → κ[X], χ ≠ 0 ∧ ∀ c ∈ C, evalCharacter p χ (fun j => c.toAdd (e j)) = 0 := by
  have hG := algebraicMatroidIsHomogeneous L κ hinf
  have hF := hasBoundedSupport_pi (L := L) (κ := κ) (ι := ι)
  obtain ⟨B, hB, -, o⟩ := exists_isConnectedOver_superset hG hF hC (.empty _)
  obtain ⟨x, hx⟩ := o.exists_isGenericOver hG hF hB
  refine exists_additive_relation_of_not_algebraicIndependent p hinf hB o hx e fun h => hd.not_ge ?_
  rw [← hx.2, relRank_pi]
  refine ENat.le_sub_of_add_le_left hB.isRkFinite.eRk_lt_top.ne ?_
  rw [← eRk_union_range_of_algebraicIndependent h, union_comm]
  exact (AlgebraicIndependent.matroid L κ).eRk_mono
    (union_subset_union_left _ (by rintro _ ⟨j, rfl⟩; exact ⟨e j, rfl⟩))

theorem exists_additive_relation_of_genericDim_lt_card (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (hC : IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C)
    (hd : genericDim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C < Fintype.card ι) :
    ∃ χ : ι → κ[X], χ ≠ 0 ∧ ∀ c ∈ C, evalCharacter p χ c.toAdd = 0 := exists_additive_relation_of_genericDim_lt p hinf hC id hd

lemma additivePolyMatrixHom_smul {ι' : Type*} {S : Set κ} {Φ : ι' → ι → κ[X]} (h : ∀ l i, CoeffsMem S (Φ l i))
    {σ : κ ≃ₐ[L] κ} (hσ : σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S) (z : Multiplicative (ι → κ)) :
    additivePolyMatrixHom p Φ (σ • z) = σ • additivePolyMatrixHom p Φ z :=
  multiplicative_pi_ext fun l => (apply_evalCharacter_of_coeffsMem p (h l) (f := (σ : κ →+* κ)) (mem_fixingSubgroup_iff.1 hσ) z.toAdd).symm

theorem IsConnectedSubgroup.map_additivePolyMatrixHom (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (hC : IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C) {ι' : Type*}
    [Finite ι'] (Φ : ι' → ι → κ[X]) :
    IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (C.map (additivePolyMatrixHom p Φ)) := by
  obtain ⟨S, fS, h⟩ := exists_isRkFinite_coeffsMem (L := L) fun x : ι' × ι => Φ x.1 x.2
  exact hC.map (algebraicMatroidIsHomogeneous L κ hinf) hasBoundedSupport_pi fS _
    fun σ hσ => additivePolyMatrixHom_smul p (fun l i => h (l, i)) hσ

theorem IsConnectedSubgroup.evalCharacter_eq_zero_of_finite (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (hC : IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C) (χ : ι → κ[X])
    (h : {t | ∃ c ∈ C, evalCharacter p χ c.toAdd = t}.Finite) : ∀ c ∈ C, evalCharacter p χ c.toAdd = 0 := by
  intro c hc
  have h1 := (connectedSubgroupDimMonotone κ (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
    (algebraicMatroidIsHomogeneous L κ hinf) _ _ hasBoundedSupport_pi _
    (hC.map_additivePolyMatrixHom p hinf fun _ : Unit => χ)).2.2
    ((h.image fun t => Multiplicative.ofAdd fun _ : Unit => t).subset (by
      rintro _ ⟨d, hd, rfl⟩; exact ⟨_, ⟨d, hd, rfl⟩, rfl⟩))
  have h2 : additivePolyMatrixHom p (fun _ : Unit => χ) c = 1 := by
    rw [← Subgroup.mem_bot, ← h1]; exact ⟨c, hc, rfl⟩
  exact congrArg (fun z => z.toAdd ()) h2

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
