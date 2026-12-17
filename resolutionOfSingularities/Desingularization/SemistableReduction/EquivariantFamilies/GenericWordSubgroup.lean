import Desingularization.SemistableReduction.EquivariantFamilies.AdditiveCoverTransport
import Desingularization.HahnEmbedding.ClosureMembership
open Set Polynomial

namespace Desingularization.SemistableReduction.EquivariantActions.FiberGroupConjugation
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid
universe u v

section
variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ]

theorem isGenericTupleOver_of_subset {B B₂ : Set κ} (hB : B ⊆ B₂) (fB₂ : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).IsRkFinite B₂) {N : ℕ}
    {α : Fin N → κ} (h : Desingularization.AbsorbingWords.IsGenericTupleOver L B₂ α) : Desingularization.AbsorbingWords.IsGenericTupleOver L B α := by
  have h1 := (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk_submod (B ∪ range α) B₂
  have h2 : (B ∪ range α) ∪ B₂ = B₂ ∪ range α := by
    ext; simp only [mem_union]; have := @hB; tauto
  have h3 : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk B ≤ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk ((B ∪ range α) ∩ B₂) :=
    (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk_mono (subset_inter subset_union_left hB)
  rw [h2, h, add_comm] at h1
  have h4 : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk B + N ≤ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk (B ∪ range α) := by
    have h5 : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk B + N + (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk B₂ ≤
        (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk (B ∪ range α) + (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk B₂ := by
      calc _ = (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk B + ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk B₂ + N) := by
            rw [add_assoc, add_comm (N : ℕ∞)]
        _ ≤ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk ((B ∪ range α) ∩ B₂) + ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk B₂ + N) := add_le_add h3 le_rfl
        _ ≤ _ := by rw [add_comm]; exact h1
    exact (ENat.add_le_add_iff_right (Matroid.eRk_ne_top_iff.2 fB₂)).1 h5
  refine le_antisymm ?_ h4
  exact ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk_union_le_eRk_add_eRk _ _).trans (add_le_add le_rfl (eRk_range_le _ α))

end

section
variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ]
  {G : Type*} [Group G] {N : ℕ}

def genericWordSubgroup (L : Type*) [Field L] [Algebra L κ] (B : Set κ) (h : (Fin N → κ) → κ → G) :
    Subgroup G :=
  Subgroup.closure {g | ∃ α s, Desingularization.AbsorbingWords.IsGenericTupleOver L B α ∧ g = h α s}

theorem genericWordSubgroup_anti {h : (Fin N → κ) → κ → G} {B B₂ : Set κ} (hB : B ⊆ B₂)
    (fB₂ : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).IsRkFinite B₂) : genericWordSubgroup L B₂ h ≤ genericWordSubgroup L B h :=
  (Subgroup.closure_le _).2 fun _ ⟨α, s, hα, e⟩ =>
    Subgroup.subset_closure ⟨α, s, isGenericTupleOver_of_subset hB fB₂ hα, e⟩

theorem isGenericTupleOver_map_of_fixes {B : Set κ} {σ : κ ≃ₐ[L] κ} (hσ : ∀ x ∈ B, σ x = x) {α : Fin N → κ}
    (h : Desingularization.AbsorbingWords.IsGenericTupleOver L B α) : Desingularization.AbsorbingWords.IsGenericTupleOver L B fun i => σ (α i) := by
  have e1 : B ∪ range (fun i => σ (α i)) = σ '' (B ∪ range α) := by
    rw [image_union, ← range_comp]
    congr 1
    ext x; exact ⟨fun hx => ⟨x, hx, hσ x hx⟩, fun ⟨y, hy, e⟩ => by rw [← e, hσ y hy]; exact hy⟩
  have e2 : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk (σ '' (B ∪ range α)) = (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).eRk (B ∪ range α) :=
    Desingularization.AbsorbingWords.AlgebraicClosureMatroid.eRk_image_of_injective σ.toAlgHom σ.injective _
  rw [Desingularization.AbsorbingWords.IsGenericTupleOver, e1, e2]
  exact h

variable [MulDistribMulAction (κ ≃ₐ[L] κ) G]

theorem smul_mem_genericWordSubgroup {h : (Fin N → κ) → κ → G}
    (hh : ∀ (σ : κ ≃ₐ[L] κ) α s, Desingularization.AbsorbingWords.IsGenericTupleOver L ∅ α → σ • h α s = h (fun i => σ (α i)) (σ s))
    {B : Set κ} (fB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).IsRkFinite B) {σ : κ ≃ₐ[L] κ} (hσ : ∀ x ∈ B, σ x = x) {g : G}
    (hg : g ∈ genericWordSubgroup L B h) : σ • g ∈ genericWordSubgroup L B h := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨α, s, hα, rfl⟩ := hx
    rw [hh σ α s (isGenericTupleOver_empty_of_isGenericTupleOver L fB hα)]
    exact Subgroup.subset_closure ⟨_, _, isGenericTupleOver_map_of_fixes hσ hα, rfl⟩
  | one => rw [smul_one]; exact one_mem _
  | mul x y _ _ hx hy => rw [smul_mul']; exact mul_mem hx hy
  | inv x _ hx => rw [smul_inv']; exact inv_mem hx

variable [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP κ p] {e : ℕ}
  {h : (Fin N → κ) → κ → G} {Θ : (Fin e → κ) → G}

theorem genericWordSubgroup_eq_range (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).IsRkFinite univ)
    (hh : ∀ (σ : κ ≃ₐ[L] κ) α s, Desingularization.AbsorbingWords.IsGenericTupleOver L ∅ α → σ • h α s = h (fun i => σ (α i)) (σ s))
    (hΘ : ∀ (σ : κ ≃ₐ[L] κ) s, σ • Θ s = Θ fun i => σ (s i))
    (hF : Desingularization.AbsorbingWords.IsAdditiveCover p L h Θ) {B : Set κ} (fB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).IsRkFinite B) :
    (genericWordSubgroup L B h : Set G) = range Θ := by
  apply subset_antisymm
  · rw [hF.onto]
    exact genericWordSubgroup_anti (empty_subset B) fB
  have h0 : Θ 0 = 1 := by
    have h1 := hF.add 0 0
    rw [add_zero] at h1
    exact mul_eq_left.1 h1.symm
  let T : Multiplicative (Fin e → κ) →* G :=
    { toFun := fun z => Θ z.toAdd, map_one' := h0, map_mul' := fun x y => hF.add _ _ }
  let K : Subgroup (Multiplicative (Fin e → κ)) := (genericWordSubgroup L B h).comap T
  have hC := Desingularization.AbsorbingWords.isConnected_identityComponent (Desingularization.AbsorbingWords.algebraicMatroidGeometry L κ hinf) Desingularization.AbsorbingWords.hasBoundedRankSupport_pi K
  have key : ∀ χ : Fin e → κ[X],
      (∀ c ∈ Desingularization.AbsorbingWords.identityComponent (κ ≃ₐ[L] κ) (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ) K, Desingularization.AbsorbingWords.characterEval p χ c.toAdd = 0) → χ = 0 := by
    intro χ hχ
    by_contra hχ0
    obtain ⟨C, fC, hCχ⟩ := Desingularization.AbsorbingWords.exists_isRkFinite_coeffsMem (L := L) χ
    set B₂ := (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).closure (B ∪ C) with hB₂def
    have fB₂ : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).IsRkFinite B₂ := (fB.union fC).closure
    have hB₂ : Desingularization.AbsorbingWords.IsFiniteRankFlat (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ) B₂ := ⟨Matroid.isFlat_closure _, fB₂⟩
    have sub : B ∪ C ⊆ B₂ := (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).subset_closure _ (subset_univ _)
    have hχB : ∀ i, Desingularization.AbsorbingWords.CoeffsMem B₂ (χ i) := fun i n => sub (Or.inr (hCχ i n))
    let K₂ : Subgroup (Multiplicative (Fin e → κ)) := (genericWordSubgroup L B₂ h).comap T
    have hK₂K : K₂ ≤ K := Subgroup.comap_mono (genericWordSubgroup_anti (subset_union_left.trans sub) fB₂)
    have h0' : ∀ c ∈ Desingularization.AbsorbingWords.identityComponent (κ ≃ₐ[L] κ) (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ) K₂, Desingularization.AbsorbingWords.characterEval p χ c.toAdd = 0 :=
      fun c hc => hχ c (Desingularization.AbsorbingWords.identityComponent_mono hK₂K hc)
    have hK : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B₂, ∀ x ∈ K₂, σ • x ∈ K₂ := by
      intro σ hσ x hx
      change Θ (σ • x).toAdd ∈ genericWordSubgroup L B₂ h
      have e1 : (σ • x).toAdd = fun i => σ (x.toAdd i) := rfl
      rw [e1, ← hΘ]
      exact smul_mem_genericWordSubgroup hh fB₂ (fun y hy => Desingularization.AbsorbingWords.mem_fixingSubgroup_iff.1 hσ y hy) hx
    obtain ⟨β, hβ⟩ := Desingularization.AbsorbingWords.TwistedCharacterCombination.exists_isGenericTupleOver hinf fB₂ N
    obtain ⟨t, ht⟩ := Desingularization.AbsorbingWords.exists_notMem_closure hinf (fB₂.union (Desingularization.AbsorbingWords.isRkFinite_range_of_finite (L := L) β))
    obtain ⟨z, hz⟩ : h β t ∈ range Θ := by
      rw [hF.onto]
      exact Subgroup.subset_closure ⟨β, t, isGenericTupleOver_empty_of_isGenericTupleOver L fB₂ hβ, rfl⟩
    have hzK : Multiplicative.ofAdd z ∈ K₂ := by
      change Θ z ∈ genericWordSubgroup L B₂ h
      rw [hz]
      exact Subgroup.subset_closure ⟨β, t, hβ, rfl⟩
    have hm := Desingularization.AbsorbingWords.TwistedCharacterCombination.characterEval_mem_of_isFiniteRankFlat p hB₂ hK hχB h0' hzK
    have cl0 : ∀ {x : κ}, IsAlgebraic L x → x ∈ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).closure (B₂ ∪ range β) :=
      fun hx => Desingularization.AbsorbingWords.TwistedCharacterCombination.mem_closure_of_isAlgebraic hx
    have key := hF.characterDegree B₂ hB₂ χ hχ0 hχB β hβ _ rfl t z ht hz 0 1
      (fun n => by rw [coeff_zero]; exact cl0 isAlgebraic_zero)
      (fun n => by
        rw [coeff_one]
        split_ifs
        · exact cl0 isAlgebraic_one
        · exact cl0 isAlgebraic_zero)
      one_ne_zero
      (by
        rw [Desingularization.AbsorbingWords.additivePolyEval_zero_left, Desingularization.AbsorbingWords.additivePolyEval_one, zero_add]
        exact (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid L κ).mem_closure_of_mem (Or.inl hm) (subset_univ _))
    exact key.1 rfl
  rintro _ ⟨z, rfl⟩
  have hz := Desingularization.AbsorbingWords.connectedVectorSubgroupEqZeroLocus L κ p hinf (Fin e) _ hC z fun χ hχ => by rw [key χ hχ, Desingularization.AbsorbingWords.characterEval_zero_left]
  exact Desingularization.AbsorbingWords.identityComponent_le K hz

end

end Desingularization.SemistableReduction.EquivariantActions.FiberGroupConjugation
