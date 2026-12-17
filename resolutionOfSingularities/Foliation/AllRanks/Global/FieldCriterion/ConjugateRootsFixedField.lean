import Foliation.AllRanks.Global.FieldCriterion.AutomorphismExtension

noncomputable section

namespace Foliation.AllRanks.Global.FieldCriterion

open Polynomial IntermediateField

theorem exists_algEquiv_apply_eq_of_mem_aroots {K E : Type*} [Field K] [Field E] [Algebra K E] [IsAlgClosed E] {x x' : E}
    (hx : IsIntegral K x) (hx' : x' ∈ (minpoly K x).aroots E) : ∃ σ : E ≃ₐ[K] E, σ x = x' := by
  have : FiniteDimensional K K⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
  have : Algebra.IsAlgebraic K K⟮x⟯ := Algebra.IsAlgebraic.of_finite K K⟮x⟯
  obtain ⟨σ, hσ⟩ := exists_algEquiv_extending K⟮x⟯ ((IntermediateField.algHomAdjoinIntegralEquiv K hx).symm ⟨x', hx'⟩)
  refine ⟨σ, ?_⟩
  have := hσ (IntermediateField.AdjoinSimple.gen K x)
  rw [IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen] at this
  simpa using this

theorem mem_adjoin_of_forall_algEquiv_apply_eq {F E : Type*} [Field F] [Field E] [Algebra F E] [CharZero F] [IsAlgClosed E] {θ y : E}
    (hy : IsIntegral F y) (h : ∀ σ : E ≃ₐ[F] E, σ θ = θ → σ y = y) :
    y ∈ IntermediateField.adjoin F {θ} := by
  classical
  set K : IntermediateField F E := IntermediateField.adjoin F {θ} with hK
  by_contra hyK
  have hyi : IsIntegral K y := hy.tower_top
  have h2 : 2 ≤ (minpoly K y).natDegree := by
    rw [minpoly.two_le_natDegree_iff hyi]
    rintro ⟨z, hz⟩
    exact hyK (hz ▸ z.2)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hsep : (minpoly K y).Separable := (minpoly.irreducible hyi).separable
  have hspl := IsAlgClosed.splits ((minpoly K y).map (algebraMap K E))
  have hnd : ((minpoly K y).aroots E).Nodup := nodup_roots hsep.map
  have hcard : ((minpoly K y).aroots E).card = (minpoly K y).natDegree := by
    rw [← hspl.natDegree_eq_card_roots, natDegree_map]
  have hmem : y ∈ (minpoly K y).aroots E := mem_aroots'.2
    ⟨(Polynomial.map_ne_zero_iff (algebraMap K E).injective).2 (minpoly.ne_zero hyi), minpoly.aeval K y⟩
  have hc : 0 < (((minpoly K y).aroots E).erase y).card := by
    rw [Multiset.card_erase_of_mem hmem, Nat.pred_eq_sub_one]; omega
  obtain ⟨y', hy'⟩ := Multiset.card_pos_iff_exists_mem.1 hc
  obtain ⟨hne, hy'r⟩ := (Multiset.Nodup.mem_erase_iff hnd).1 hy'
  obtain ⟨σ, hσ⟩ := exists_algEquiv_apply_eq_of_mem_aroots hyi hy'r
  have hθ : (σ.restrictScalars F) θ = θ := by
    have e : θ = algebraMap K E ⟨θ, IntermediateField.mem_adjoin_simple_self F θ⟩ := rfl
    rw [AlgEquiv.restrictScalars_apply, e, σ.commutes]
  have := h (σ.restrictScalars F) hθ
  rw [AlgEquiv.restrictScalars_apply, hσ] at this
  exact hne this

theorem aeval_derivative_minpoly_mem_of_sub_conj_mem {F E : Type*} [Field F] [Field E] [Algebra F E] [CharZero F] [IsAlgClosed E] {θ : E}
    (hθ : IsIntegral F θ) (T : Set E) (h1 : (1 : E) ∈ T) (hmul : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T)
    (h : ∀ σ : E ≃ₐ[F] E, σ θ ≠ θ → θ - σ θ ∈ T) :
    Polynomial.aeval θ (Polynomial.derivative (minpoly F θ)) ∈ T := by
  classical
  have hsep : (minpoly F θ).Separable := (minpoly.irreducible hθ).separable
  have hspl := IsAlgClosed.splits ((minpoly F θ).map (algebraMap F E))
  have hmon : ((minpoly F θ).map (algebraMap F E)).Monic := (minpoly.monic hθ).map _
  have hmem : θ ∈ (minpoly F θ).aroots E := mem_aroots.2 ⟨minpoly.ne_zero hθ, minpoly.aeval F θ⟩
  have hnd : ((minpoly F θ).aroots E).Nodup := nodup_roots hsep.map
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map,
    hspl.eval_root_derivative hmon hmem]
  refine Multiset.prod_induction _ _ (fun a b ha hb => hmul a ha b hb) h1 ?_
  intro z hz
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz
  obtain ⟨hne, har⟩ := (Multiset.Nodup.mem_erase_iff hnd).1 ha
  obtain ⟨σ, hσ⟩ := exists_algEquiv_apply_eq_of_mem_aroots hθ har
  have := h σ (by rw [hσ]; exact hne)
  rwa [hσ] at this

end Foliation.AllRanks.Global.FieldCriterion
