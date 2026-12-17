import Desingularization.SemistableReduction.OrthonormalFrames.LinearDisjointTensorInclusion
open scoped TensorProduct IntermediateField

namespace Desingularization.SemistableReduction.AffinoidFrames.LinearDisjointness

section
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

theorem linearDisjoint_restrictScalars_of_tower (A L : IntermediateField k Ω) (M : IntermediateField L Ω)
    (H1 : A.LinearDisjoint L) (H2 : (IntermediateField.adjoin L (A : Set Ω)).LinearDisjoint M) :
    A.LinearDisjoint (M.restrictScalars k) := by
  let a := Module.Basis.ofVectorSpace k A
  apply IntermediateField.LinearDisjoint.of_basis_left a
  have h1 : LinearIndependent L (A.val ∘ a) := H1.linearIndependent_left a.linearIndependent
  let AL := IntermediateField.adjoin L (A : Set Ω)
  let a' : _ → AL := fun i => ⟨a i, IntermediateField.subset_adjoin _ _ (a i).2⟩
  have h2 : LinearIndependent L a' := by
    apply LinearIndependent.of_comp AL.val.toLinearMap
    exact h1
  have h3 := H2.linearIndependent_left h2
  rw [linearIndependent_iff'] at h3 ⊢
  intro s g hg i hi
  have e1 : ∑ j ∈ s, (g j : Ω) * (a j : Ω) = 0 := by
    rw [← hg]; rfl
  have e2 := h3 s (fun j => ⟨(g j : Ω), (g j).2⟩) (by
    rw [← e1]; rfl) i hi
  exact Subtype.ext (congrArg Subtype.val e2)

open Polynomial in
theorem algebraMap_coeff_mem_of_roots_mem [IsAlgClosed Ω] (S : IntermediateField k Ω) {R : Type*} [Field R]
    [Algebra R Ω] (q : R[X]) (hq : q.Monic)
    (hr : ∀ r ∈ (q.map (algebraMap R Ω)).roots, r ∈ S) (n : ℕ) :
    algebraMap R Ω (q.coeff n) ∈ S := by
  set Q := q.map (algebraMap R Ω)
  have hQ : (Q.roots.map fun a => X - C a).prod = Q :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hq.map _) IsAlgClosed.card_roots_eq_natDegree
  have hl : Q ∈ lifts (algebraMap S Ω) := by
    rw [← hQ]
    apply Subsemiring.multiset_prod_mem
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
    exact (mem_lifts _).mpr ⟨X - C ⟨a, hr a ha⟩, by simp⟩
  obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts _).mp hl n
  rw [← Polynomial.coeff_map]
  change Q.coeff n ∈ S
  rw [← hc]
  exact c.2

open Polynomial in
theorem linearDisjoint_adjoin_simple_of_isSeparable [IsAlgClosed Ω] (A : IntermediateField k Ω)
    (hsep : ∀ a ∈ A, IsSeparable k a → a ∈ (⊥ : IntermediateField k Ω)) {θ : Ω}
    (hθ : IsSeparable k θ) : A.LinearDisjoint k⟮θ⟯ := by
  have hint : IsIntegral k θ := hθ.isIntegral
  have hqint : IsIntegral A θ := hint.tower_top
  set q := minpoly A θ with hq
  have hdvd : q ∣ (minpoly k θ).map (algebraMap k A) := minpoly.dvd_map_of_isScalarTower k A θ
  have hdvd' : q.map (algebraMap A Ω) ∣ (minpoly k θ).map (algebraMap k Ω) := by
    have := Polynomial.map_dvd (algebraMap A Ω) hdvd
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this
  have hroots : ∀ r ∈ (q.map (algebraMap A Ω)).roots, r ∈ separableClosure k Ω := by
    intro r hr
    rw [mem_separableClosure_iff]
    have h1 := (Polynomial.mem_roots'.mp hr).2
    have h2 : aeval r (minpoly k θ) = 0 := by
      rw [← Polynomial.eval_map_algebraMap]
      exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd' h1
    have h3 : minpoly k r = minpoly k θ :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) h2 (minpoly.monic hint)).symm
    unfold IsSeparable
    rw [h3]; exact hθ
  have hc : ∀ n, ((q.coeff n : A) : Ω) ∈ (⊥ : IntermediateField k Ω) := by
    intro n
    exact hsep _ (q.coeff n).2
      ((mem_separableClosure_iff).mp (algebraMap_coeff_mem_of_roots_mem _ q (minpoly.monic hqint) hroots n))
  have hl : q ∈ lifts (algebraMap k A) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp (hc n)
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨g, hgq, hgdeg, hgm⟩ := lifts_and_natDegree_eq_and_monic hl (minpoly.monic hqint)
  have hgθ : aeval θ g = 0 := by
    rw [← Polynomial.aeval_map_algebraMap A, hgq]
    exact minpoly.aeval A θ
  have hdeg : q.natDegree = (minpoly k θ).natDegree := by
    apply le_antisymm
    · have := Polynomial.natDegree_le_of_dvd hdvd
        ((Polynomial.map_ne_zero_iff (algebraMap k A).injective).mpr (minpoly.ne_zero hint))
      rwa [Polynomial.natDegree_map] at this
    · rw [← hgdeg]
      exact Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero k θ hgm.ne_zero hgθ)
  let pb := IntermediateField.adjoin.powerBasis hint
  apply IntermediateField.LinearDisjoint.of_basis_right pb.basis
  have hli := linearIndependent_pow (K := A) θ
  have hdim : pb.dim = q.natDegree := by rw [hdeg]; rfl
  have := hli.comp (Fin.cast hdim) (Fin.cast_injective hdim)
  convert this using 1
  all_goals first
    | rfl
    | (funext i; simp [pb, PowerBasis.coe_basis])

theorem linearDisjoint_of_forall_finset_adjoin (A M : IntermediateField k Ω)
    (h : ∀ T : Finset Ω, (T : Set Ω) ⊆ M →
      A.LinearDisjoint (IntermediateField.adjoin k (T : Set Ω))) : A.LinearDisjoint M := by
  classical
  let b := Module.Basis.ofVectorSpace k M
  apply IntermediateField.LinearDisjoint.of_basis_right b
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let T : Finset Ω := s.image (fun i => (b i : Ω))
  have hT : (T : Set Ω) ⊆ M := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact (b i).2
  let E := IntermediateField.adjoin k (T : Set Ω)
  let b' : s → E := fun i => ⟨b i, IntermediateField.subset_adjoin _ _
    (Finset.mem_image_of_mem _ i.2)⟩
  have hb' : LinearIndependent k b' := by
    have h1 : LinearIndependent k (M.val.toLinearMap ∘ (b ∘ (Subtype.val : s → _))) :=
      (b.linearIndependent.comp _ Subtype.val_injective).map' M.val.toLinearMap
        (LinearMap.ker_eq_bot.mpr M.val.injective)
    have e2 : E.val.toLinearMap ∘ b' = M.val.toLinearMap ∘ (b ∘ (Subtype.val : s → _)) := by
      funext i; rfl
    rw [← e2] at h1
    exact LinearIndependent.of_comp _ h1
  have h3 := (h T hT).linearIndependent_right hb'
  have e : (M.val ∘ b) ∘ (Subtype.val : s → _) = E.val ∘ b' := by
    funext i; rfl
  rw [e]
  exact h3

theorem linearDisjoint_separableClosure_of_primary [IsAlgClosed Ω] (A : IntermediateField k Ω)
    (hsep : ∀ a ∈ A, IsSeparable k a → a ∈ (⊥ : IntermediateField k Ω)) :
    A.LinearDisjoint (separableClosure k Ω) := by
  apply linearDisjoint_of_forall_finset_adjoin
  intro T hT
  set E := IntermediateField.adjoin k (T : Set Ω)
  have hTs : ∀ x ∈ (T : Set Ω), IsSeparable k x := fun x hx => hT hx
  have : FiniteDimensional k E :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (hTs x hx).isIntegral
  have : Algebra.IsSeparable k E :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable k Ω).mpr hTs
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k E
  have hE : k⟮(α : Ω)⟯ = E := by
    have := congrArg (IntermediateField.lift (F := E)) hα
    rwa [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] at this
  have hαs : IsSeparable k (α : Ω) := by
    have hle : E ≤ separableClosure k Ω := IntermediateField.adjoin_le_iff.mpr hT
    exact hle α.2
  rw [← hE]
  exact linearDisjoint_adjoin_simple_of_isSeparable A hsep hαs

open IntermediateField.algebraAdjoinAdjoin in
theorem linearDisjoint_adjoin_of_algebraicIndependent (B : IntermediateField k Ω) {ι : Type*} (y : ι → Ω)
    (hy : AlgebraicIndependent B y) :
    (IntermediateField.adjoin k (Set.range y)).LinearDisjoint B := by
  let b := Module.Basis.ofVectorSpace k B
  apply IntermediateField.LinearDisjoint.of_basis_right b
  have h1 := (linearDisjoint_algebraAdjoin_of_algebraicIndependent B.toSubalgebra y hy).linearIndependent_right_of_flat b.linearIndependent
  exact h1.localization (IntermediateField.adjoin k (Set.range y))
    (nonZeroDivisors (Algebra.adjoin k (Set.range y)))

end
end Desingularization.SemistableReduction.AffinoidFrames.LinearDisjointness
