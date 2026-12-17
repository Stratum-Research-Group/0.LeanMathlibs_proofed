import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TorusTorsor
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {K₁ : Type u} [Field K₁] (r : ℕ)

abbrev RationalFunctionField := FractionRing (MvPolynomial (Fin r) K₁)

noncomputable def indeterminate (i : Fin r) : RationalFunctionField (K₁ := K₁) r := algebraMap (MvPolynomial (Fin r) K₁) _ (MvPolynomial.X i)

theorem algebraicIndependent_indeterminate : AlgebraicIndependent K₁ (indeterminate (K₁ := K₁) r) := by
  have h := (MvPolynomial.algebraicIndependent_X (Fin r) K₁)
  have hi : Function.Injective (IsScalarTower.toAlgHom K₁ (MvPolynomial (Fin r) K₁) (RationalFunctionField (K₁ := K₁) r)) :=
    IsFractionRing.injective _ _
  have e : indeterminate (K₁ := K₁) r = ⇑(IsScalarTower.toAlgHom K₁ (MvPolynomial (Fin r) K₁) (RationalFunctionField (K₁ := K₁) r)) ∘
      MvPolynomial.X := by
    funext i; simp [indeterminate]
  rw [e]; exact h.map' hi

theorem adjoin_range_indeterminate_eq_top : IntermediateField.adjoin K₁ (Set.range (indeterminate (K₁ := K₁) r)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin r) K₁) y
  have key : ∀ p : MvPolynomial (Fin r) K₁, algebraMap (MvPolynomial (Fin r) K₁) (RationalFunctionField (K₁ := K₁) r) p ∈
      IntermediateField.adjoin K₁ (Set.range (indeterminate (K₁ := K₁) r)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact IntermediateField.algebraMap_mem _ c
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  exact div_mem (key a) (key b)

theorem faithfulSMul_rationalFunctionField {Λ : Type u} [CommRing Λ] [Algebra Λ K₁] [FaithfulSMul Λ K₁] :
    FaithfulSMul Λ (RationalFunctionField (K₁ := K₁) r) := by
  rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq Λ K₁]
  exact (algebraMap K₁ _).injective.comp (FaithfulSMul.algebraMap_injective Λ K₁)
end

section
variable {ι : Type*} {K L : Type u} [Field K] [Field L] [Algebra K L]

theorem algebraicIndependent_div_algebraMap {v : ι → L} (hv : AlgebraicIndependent K v) (c : ι → K) (hc : ∀ i, c i ≠ 0) :
    AlgebraicIndependent K (fun i => v i / algebraMap K L (c i)) := by
  rw [algebraicIndependent_iff_injective_aeval] at hv ⊢
  let φ : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
    MvPolynomial.aeval (fun i => MvPolynomial.C (c i)⁻¹ * MvPolynomial.X i)
  let ψ : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
    MvPolynomial.aeval (fun i => MvPolynomial.C (c i) * MvPolynomial.X i)
  have hψφ : ψ.comp φ = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [φ, ψ, AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, AlgHom.id_apply, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ (hc i),
      MvPolynomial.C_1, one_mul]
  have hcomp : MvPolynomial.aeval (fun i => v i / algebraMap K L (c i)) = (MvPolynomial.aeval v).comp φ := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [φ, AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C, div_eq_mul_inv,
      map_inv₀, mul_comm]
  rw [hcomp]
  refine hv.comp (fun a b h => ?_)
  have e : ∀ p, ψ (φ p) = p := fun p => by rw [← AlgHom.comp_apply, hψφ]; rfl
  have := congrArg ψ h
  change ψ (φ a) = ψ (φ b) at this
  rwa [e, e] at this

theorem adjoin_range_div_algebraMap_eq_top {v : ι → L} (hv : IntermediateField.adjoin K (Set.range v) = ⊤) (c : ι → K)
    (hc : ∀ i, c i ≠ 0) : IntermediateField.adjoin K (Set.range (fun i => v i / algebraMap K L (c i))) = ⊤ := by
  rw [eq_top_iff, ← hv, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  have : v i = v i / algebraMap K L (c i) * algebraMap K L (c i) := by
    rw [div_mul_cancel₀]; exact (map_ne_zero _).2 (hc i)
  rw [this]
  exact mul_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) (IntermediateField.algebraMap_mem _ _)
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem dominates_refl (R : Subalgebra Λ K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem spanIn_unit_mul {R : Subalgebra Λ K} {u g : K} (hu : u ∈ R) (hu' : u⁻¹ ∈ R) (h0 : u ≠ 0) :
    spanIn R {u * g} = spanIn R {g} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    have : u * g = (⟨u, hu⟩ : R) • g := rfl
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    have : g = (⟨u⁻¹, hu'⟩ : R) • (u * g) := by
      show g = u⁻¹ * (u * g); rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
    have hmem : (⟨u⁻¹, hu'⟩ : R) • (u * g) ∈ Submodule.span R {u * g} :=
      Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    rwa [← this] at hmem

theorem setOf_exists_dominates_mem_eq [FaithfulSMul Λ K] (hv : VarietyProperties Λ) {X : PointSpace Λ K} (hX : IsNormalVariety X) {S : Subalgebra Λ K}
    (hS : S ∈ X) (hloc : IsLocalSubalgebra S) (J : IdealSheaf Λ K) : {f | ∃ R ∈ X, Dominates S R ∧ f ∈ J R} = J S := by
  ext f; constructor
  · rintro ⟨R, hR, hd, hf⟩; rwa [hv.dom_eq hX hR hS hloc hd (dominates_refl S)] at hf
  · intro hf; exact ⟨S, hS, dominates_refl S, hf⟩

theorem isStrictNormalCrossingsPrincipal_congr {J J' : IdealSheaf Λ K} {R : Subalgebra Λ K} (h : J R = J' R) (hs : IsStrictNormalCrossingsPrincipal J R) : IsStrictNormalCrossingsPrincipal J' R := by
  unfold IsStrictNormalCrossingsPrincipal IsSncAt at *; rw [← h]; exact hs

theorem isLogRegular_of_isStrictNormalCrossingsPrincipal {J : IdealSheaf Λ K} {R : Subalgebra Λ K} (h : IsStrictNormalCrossingsPrincipal J R) : IsLogRegular J R := ⟨h.1.choose⟩

theorem exists_prod_pow_mem_piece {j r : ℕ} (G : TorusGrading Λ K j) (y : Fin r → K) (a : Fin r → ℕ) (hy : ∀ i, ∃ l, y i ∈ G.pc l) :
    ∃ l, ∏ i, y i ^ a i ∈ G.pc l := by
  have hpow : ∀ (z : K) (n : ℕ), (∃ l, z ∈ G.pc l) → ∃ l, z ^ n ∈ G.pc l := by
    rintro z n ⟨l, hl⟩
    induction n with
    | zero => exact ⟨0, by simpa using G.one⟩
    | succ n ih =>
      obtain ⟨l', hl'⟩ := ih
      exact ⟨l' + l, by rw [pow_succ]; exact G.mul _ _ _ _ hl' hl⟩
  refine Finset.prod_induction _ (fun z => ∃ l, z ∈ G.pc l) ?_ ?_ ?_
  · rintro a b ⟨l, hl⟩ ⟨l', hl'⟩; exact ⟨l + l', G.mul _ _ _ _ hl hl'⟩
  · exact ⟨0, G.one⟩
  · intro i _; exact hpow _ _ (hy i)
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian
