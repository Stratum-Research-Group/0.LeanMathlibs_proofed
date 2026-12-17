import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TorsorRationalFunctionField
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem le_of_mem_spec {A R : Subalgebra Λ K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro a ha
  exact Algebra.subset_adjoin (Or.inl ha)

theorem pullback_eq_spanIn [FaithfulSMul Λ K] (hv : VarietyProperties Λ) {X : PointSpace Λ K} (hX : IsNormalVariety X) (J : IdealSheaf Λ K)
    {R : Subalgebra Λ K} (hR : R ∈ X) (hloc : IsLocalSubalgebra R) {S : Set K} (hJ : J R = spanIn R S) :
    pullback X J R = spanIn R S := by
  unfold pullback
  rw [setOf_exists_dominates_mem_eq hv hX hR hloc J, hJ]
  unfold spanIn
  rw [Submodule.span_eq]

theorem isBoundaryDivisorData_congr {jj r N : ℕ} {G : TorusGrading Λ K jj} {X X' : PointSpace Λ K} {π : IdealSheaf Λ K} {E : Fin r → Subalgebra Λ K}
    {α : Fin r → ℕ} {B : Fin N → Subalgebra Λ K} {x : Fin N → Fin r → K} (h : X = X') :
    IsBoundaryDivisorData G X π E α B x → IsBoundaryDivisorData G X' π E α B x := by
  subst h
  exact id
end

section
variable {Λ K₁ K₂ : Type u} [CommRing Λ] [Field K₁] [Field K₂] [Algebra Λ K₁] [Algebra K₁ K₂] [Algebra Λ K₂]
  [IsScalarTower Λ K₁ K₂]

theorem mapToExtensionField_le_laurentChart {r : ℕ} (B : Subalgebra Λ K₁) (z : Fin r → K₂) : mapToExtensionField (K' := K₂) B ≤ laurentChart B z :=
  fun _ hy => Algebra.subset_adjoin (Or.inl (Or.inl hy))

theorem algebraMap_mem_laurentChart {r : ℕ} {B : Subalgebra Λ K₁} (z : Fin r → K₂) {b : K₁} (hb : b ∈ B) :
    algebraMap K₁ K₂ b ∈ laurentChart B z :=
  mapToExtensionField_le_laurentChart B z ⟨b, hb, rfl⟩

theorem mem_laurentChart {r : ℕ} (B : Subalgebra Λ K₁) (z : Fin r → K₂) (i : Fin r) : z i ∈ laurentChart B z :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

theorem inv_mem_laurentChart {r : ℕ} (B : Subalgebra Λ K₁) (z : Fin r → K₂) (i : Fin r) :
    (z i)⁻¹ ∈ laurentChart B z :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

theorem isHomogeneous_mapToExtensionField [FaithfulSMul Λ K₁] (hg : GradingProperties Λ) {jj r : ℕ} {G : TorusGrading Λ K₁ jj} {G₂ : TorusGrading Λ K₂ (jj + r)}
    (hG : ∀ (l : Fin jj → ℤ) (f : K₁), f ∈ G.pc l → algebraMap K₁ K₂ f ∈ G₂.pc (extendWeight jj r l))
    {B : Subalgebra Λ K₁} (hB : G.IsHomogeneous B) : G₂.IsHomogeneous (mapToExtensionField (K' := K₂) B) := by
  intro y hy
  obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.1 hy
  obtain ⟨s, c, hc, rfl⟩ := hg.decomp hB hb
  rw [map_sum]
  refine Submodule.sum_mem _ (fun l _ => ?_)
  refine Submodule.mem_iSup_of_mem (extendWeight jj r l) (Submodule.mem_inf.2 ⟨hG l _ (hc l).1, ?_⟩)
  exact ⟨c l, (hc l).2, rfl⟩

theorem isHomogeneous_laurentChart [FaithfulSMul Λ K₂] (hg : GradingProperties Λ) {j r : ℕ} {G₂ : TorusGrading Λ K₂ j} {A : Subalgebra Λ K₁}
    {z : Fin r → K₂} (hA : G₂.IsHomogeneous (mapToExtensionField (K' := K₂) A)) (hz : ∀ i, ∃ l, z i ∈ G₂.pc l) :
    G₂.IsHomogeneous (laurentChart A z) := by
  unfold laurentChart
  rw [Set.union_assoc]
  refine hg.adjoin hA ?_
  rintro f (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact hz i
  · obtain ⟨l, hl⟩ := hz i
    exact ⟨-l, G₂.inv _ _ hl⟩

theorem exists_torusFiberCoords_mem_piece {jj r : ℕ} {G : TorusGrading Λ K₁ jj} {G₂ : TorusGrading Λ K₂ (jj + r)}
    (hG : ∀ (l : Fin jj → ℤ) (f : K₁), f ∈ G.pc l → algebraMap K₁ K₂ f ∈ G₂.pc (extendWeight jj r l))
    {lam : Fin r → K₂} (hl : ∀ i, lam i ∈ G₂.pc (torusWeight jj r i)) {x : Fin r → K₁} (hx : ∀ i, ∃ l, x i ∈ G.pc l) :
    ∀ i, ∃ l, torusFiberCoords x lam i ∈ G₂.pc l := by
  intro i
  obtain ⟨l, hxl⟩ := hx i
  refine ⟨torusWeight jj r i + -extendWeight jj r l, ?_⟩
  unfold torusFiberCoords
  rw [div_eq_mul_inv]
  exact G₂.mul _ _ _ _ (hl i) (G₂.inv _ _ (hG l _ hxl))

theorem pullToExtension_eq_spanIn_singleton [FaithfulSMul Λ K₁] (hv : VarietyProperties Λ) {X : PointSpace Λ K₁} (hX : IsNormalVariety X) (J : IdealSheaf Λ K₁)
    {R' : Subalgebra Λ K₂} (hR : comapBase (K := K₁) R' ∈ X) (hloc : IsLocalSubalgebra (comapBase (K := K₁) R')) {g : K₁}
    (hJ : J (comapBase (K := K₁) R') = spanIn (comapBase (K := K₁) R') {g}) : pullToExtension X J R' = spanIn R' {algebraMap K₁ K₂ g} := by
  unfold pullToExtension
  rw [setOf_exists_dominates_mem_eq hv hX hR hloc J, hJ]
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
    show _ ∈ Submodule.span R' {algebraMap K₁ K₂ g}
    rw [Submodule.mem_span_singleton]
    refine ⟨⟨algebraMap K₁ K₂ c, c.2⟩, ?_⟩
    simp [Subalgebra.smul_def, map_mul]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨g, Submodule.subset_span rfl, rfl⟩

theorem prod_pow_eq_prod_torusFiberCoords_pow_mul {r : ℕ} (lam : Fin r → K₂) (x : Fin r → K₁) (α : Fin r → ℕ) (hx : ∀ i, x i ≠ 0) :
    ∏ i, lam i ^ α i = (∏ i, torusFiberCoords x lam i ^ α i) * algebraMap K₁ K₂ (∏ i, x i ^ α i) := by
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [map_pow, ← mul_pow]
  unfold torusFiberCoords
  rw [div_mul_cancel₀]
  exact (map_ne_zero _).2 (hx i)
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian
