import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TorusWeight
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open scoped IntermediateField.algebraAdjoinAdjoin
universe u

def ExtendsGrading (Λ : Type u) [CommRing Λ] (r : ℕ) : Prop :=
  ∀ (K₁ : Type u) [Field K₁] [Algebra Λ K₁] [FaithfulSMul Λ K₁] (jj : ℕ) (G : TorusGrading Λ K₁ jj)
    (K₂ : Type u) [Field K₂] [Algebra K₁ K₂] [Algebra Λ K₂] [IsScalarTower Λ K₁ K₂] (lam : Fin r → K₂),
    AlgebraicIndependent K₁ lam → IntermediateField.adjoin K₁ (Set.range lam) = ⊤ →
    ∃ G₂ : TorusGrading Λ K₂ (jj + r), (∀ (l : Fin jj → ℤ) (f : K₁), f ∈ G.pc l → algebraMap K₁ K₂ f ∈ G₂.pc (extendWeight jj r l)) ∧
      ∀ i, lam i ∈ G₂.pc (torusWeight jj r i)

theorem exists_torusGrading_of_surjective_algebraMap {Λ K₁ K₂ : Type u} [CommRing Λ] [Field K₁] [Field K₂] [Algebra Λ K₁] [Algebra K₁ K₂]
    [Algebra Λ K₂] [IsScalarTower Λ K₁ K₂] {jj : ℕ} (G : TorusGrading Λ K₁ jj)
    (hs : Function.Surjective (algebraMap K₁ K₂)) :
    ∃ G₂ : TorusGrading Λ K₂ (jj + 0),
      ∀ (l : Fin jj → ℤ) (f : K₁), f ∈ G.pc l → algebraMap K₁ K₂ f ∈ G₂.pc (extendWeight jj 0 l) := by
  let e : K₁ ≃ₗ[Λ] K₂ := LinearEquiv.ofBijective (IsScalarTower.toAlgHom Λ K₁ K₂).toLinearMap
    ⟨(algebraMap K₁ K₂).injective, hs⟩
  have he : ∀ y, e y = algebraMap K₁ K₂ y := fun y => rfl
  refine ⟨{ pc := fun w => (G.pc w).map (e : K₁ →ₗ[Λ] K₂), one := ?_, mul := ?_, inv := ?_, indep := ?_, frac := ?_ }, ?_⟩
  · exact ⟨1, G.one, by rw [LinearEquiv.coe_coe, he, map_one]⟩
  · rintro l l' _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, G.mul _ _ _ _ ha hb, by simp only [LinearEquiv.coe_coe, he, map_mul]⟩
  · rintro l _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, G.inv _ _ ha, by simp only [LinearEquiv.coe_coe, he, map_inv₀]⟩
  · exact G.indep.map_orderIso (Submodule.orderIsoMapComap e)
  · intro x
    obtain ⟨y, rfl⟩ := hs x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac y
    refine ⟨e a, ?_, e b, ?_, ?_, ?_⟩
    · rw [← Submodule.map_iSup]; exact ⟨a, ha, rfl⟩
    · rw [← Submodule.map_iSup]; exact ⟨b, hb, rfl⟩
    · rw [he]; exact (map_ne_zero _).2 hb0
    · rw [he, he, map_div₀]
  · intro l f hf
    show algebraMap K₁ K₂ f ∈ (G.pc (extendWeight jj 0 l)).map (e : K₁ →ₗ[Λ] K₂)
    rw [extendWeight_rank_zero]
    exact ⟨f, hf, rfl⟩

theorem extendsGrading_zero (Λ : Type u) [CommRing Λ] : ExtendsGrading Λ 0 := by
  intro K₁ _ _ _ jj G K₂ _ _ _ _ lam _ htop
  have hs : Function.Surjective (algebraMap K₁ K₂) := by
    intro x
    have hx : x ∈ IntermediateField.adjoin K₁ (Set.range lam) := by rw [htop]; trivial
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty, IntermediateField.mem_bot] at hx
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, hy⟩
  obtain ⟨G₂, hG⟩ := exists_torusGrading_of_surjective_algebraMap G hs
  exact ⟨G₂, hG, fun i => i.elim0⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian
