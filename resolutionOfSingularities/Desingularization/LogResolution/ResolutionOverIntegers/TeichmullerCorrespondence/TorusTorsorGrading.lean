import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TorusGradingOfSurjective
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open scoped IntermediateField.algebraAdjoinAdjoin
universe u

theorem extendsGrading_succ (Λ : Type u) [CommRing Λ] (r : ℕ) (ih : ExtendsGrading Λ r) : ExtendsGrading Λ (r + 1) := by
  intro K₁ _ _ _ jj G K₂ _ _ _ _ lam hind htop
  let S : Set K₂ := lam '' Set.range Fin.castSucc
  let K' := IntermediateField.adjoin K₁ S
  have hfaith : FaithfulSMul Λ K' := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq Λ K₁ K']
    exact (algebraMap K₁ K').injective.comp (FaithfulSMul.algebraMap_injective Λ K₁)
  let lam' : Fin r → K' := fun i => ⟨lam i.castSucc, IntermediateField.subset_adjoin _ _ ⟨_, ⟨i, rfl⟩, rfl⟩⟩
  have hind' : AlgebraicIndependent K₁ lam' :=
    AlgebraicIndependent.of_comp K'.val (hind.comp _ (Fin.castSucc_injective r))
  have htop' : IntermediateField.adjoin K₁ (Set.range lam') = ⊤ := by
    refine eq_top_iff.2 (fun y _ => ?_)
    have hy : (y : K₂) ∈ (IntermediateField.adjoin K₁ (Set.range lam')).map K'.val := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      have : Set.range (K'.val ∘ lam') = S := by
        ext z; constructor
        · rintro ⟨i, rfl⟩; exact ⟨i.castSucc, ⟨i, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
      rw [this]; exact y.2
    obtain ⟨z, hz, hzy⟩ := hy
    have : z = y := Subtype.ext hzy
    rwa [← this]
  obtain ⟨G', hG'1, hG'2⟩ := ih K₁ jj G K' lam' hind' htop'
  have htrans : Transcendental K' (lam (Fin.last r)) :=
    IntermediateField.transcendental_adjoin_iff.2
      (hind.transcendental_adjoin (s := Set.range Fin.castSucc) (i := Fin.last r) (by simp))
  have htopT : IntermediateField.adjoin K' {lam (Fin.last r)} = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := K₁), IntermediateField.adjoin_adjoin_left,
      eq_top_iff, ← htop]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨i, rfl⟩
    induction i using Fin.lastCases with
    | last => exact Or.inr rfl
    | cast i => exact Or.inl ⟨_, ⟨i, rfl⟩, rfl⟩
  have : IsScalarTower Λ K' K₂ := IsScalarTower.of_algebraMap_eq (fun x => by
    rw [IsScalarTower.algebraMap_apply Λ K₁ K₂, IsScalarTower.algebraMap_apply Λ K₁ K']; rfl)
  obtain ⟨G₂, hG₂⟩ := toricExtensionGradingExists Λ K' (jj + r) G' K₂ (lam (Fin.last r)) htrans htopT
  refine ⟨G₂, fun l f hf => ?_, fun i => ?_⟩
  · rw [hG₂]
    simp only [extendedGradingPiece, init_extendWeight, extendWeight_apply_last]
    refine ⟨algebraMap K₁ K₂ f, ⟨algebraMap K₁ K' f, hG'1 l f hf, ?_⟩, by simp⟩
    exact (IsScalarTower.algebraMap_apply K₁ K' K₂ f).symm
  · induction i using Fin.lastCases with
    | last =>
      rw [hG₂]
      simp only [extendedGradingPiece, init_torusWeight_last, torusWeight_last_apply_last]
      exact ⟨1, ⟨1, G'.one, by simp⟩, by simp⟩
    | cast i =>
      rw [hG₂]
      simp only [extendedGradingPiece, init_torusWeight_castSucc, torusWeight_castSucc_apply_last]
      exact ⟨lam i.castSucc, ⟨lam' i, hG'2 i, rfl⟩, by simp⟩

theorem extendsGrading (Λ : Type u) [CommRing Λ] (r : ℕ) : ExtendsGrading Λ r := by
  induction r with
  | zero => exact extendsGrading_zero Λ
  | succ r ih => exact extendsGrading_succ Λ r ih

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
universe u

theorem gradingExtendsToTorusTorsor (Λ : Type u) [CommRing Λ] : GradingExtendsToTorusTorsor Λ := by
  intro K₁ _ _ _ jj G K₂ _ _ _ _ r lam hind htop
  exact ExistsTorsorWithMonomialBoundaryNoetherian.extendsGrading Λ r K₁ jj G K₂ lam hind htop

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
