import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussTupleExtension
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction

variable {k : Type u} {F : Type u} [Field k] [NormedField F] [IsUltrametricDist F] [Algebra k F] {N : ℕ}

theorem exists_algHom_extend_of_isGaussTuple {L M : IntermediateField k F} (hM1 : L ≤ M) {b : Fin N → F}
    (hM2 : ∀ i, b i ∈ M) (hM3 : M ≤ L ⊔ adjoin k (range b)) {ρ : Fin N → ℝ≥0}
    (hρ : ∀ i, 0 < ρ i) (hG : IsGaussTuple (normValuation F) L.val b ρ) {φ : L →ₐ[k] F}
    {b' : Fin N → F} (hG' : IsGaussTuple (normValuation F) φ b' ρ) :
    ∃ ψ : M →ₐ[k] F, (∀ x : L, ψ (IntermediateField.inclusion hM1 x) = φ x) ∧
      (∀ i, ψ ⟨b i, hM2 i⟩ = b' i) ∧ ∀ p : MvPolynomial (Fin N) L, ψ (evalTupleHom hM1 hM2 p) = eval₂ (φ : L →+* F) b' p := by
  classical
  let R := MvPolynomial (Fin N) L
  let ι := evalTupleHom hM1 hM2
  have hι : Function.Injective ι := by
    intro p q h
    apply eval₂Hom_injective_of_isGaussTuple hG hρ
    simp only [coe_eval₂Hom]
    rw [← coe_evalTupleHom hM1 hM2, ← coe_evalTupleHom hM1 hM2]
    exact congrArg _ h
  have hβ0 := eval₂Hom_injective_of_isGaussTuple hG' hρ
  let α : FractionRing R →+* M := IsFractionRing.lift hι
  let β : FractionRing R →+* F := IsFractionRing.lift hβ0
  have hα : ∀ p, α (algebraMap R _ p) = ι p := IsFractionRing.lift_algebraMap hι
  have hβ : ∀ p, β (algebraMap R _ p) = eval₂ (φ : L →+* F) b' p :=
    IsFractionRing.lift_algebraMap hβ0
  have hsurj : Function.Surjective α := fun x => by
    obtain ⟨p, q, rfl⟩ := exists_eq_evalTupleHom_div hM1 hM2 hM3 x
    exact ⟨algebraMap R _ p / algebraMap R _ q, by rw [map_div₀, hα, hα]⟩
  let e : FractionRing R ≃+* M := RingEquiv.ofBijective α ⟨α.injective, hsurj⟩
  have he : ∀ z, e z = α z := fun _ => rfl
  let ψ0 : M →+* F := β.comp e.symm.toRingHom
  have hψ0 : ∀ z, ψ0 (α z) = β z := fun z => by
    change β (e.symm (α z)) = β z
    rw [← he, e.symm_apply_apply]
  have hψι : ∀ p, ψ0 (ι p) = eval₂ (φ : L →+* F) b' p := fun p => by
    rw [← hα, hψ0, hβ]
  have hincl : ∀ x : L, ψ0 (IntermediateField.inclusion hM1 x) = φ x := fun x => by
    have h1 : ι (C x) = IntermediateField.inclusion hM1 x := by simp [ι, evalTupleHom]
    rw [← h1, hψι, eval₂_C]
    rfl
  refine ⟨⟨ψ0, fun c => ?_⟩, hincl, fun i => ?_, hψι⟩
  · change ψ0 (algebraMap k M c) = algebraMap k F c
    have h2 : algebraMap k M c = IntermediateField.inclusion hM1 (algebraMap k L c) := by
      ext; simp
    rw [h2, hincl, AlgHom.commutes]
  · have h3 : ι (X i) = ⟨b i, hM2 i⟩ := by simp [ι, evalTupleHom]
    change ψ0 _ = _
    rw [← h3, hψι, eval₂_X]

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
