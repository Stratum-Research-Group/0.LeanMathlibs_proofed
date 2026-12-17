import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ExpansionDerivations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveLiftsToCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem map_mem_component_of_cubeGradedPiece [Fintype ι] (i : K →ₐ[k] K') (v : ι → K') {j j' : ℕ} (G : TorusGrading vk K j) (G' : TorusGrading vk K' j')
    (σ : Fin j' ≃ Fin j ⊕ ι) (hpc : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e)
    (l : Fin j → ℤ) (f : K) (hf : f ∈ G.pc l) : i f ∈ G'.pc (fun b => Sum.elim l 0 (σ b)) := by
  show i f ∈ (G'.pc (fun b => Sum.elim l 0 (σ b)) : Set K')
  rw [hpc l 0]
  exact ⟨f, hf, by simp⟩

theorem mem_component_single_of_cubeGradedPiece [Fintype ι] [DecidableEq ι] (i : K →ₐ[k] K') (v : ι → K') {j j' : ℕ} (G : TorusGrading vk K j)
    (G' : TorusGrading vk K' j') (σ : Fin j' ≃ Fin j ⊕ ι)
    (hpc : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e) (b : ι) :
    v b ∈ G'.pc (fun c => Sum.elim 0 (Pi.single b 1) (σ c)) := by
  show v b ∈ (G'.pc (fun c => Sum.elim 0 (Pi.single b 1) (σ c)) : Set K')
  rw [hpc 0 (Pi.single b 1)]
  refine ⟨1, G.one, ?_⟩
  rw [Fintype.prod_eq_single b (fun a ha => by simp [Pi.single_apply, ha])]
  simp

theorem coeff_single_torusExpansion_cube [Fintype ι] [DecidableEq ι] (i : K →ₐ[k] K') (v : ι → K') {j j' : ℕ} (G : TorusGrading vk K j)
    (G' : TorusGrading vk K' j') (σ : Fin j' ≃ Fin j ⊕ ι)
    (hpc : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e)
    {tor : LocalPresentation vk K} {tor' : LocalPresentation vk K'} (hT : IsTorusPresentation G tor) (hT' : IsTorusPresentation G' tor')
    (h : tor.N = j) (h' : tor'.N = j') :
    (∀ t f, coeff (Finsupp.single (Fin.cast h'.symm (σ.symm (Sum.inl (Fin.cast h t)))) 1) (tor'.τ (i f)) =
      i (coeff (Finsupp.single t 1) (tor.τ f))) ∧
    (∀ b f, coeff (Finsupp.single (Fin.cast h'.symm (σ.symm (Sum.inr b))) 1) (tor'.τ (i f)) = 0) ∧
    (∀ b t', coeff (Finsupp.single t' 1) (tor'.τ (v b)) = if σ (Fin.cast h' t') = Sum.inr b then v b else 0) := by
  have hφ : ∀ f, constantCoeff ((tor'.τ.comp i) f) = i f := fun f => tor'.id0 (i f)
  refine ⟨fun t => ?_, fun b => ?_, fun b t' => ?_⟩
  · have d1 := coeff_single_isDerivation_of_constantCoeff_eq i (tor'.τ.comp i) hφ (Fin.cast h'.symm (σ.symm (Sum.inl (Fin.cast h t))))
    have d2 := map_coeff_single_isDerivation i tor.τ tor.id0 t
    refine derivation_eq_of_eq_on_components G i _ _ d1.1 d2.1 d1.2 d2.2 ?_
    intro l f hf
    show coeff _ (tor'.τ (i f)) = _
    rw [coeff_single_expansion_of_mem_component hT' h' _ (i f) (map_mem_component_of_cubeGradedPiece i v G G' σ hpc l f hf), coeff_single_expansion_of_mem_component hT h l f hf t]
    simp
  · have d1 := coeff_single_isDerivation_of_constantCoeff_eq i (tor'.τ.comp i) hφ (Fin.cast h'.symm (σ.symm (Sum.inr b)))
    refine derivation_eq_of_eq_on_components G i _ (fun _ => 0) d1.1 (fun _ _ => by simp) d1.2 (fun _ _ => by simp) ?_
    intro l f hf
    show coeff _ (tor'.τ (i f)) = _
    rw [coeff_single_expansion_of_mem_component hT' h' _ (i f) (map_mem_component_of_cubeGradedPiece i v G G' σ hpc l f hf)]
    simp
  · rw [coeff_single_expansion_of_mem_component hT' h' _ (v b) (mem_component_single_of_cubeGradedPiece i v G G' σ hpc b)]
    rcases hs : σ (Fin.cast h' t') with y | b'
    · simp
    · by_cases hb : b' = b
      · subst hb; simp
      · simp [Pi.single_apply, hb]

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveLiftsToCube
