import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.NormalizationAndComap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LogCoordinatesOrCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isPurelyTranscendentalBy_comp_equiv {ι κ : Type} {i : K →ₐ[k] K'} {v : ι → K'} (hv : IsPurelyTranscendentalBy i v) (e : κ ≃ ι) : IsPurelyTranscendentalBy i (v ∘ e) := by
  refine ⟨hv.1.comp e e.injective, ?_⟩
  rw [e.surjective.range_comp]
  exact hv.2

theorem radiusPow_comp_equiv {ι κ : Type} (c : ι → ℝ) (e : κ ≃ ι) (d : κ →₀ ℕ) :
    radiusPow (c ∘ e) d = radiusPow c (Finsupp.mapDomain e d) := by
  unfold radiusPow
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rfl

theorem coeff_rename_equiv_eq_coeff_mapDomain_symm {ι κ : Type} (e : κ ≃ ι) (P : MvPolynomial κ K) (d : ι →₀ ℕ) :
    (MvPolynomial.rename e P).coeff d = P.coeff (Finsupp.mapDomain e.symm d) := by
  have h : d = Finsupp.mapDomain e (Finsupp.mapDomain e.symm d) := by
    rw [← Finsupp.mapDomain_comp, e.self_comp_symm, Finsupp.mapDomain_id]
  conv_lhs => rw [h]
  exact MvPolynomial.coeff_rename_mapDomain e e.injective P _

theorem isGaussExtension_comp_equiv {ι κ : Type} {i : K →ₐ[k] K'} {v : ι → K'} {c : ι → ℝ} {η : SeminormPoint vk K} {η' : SeminormPoint vk K'}
    (h : IsGaussExtension i v c η η') (e : κ ≃ ι) : IsGaussExtension i (v ∘ e) (c ∘ e) η η' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, ?_, fun a => h3 (e a), ?_⟩
  · rw [e.surjective.range_comp]
    exact h2
  · intro P hP d
    have hQ : ∀ d', (MvPolynomial.rename e P).coeff d' ∈ η.R := fun d' => by
      rw [coeff_rename_equiv_eq_coeff_mapDomain_symm]
      exact hP _
    have := h4 (MvPolynomial.rename e P) hQ (Finsupp.mapDomain e d)
    rwa [MvPolynomial.coeff_rename_mapDomain e e.injective, MvPolynomial.eval₂_rename, ← radiusPow_comp_equiv] at this

theorem preservesCoordinates_of_extendsPresentationFixingVars {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {q : LocalPresentation vk K} {q' : LocalPresentation vk K'} (hI : ExtendsPresentationFixingVars i v q q')
    {η : SeminormPoint vk K'} (C : FramedSemistableRing η) {κ : Type} (e : κ → ι)
    (hK : ∀ τ' : PowerSeriesHom vk K' (Fin q.N), IsExtensionFixing i (v ∘ e) q.τ τ' → C.PreservesCoordinates τ') : C.PreservesCoordinates q'.τ := by
  obtain ⟨⟨h, -, -, hc⟩, hv⟩ := hI
  rcases q' with ⟨N', τ', id0', T', ε', fixT'⟩
  dsimp only at h hc hv ⊢
  subst h
  exact hK τ' ⟨fun f d => by
    obtain ⟨_, hd⟩ := hc ⟨f, Algebra.mem_top⟩ d
    simpa using hd, fun a => hv (e a)⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LogCoordinatesOrCube
