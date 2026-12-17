import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LogCoordSystemNonvanishing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallTranslations
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_isChangeOfParameters (hB : PowerSeriesExtensionProperties vk) (hEK : Algebra.EssFiniteType k K) (hTL : TranslationMapsFieldOfDefinitionToPowerSeries vk) (hMS : CommutativeAlgebra.MoveOfLevelMapsToFiniteLevel vk) (i : K →ₐ[k] K') (T : K') (π : IdealSheaf vk K) (y : Subalgebra vk.integer K)
    (z : Subalgebra vk.integer K') {σ σ' : Type} [Fintype σ] [Fintype σ'] (x : σ → K) (ε : σ → Bool) (τ₀ : PowerSeriesHom vk K σ)
    (x' : σ' → K) (ε' : σ' → Bool) (τ₀' : PowerSeriesHom vk K σ') (p p' : LocalPresentation vk K') (e : Fin p.N ≃ σ) (e' : Fin p'.N ≃ σ')
    (hv : IsPureTranscendentalGeneratedBy i ![T]) (hL : IsLogCoordSystem π y x ε τ₀) (hL' : IsLogCoordSystem π y x' ε' τ₀') (hb : IsBallTranslation i x ε T p e)
    (hb' : IsBallTranslation i x' ε' T p' e') (hyz : y.map (i.restrictScalars vk.integer) ≤ z) (hT : T ∈ z) :
    ∃ c, IsChangeOfParameters z c ∧ ∀ f, p'.τ f = subst c (p.τ f) := by
  classical
  obtain ⟨g, hg, hgτ⟩ := exists_subst_hasCoeffsInFieldOfDefinition hB hEK hTL hMS i T π y z x ε τ₀ x' ε' τ₀' p p' e e' hv hL hL' hb hb' hyz hT
  obtain ⟨g', hg', hgτ'⟩ := exists_subst_hasCoeffsInFieldOfDefinition hB hEK hTL hMS i T π y z x' ε' τ₀' x ε τ₀ p' p e' e hv hL' hL hb' hb hyz hT
  have hN : p'.N = p.N := by
    have h1 : Fintype.card σ = Fintype.card σ' := by exact_mod_cast hL.card.symm.trans hL'.card
    have h2 := Fintype.card_congr e
    have h3 := Fintype.card_congr e'
    simp only [Fintype.card_fin] at h2 h3
    omega
  have ha : HasSubst g := hasSubst_of_constantCoeff_zero (fun a => (hg a).2.1)
  have ha' : HasSubst g' := hasSubst_of_constantCoeff_zero (fun a => (hg' a).2.1)
  have hG : ∀ a, subst g' (g a) = X a := by
    intro a
    refine eq_X_of_expansion_eq_subst i T π y x ε τ₀ p e hv hL hb (fun a => subst g' (g a)) (fun b => ?_) (fun f => ?_) a
    · exact constantCoeff_subst_eq_zero ha' (fun l => (hg' l).2.1) (hg b).2.1
    · rw [← subst_comp_subst_apply ha ha', ← hgτ, ← hgτ']
  have hlin : ∀ a j : Fin p.N, ∑ l, coeff (Finsupp.single l 1) (g a) * coeff (Finsupp.single j 1) (g' l) =
      if a = j then 1 else 0 := by
    intro a j
    rw [← (FlattenComposeExpansions.constantCoeff_and_linearCoeff_subst_of_constantCoeff_eq_zero (g a) j (fun l => (hg' l).2.1)).2, hG a, coeff_X]
    by_cases h : a = j
    · subst h; simp
    · have h' : Finsupp.single j 1 ≠ Finsupp.single a 1 := fun h'' =>
        h ((Finsupp.single_left_inj one_ne_zero).1 h'').symm
      simp [h, h']
  refine ⟨g, ⟨fun a => hg a, hN, ?_⟩, hgτ⟩
  let A := Matrix.of fun a l : Fin p.N => coeff (Finsupp.single (Fin.cast hN.symm l) 1) (g a)
  let B := Matrix.of fun l j : Fin p.N => coeff (Finsupp.single j 1) (g' (Fin.cast hN.symm l))
  have hAB : A * B = 1 := by
    ext a j
    rw [Matrix.mul_apply, Matrix.one_apply, ← hlin a j]
    exact Fintype.sum_equiv (finCongr hN.symm) _ _ (fun l => rfl)
  have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
  have hAz : A.det ∈ z := det_mem_of_forall_mem z A (fun a l => (hg a).1 _)
  have hBz : B.det ∈ z := det_mem_of_forall_mem z B (fun l j => (hg' _).1 _)
  exact ⟨hAz, left_ne_zero_of_mul_eq_one hdet, by rw [inv_eq_of_mul_eq_one_right hdet]; exact hBz⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallTranslations
