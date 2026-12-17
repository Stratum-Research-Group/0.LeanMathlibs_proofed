import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RescaledNonconstantPart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeFieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionPreservation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FiniteLevelDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallTranslations
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem hasCoeffsInFieldOfDefinition_rescaledNonconstantPartDivT (i : K →ₐ[k] K') (T : K') (hv : IsPureTranscendentalGeneratedBy i ![T]) {σ' : Type} {N' : ℕ} (e' : Fin N' ≃ σ')
    {H : MvPowerSeries σ' K} (hH : HasCoeffsInFieldOfDefinition vk H) : HasCoeffsInFieldOfDefinition vk (rescaledNonconstantPartDivT i T e' H) := by
  obtain ⟨K₁, hK₁, hc⟩ := hH
  have hT : T ∈ Subfield.closure ((i : K → K') '' (K₁ : Set K) ∪ Set.range ![T]) :=
    Subfield.subset_closure (Or.inr ⟨0, rfl⟩)
  refine ⟨_, isFieldOfDefinition_cube (vk := vk) i (Fin 1) ![T] (fun _ => 1) ⟨fun _ => one_pos, hv.1, hv.2⟩ K₁ hK₁, fun d => ?_⟩
  rw [coeff_rescaledNonconstantPartDivT]
  split_ifs
  · exact zero_mem _
  · exact mul_mem (pow_mem hT _) (Subfield.subset_closure (Or.inl ⟨_, hc _, rfl⟩))

theorem exists_subst_hasCoeffsInFieldOfDefinition (hB : PowerSeriesExtensionProperties vk) (hEK : Algebra.EssFiniteType k K) (hTL : TranslationMapsFieldOfDefinitionToPowerSeries vk) (hMS : CommutativeAlgebra.MoveOfLevelMapsToFiniteLevel vk)
    (i : K →ₐ[k] K') (T : K') (π : IdealSheaf vk K) (y : Subalgebra vk.integer K)
    (z : Subalgebra vk.integer K') {σ σ' : Type} [Fintype σ] [Fintype σ'] (x : σ → K) (ε : σ → Bool) (τ₀ : PowerSeriesHom vk K σ)
    (x' : σ' → K) (ε' : σ' → Bool) (τ₀' : PowerSeriesHom vk K σ') (p p' : LocalPresentation vk K') (e : Fin p.N ≃ σ) (e' : Fin p'.N ≃ σ')
    (hv : IsPureTranscendentalGeneratedBy i ![T]) (hL : IsLogCoordSystem π y x ε τ₀) (hL' : IsLogCoordSystem π y x' ε' τ₀') (hb : IsBallTranslation i x ε T p e)
    (hb' : IsBallTranslation i x' ε' T p' e') (hyz : y.map (i.restrictScalars vk.integer) ≤ z) (hT : T ∈ z) :
    ∃ g : Fin p.N → MvPowerSeries (Fin p'.N) K', (∀ a, HasCoeffsIn (z : Set K') (g a) ∧ constantCoeff (g a) = 0 ∧
      HasCoeffsInFieldOfDefinition vk (g a)) ∧ ∀ f, p'.τ f = subst g (p.τ f) := by
  have hlev' : ∀ f, HasCoeffsInFieldOfDefinition vk (τ₀' f) := hMS τ₀' (hTL x' ε' τ₀' hL'.move hL'.tr hL'.sep hEK)
  have hg : ∀ a : Fin p.N, ∃ G, HasCoeffsIn (z : Set K') G ∧ constantCoeff G = 0 ∧ HasCoeffsInFieldOfDefinition vk G ∧
      p'.τ (i (x (e a))) = if ε (e a) then C (i (x (e a))) * (1 + C T * G) else C (i (x (e a))) + C T * G := by
    intro a
    have hcoef := coeff_expansion_eq hB i T x' ε' τ₀' p' e' hL'.move hL'.tr hL'.sep hb' (x (e a))
    have hmem := hL.mem (e a)
    split_ifs at hmem ⊢ with hε
    · obtain ⟨m, hm, m', hm', hxm⟩ := hmem
      obtain ⟨U, hU, hU1, hτ⟩ := scalesByUnit_div τ₀' y m m' hm'.2.1 (hL'.scales m hm) (hL'.scales m' hm')
      rw [← hxm] at hτ
      have hUl : HasCoeffsInFieldOfDefinition vk U := by
        obtain ⟨K₂, hK₂, hc2⟩ := hlev' (m / m')
        have hx0 : m / m' ≠ 0 := div_ne_zero hm.2.1 hm'.2.1
        have hxK : m / m' ∈ K₂ := by
          have := hc2 0
          rwa [coeff_zero_eq_constantCoeff_apply, hL'.move] at this
        refine ⟨K₂, hK₂, fun d => ?_⟩
        have hx0' : x (e a) ≠ 0 := by rw [hxm]; exact hx0
        have e1 : coeff d U = (m / m')⁻¹ * coeff d (τ₀' (m / m')) := by
          rw [← hxm, hτ, coeff_C_mul, ← mul_assoc, inv_mul_cancel₀ hx0', one_mul]
        rw [e1]; exact mul_mem (inv_mem hxK) (hc2 d)
      exact ⟨rescaledNonconstantPartDivT i T e' U, hasCoeffsIn_rescaledNonconstantPartDivT i T e' U y z hU hyz hT, constantCoeff_rescaledNonconstantPartDivT i T e' U,
        hasCoeffsInFieldOfDefinition_rescaledNonconstantPartDivT i T hv e' hUl, eq_C_mul_one_add_C_mul_rescaledNonconstantPartDivT i T e' _ U hU1 _ (fun d => by rw [hcoef d, hτ])⟩
    · exact ⟨rescaledNonconstantPartDivT i T e' (τ₀' (x (e a))), hasCoeffsIn_rescaledNonconstantPartDivT i T e' _ y z (hL'.keeps _ hmem) hyz hT,
        constantCoeff_rescaledNonconstantPartDivT i T e' _, hasCoeffsInFieldOfDefinition_rescaledNonconstantPartDivT i T hv e' (hlev' _), eq_C_add_C_mul_rescaledNonconstantPartDivT i T e' _ _ (hL'.move _) _ hcoef⟩
  choose g hgz hg0 hgl hgτ using hg
  refine ⟨g, fun a => ⟨hgz a, hg0 a, hgl a⟩, ?_⟩
  exact hB.fac p.τ p'.τ (fun a => i (x (e a))) (fun a => ε (e a)) (fun _ : Unit => T) T g p.id0 p'.id0
    (isSeparablyGenerated_of_range_eq (range_sumElim_comp_equiv e (fun a => i (x a)) T).symm (isSeparablyGenerated_sumElim i T x hv hL.sep)) hb.2
    (fun _ => ⟨by rw [← hb.1]; exact p.expansion_radius, by rw [← hb'.1]; exact p'.expansion_radius⟩) hg0 hgτ

theorem det_mem_of_forall_mem {n : Type} [Fintype n] [DecidableEq n] (z : Subalgebra vk.integer K') (M : Matrix n n K')
    (h : ∀ a b, M a b ∈ z) : M.det ∈ z := by
  let M' : Matrix n n z := fun a b => ⟨M a b, h a b⟩
  have hM : M = (z.val.toRingHom).mapMatrix M' := by ext a b; rfl
  rw [hM, ← RingHom.map_det]
  exact (M'.det).2

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallTranslations
