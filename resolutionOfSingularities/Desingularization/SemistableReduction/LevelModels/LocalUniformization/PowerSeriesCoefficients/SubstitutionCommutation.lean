import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TaylorSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveTaylorSubstitution
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem commS_of_isLogTranslation (hA : CoeffSpanProperties vk) (hK : CoeffPreservationProperties vk) (hTermMemMonomialsAndNonUnitIff : TermMemMonomialsAndNonUnitIff vk) (hSep : LogCoordIsSeparatingTranscendenceBasis vk) (hTP : TaylorMapExistsUnique vk) (hCB : MoveCommutesWithBall vk)
    [Finite σ] {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (c : LogCoordinates R (π R)) (τ₀ : PowerSeriesHom vk K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d))
    (hm₀ : IsDeformationMap τ₀) (hT : IsLogTranslation c 1 τ₀) (τ : PowerSeriesHom vk K σ) (hPt : IsPoint R) (hπR : π R ⊆ R)
    (hne : ∃ f ∈ π R, f ≠ 0) (hm : IsDeformationMap τ) (hlev : MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (hk : MapsCoeffsInto τ R) (hπ : ∀ f ∈ π R, HasCoeffsIn (radical R (π R)) (τ f)) :
    CommutesUpToSubstitution R τ τ₀ := by
  have hk₀ := mapsCoeffsInto_of_isLogTranslation hTP hPt c τ₀ hm₀ hT
  have hsc : ∀ i, if isUnitCoordinate c i then ScalesByUnit R τ (coordinates c i) else HasCoeffsIn R (τ (coordinates c i)) := by
    rintro (i | i | i)
    · simp only [isUnitCoordinate, coordinates, Sum.elim_inl, if_true]
      exact scalesByUnit_of_mem_scalingSubgroup (monomialBase_mem_scalingSubgroup hA hK hTermMemMonomialsAndNonUnitIff c τ hPt hπR hne hm hlev hk hπ i)
    · simp only [isUnitCoordinate, coordinates, Sum.elim_inl, Sum.elim_inr]
      exact hk _ (freeParameters_mem c i)
    · simp only [isUnitCoordinate, coordinates, Sum.elim_inr]
      exact hk _ (residueLifts_mem c i)
  have hs1 : ScalesByUnit R τ 1 := ⟨1, hasCoeffsIn_one R, by simp, by simp⟩
  exact (hCB R R τ τ₀ (coordinates c) (isUnitCoordinate c) (fun e : Empty => e.elim) 1 hm hm₀ le_rfl (isSeparablyGenerated_coordinates hSep hPt c)
    (isTranslationBy_of_isLogTranslation c τ₀ hT) (fun b => b.elim) R.one_mem one_ne_zero
    (fun f hf d _ => ⟨coeff d (τ₀ f), hk₀ f hf d, (one_mul _).symm⟩) hsc (fun b => b.elim) hs1).1

theorem coeff_single_substitution {R : Subalgebra vk.integer K} {πR : Set K} (c : LogCoordinates R πR) (s : PowerSeriesExpansion K) (τ : PowerSeriesHom vk K s.σ)
    (hs : ∀ f, τ f = s.τ f) (j : Fin c.r ⊕ Fin c.c ⊕ Fin c.d) (d : s.σ) :
    coeff (Finsupp.single d 1) (Sum.elim (fun i => C ((c.e i : K)⁻¹) * s.τ (c.e i))
      (Sum.elim (fun i => s.τ (c.y i)) (fun i => s.τ (c.W i))) j) = coeff (Finsupp.single d 1) (substitution c τ j) := by
  classical
  rcases j with i | i | i
  · simp [substitution, hs, coeff_one]
  · simp [substitution, hs, coeff_C]
  · simp [substitution, hs, coeff_C]

theorem hasSubst_of_hasCoeffsInWithoutConstant {σ' : Type} [Finite σ] {S : Set K} {g : σ → MvPowerSeries σ' K} (h : HasCoeffsInWithoutConstant S g) :
    HasSubst g :=
  ⟨fun i => by rw [(h i).2]; exact IsNilpotent.zero, fun _ => Set.toFinite _⟩

theorem hasCoeffsInWithoutConstant_subst (hA : CoeffSpanProperties vk) {σ' σ'' : Type} [Fintype σ'] {R : Subalgebra vk.integer K}
    {g : σ → MvPowerSeries σ' K} {h : σ' → MvPowerSeries σ'' K} (hg : HasCoeffsInWithoutConstant R g) (hh : HasCoeffsInWithoutConstant R h) :
    HasCoeffsInWithoutConstant R (fun j => subst h (g j)) := by
  intro j
  refine ⟨?_, ?_⟩
  · have := hA.coefIn_subst (S := (R : Set K)) hh (by rw [span_self]; exact (hg j).1)
    rwa [span_self] at this
  · exact constantCoeff_subst_eq_zero (hasSubst_of_hasCoeffsInWithoutConstant hh) (fun i => (hh i).2) (hg j).2

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveTaylorSubstitution
