import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LogTranslationScaling
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionPreservation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartTrdeg
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveTaylorSubstitution
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

noncomputable def coordinates {R : Subalgebra vk.integer K} {πR : Set K} (c : LogCoordinates R πR) : Fin c.r ⊕ Fin c.c ⊕ Fin c.d → K :=
  Sum.elim (fun i => (c.e i : K)) (Sum.elim c.y c.W)

def isUnitCoordinate {R : Subalgebra vk.integer K} {πR : Set K} (c : LogCoordinates R πR) : Fin c.r ⊕ Fin c.c ⊕ Fin c.d → Bool :=
  Sum.elim (fun _ => true) (fun _ => false)

noncomputable def substitution {R : Subalgebra vk.integer K} {πR : Set K} (c : LogCoordinates R πR) (τ : PowerSeriesHom vk K σ) :
    Fin c.r ⊕ Fin c.c ⊕ Fin c.d → MvPowerSeries σ K :=
  Sum.elim (fun i => C ((c.e i : K)⁻¹) * τ (c.e i) - 1)
    (Sum.elim (fun i => τ (c.y i) - C (c.y i)) (fun i => τ (c.W i) - C (c.W i)))

theorem freeParameters_mem {R : Subalgebra vk.integer K} {πR : Set K} (c : LogCoordinates R πR) (i : Fin c.c) : c.y i ∈ R := by
  have h : c.y i ∈ nonunitsIn R := by
    rw [c.maxl]; exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  exact h.1

theorem residueLifts_mem {R : Subalgebra vk.integer K} {πR : Set K} (c : LogCoordinates R πR) (i : Fin c.d) : c.W i ∈ R := by
  have hX : IsPrimitive vk (MvPolynomial.X i : MvPolynomial (Fin c.d) k) := by
    classical
    refine ⟨fun m => ?_, Finsupp.single i 1, by simp [MvPolynomial.coeff_X]⟩
    rw [MvPolynomial.coeff_X']; split_ifs <;> simp
  have h := (c.res.1 (MvPolynomial.X i) hX).1
  simpa using h

theorem isSeparablyGenerated_coordinates (hSep : LogCoordIsSeparatingTranscendenceBasis vk) {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hPt : IsPoint R) (c : LogCoordinates R (π R)) :
    IsSeparablyGenerated vk (Sum.elim (coordinates c) (fun e : Empty => e.elim)) := by
  have h := (hSep K π R hPt c).2
  intro f
  have hr : Set.range (Sum.elim (coordinates c) (fun e : Empty => e.elim)) =
      Set.range (Sum.elim (fun i => (c.e i : K)) (Sum.elim c.y c.W)) := by
    rw [Set.Sum.elim_range, Set.range_eq_empty (fun e : Empty => e.elim), Set.union_empty]; rfl
  rw [hr]
  exact h.isSeparable' f

theorem isTranslationBy_of_isLogTranslation {R : Subalgebra vk.integer K} {πR : Set K} (c : LogCoordinates R πR)
    (τ₀ : PowerSeriesHom vk K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hT : IsLogTranslation c 1 τ₀) : IsTranslationBy τ₀ (coordinates c) (isUnitCoordinate c) X 1 := by
  rintro (i | i | i)
  · simpa [coordinates, isUnitCoordinate] using hT.1 i
  · simpa [coordinates, isUnitCoordinate] using hT.2.1 i
  · simpa [coordinates, isUnitCoordinate] using hT.2.2 i

theorem hasCoeffsInWithoutConstant_substitution (hA : CoeffSpanProperties vk) (hK : CoeffPreservationProperties vk) (hTermMemMonomialsAndNonUnitIff : TermMemMonomialsAndNonUnitIff vk) [Finite σ] {π : IdealSheaf vk K} {R : Subalgebra vk.integer K}
    (c : LogCoordinates R (π R)) (τ : PowerSeriesHom vk K σ) (hPt : IsPoint R) (hπR : π R ⊆ R) (hne : ∃ f ∈ π R, f ≠ 0)
    (hm : IsDeformationMap τ) (hlev : MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (hk : MapsCoeffsInto τ R) (hπ : ∀ f ∈ π R, HasCoeffsIn (radical R (π R)) (τ f)) : HasCoeffsInWithoutConstant R (substitution c τ) := by
  rintro (i | i | i)
  · obtain ⟨U, ⟨hU1, -, hU3⟩, hU⟩ := monomialBase_mem_scalingSubgroup hA hK hTermMemMonomialsAndNonUnitIff c τ hPt hπR hne hm hlev hk hπ i
    have he : C ((c.e i : K)⁻¹) * τ (c.e i) = (U : MvPowerSeries σ K) := by
      rw [hU, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (Units.ne_zero _), map_one, one_mul]
    simp only [substitution, Sum.elim_inl]
    rw [he]
    exact ⟨hasCoeffsIn_sub R hU1 (hasCoeffsIn_one R), by simp [hU3]⟩
  · simp only [substitution, Sum.elim_inr, Sum.elim_inl]
    exact ⟨hasCoeffsIn_sub R (hk _ (freeParameters_mem c i)) (hasCoeffsIn_C R (freeParameters_mem c i)), by simp [hm (c.y i)]⟩
  · simp only [substitution, Sum.elim_inr]
    exact ⟨hasCoeffsIn_sub R (hk _ (residueLifts_mem c i)) (hasCoeffsIn_C R (residueLifts_mem c i)), by simp [hm (c.W i)]⟩

theorem apply_coordinates_eq_substitution {R : Subalgebra vk.integer K} {πR : Set K} (c : LogCoordinates R πR) (τ : PowerSeriesHom vk K σ) (i) :
    τ (coordinates c i) = if isUnitCoordinate c i then C (coordinates c i) * (1 + C 1 * substitution c τ i) else C (coordinates c i) + C 1 * substitution c τ i := by
  rcases i with i | i | i
  · simp only [coordinates, isUnitCoordinate, substitution, Sum.elim_inl, if_true, map_one, one_mul, add_sub_cancel]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (Units.ne_zero _), map_one, one_mul]
  · simp [coordinates, isUnitCoordinate, substitution]
  · simp [coordinates, isUnitCoordinate, substitution]

theorem eq_subst_substitution (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) (hK : CoeffPreservationProperties vk) (hTermMemMonomialsAndNonUnitIff : TermMemMonomialsAndNonUnitIff vk) (hSep : LogCoordIsSeparatingTranscendenceBasis vk) [Finite σ]
    {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (c : LogCoordinates R (π R)) (τ₀ : PowerSeriesHom vk K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d))
    (hm₀ : IsDeformationMap τ₀) (hT : IsLogTranslation c 1 τ₀) (τ : PowerSeriesHom vk K σ) (hPt : IsPoint R) (hπR : π R ⊆ R)
    (hne : ∃ f ∈ π R, f ≠ 0) (hm : IsDeformationMap τ) (hlev : MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (hk : MapsCoeffsInto τ R) (hπ : ∀ f ∈ π R, HasCoeffsIn (radical R (π R)) (τ f)) :
    ∀ f, τ f = subst (substitution c τ) (τ₀ f) :=
  hB.fac τ₀ τ (coordinates c) (isUnitCoordinate c) (fun e : Empty => e.elim) 1 (substitution c τ) hm₀ hm (isSeparablyGenerated_coordinates hSep hPt c)
    (isTranslationBy_of_isLogTranslation c τ₀ hT) (fun b => b.elim) (fun i => (hasCoeffsInWithoutConstant_substitution hA hK hTermMemMonomialsAndNonUnitIff c τ hPt hπR hne hm hlev hk hπ i).2)
    (apply_coordinates_eq_substitution c τ)

theorem mapsFieldOfDefinitionToPowerSeries_of_isLogTranslation (hSep : LogCoordIsSeparatingTranscendenceBasis vk) (hTL : TranslationMapsFieldOfDefinitionToPowerSeries vk) {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hPt : IsPoint R)
    (c : LogCoordinates R (π R)) (τ₀ : PowerSeriesHom vk K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hm₀ : IsDeformationMap τ₀) (hT : IsLogTranslation c 1 τ₀) :
    MapsFieldOfDefinitionToPowerSeries vk ⇑τ₀ := by
  have hsg : IsSeparablyGenerated vk (coordinates c) := by
    intro f
    have := isSeparablyGenerated_coordinates hSep hPt c f
    rwa [Set.Sum.elim_range, Set.range_eq_empty (fun e : Empty => e.elim), Set.union_empty] at this
  obtain ⟨A₀, hA₀, -⟩ := hPt
  exact hTL (coordinates c) (isUnitCoordinate c) τ₀ hm₀ (isTranslationBy_of_isLogTranslation c τ₀ hT) hsg (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.essFiniteType_of_fg_of_eq_div A₀ hA₀.1 hA₀.2.1)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveTaylorSubstitution
