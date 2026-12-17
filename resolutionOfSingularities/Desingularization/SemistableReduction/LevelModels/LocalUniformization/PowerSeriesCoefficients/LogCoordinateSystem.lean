import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LaurentMonomialScaling
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonomialTermNonunits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartMonomialTerms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralCoeffSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LogTranslationScaling
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogCoordinateSystems
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isTranslationBy_logCoords_iff {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K)
    (τ : PowerSeriesHom vk K (Fin r ⊕ Fin c ⊕ Fin d)) :
    IsTranslationBy τ (logCoords e y W) (logCoordIsMonomial r c d) X 1 ↔
      (∀ i, τ (e i) = C (e i : K) * (1 + C 1 * X (Sum.inl i))) ∧
      (∀ i, τ (y i) = C (y i) + C 1 * X (Sum.inr (Sum.inl i))) ∧
      (∀ i, τ (W i) = C (W i) + C 1 * X (Sum.inr (Sum.inr i))) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · simpa [logCoords, logCoordIsMonomial] using h (Sum.inl i)
    · simpa [logCoords, logCoordIsMonomial] using h (Sum.inr (Sum.inl i))
    · simpa [logCoords, logCoordIsMonomial] using h (Sum.inr (Sum.inr i))
  · rintro ⟨h1, h2, h3⟩ (i | i | i)
    · simpa [logCoords, logCoordIsMonomial] using h1 i
    · simpa [logCoords, logCoordIsMonomial] using h2 i
    · simpa [logCoords, logCoordIsMonomial] using h3 i

theorem isLogCoordSystem_of_isLogTranslation (hLogCoordSeparatingBasis : LogCharts.LogCoordIsSeparatingTranscendenceBasis vk) (hMonomialEqUnitMulTerm : LogCharts.MonomialEqUnitMulTerm vk) (π : IdealSheaf vk K) (R : Subalgebra vk.integer K)
    (c : LogCoordinates R (π R)) (hR : IsPoint R) (hπ : π R ⊆ R) (τ : PowerSeriesHom vk K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d))
    (hmove : IsDeformationMap τ) (hT : IsLogTranslation c 1 τ) (hk : MapsCoeffsInto τ (R : Set K)) :
    IsLogCoordSystem π R (logCoords c.e c.y c.W) (logCoordIsMonomial c.r c.c c.d) τ := by
  have htr : IsTranslationBy τ (logCoords c.e c.y c.W) (logCoordIsMonomial c.r c.c c.d) X 1 := (isTranslationBy_logCoords_iff _ _ _ τ).2 hT
  have hMono : ∀ q ∈ c.monoid, q.1 ≠ 0 → monomialTerm c.e q ∈ monomials π R := fun q hq h0 =>
    (LogCharts.monomialTerm_mem_monomials_of_subset vk K π R hR hπ c q hq h0).1
  have hs : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range (logCoords c.e c.y c.W))) K :=
    (hLogCoordSeparatingBasis K π R hR c).2
  refine ⟨hmove, htr, fun f => hs.isSeparable' f, ?_, hk, ?_, ?_⟩
  · rw [c.dim]
    simp [Fintype.card_sum, add_assoc]
  · intro m hm
    obtain ⟨q, hq, hq0, hu⟩ := hMonomialEqUnitMulTerm K π R hR c m hm
    have hc : ScalesByUnit (R : Set K) τ (algebraMap k K q.1) := by
      obtain ⟨u, hu1, hu2, h1⟩ := scalesByUnit_one (S := R) τ
      have : u = 1 := by simpa using h1.symm
      subst this
      exact ⟨1, hu1, hu2, by rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, mul_one]⟩
    have h := scalesByUnit_mul (scalesByUnit_of_isUnitIn hmove hk hu)
      (scalesByUnit_mul hc (scalesByUnit_laurentMonomial c.e (fun i => scalesByUnit_of_eq_C_mul_one_add_X (Sum.inl i) (hT.1 i)) q.2))
    have hterm : algebraMap k K q.1 * LogCharts.laurentMonomial c.e q.2 = monomialTerm c.e q := by
      rw [laurentMonomial_eq_prod]; simp [monomialTerm]
    rwa [hterm, div_mul_cancel₀ _ (hMono q hq hq0).2.1] at h
  · rintro (i | i | i)
    · simp only [logCoordIsMonomial, logCoords, Sum.elim_inl, if_true]
      obtain ⟨c₁, hc₁, hq₁⟩ := LogSubmersiveTaylorSubstitution.exists_ne_zero_mem_polytopeMonoid (vk := vk) c.t (Pi.single i 1)
      obtain ⟨c₀, hc₀, hq, hle⟩ : ∃ c₀ : k, c₀ ≠ 0 ∧ (c₀, (Pi.single i 1 : Fin c.r → ℤ)) ∈ c.monoid ∧ vk c₀ ≤ 1 := by
        by_cases h : vk c₁ ≤ 1
        · exact ⟨c₁, hc₁, hq₁, h⟩
        · refine ⟨1, one_ne_zero, ?_, by simp⟩
          have := LogCharts.TaylorMaps.smul_mem_polytopeMonoid c.t (c := c₁⁻¹)
            (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.mp h).le) hq₁
          rwa [inv_mul_cancel₀ hc₁] at this
      refine ⟨_, hMono _ hq hc₀, _, hMono (c₀, 0) (LogCharts.TaylorMaps.const_mem_polytopeMonoid c.t hle) hc₀, ?_⟩
      have he : (∏ j, c.e j ^ (Pi.single i (1 : ℤ) : Fin c.r → ℤ) j) = c.e i := by
        rw [Fintype.prod_eq_single i fun j hj => by rw [Pi.single_eq_of_ne hj, zpow_zero],
          Pi.single_eq_same, zpow_one]
      simp only [monomialTerm, he, Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one]
      have h0 : algebraMap k K c₀ ≠ 0 := (map_ne_zero _).2 hc₀
      field_simp
    · simp only [logCoordIsMonomial, logCoords, Sum.elim_inr, Sum.elim_inl, Bool.false_eq_true, if_false]
      have : c.y i ∈ nonunitsIn R := by
        rw [c.maxl]
        exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
      exact this.1
    · simp only [logCoordIsMonomial, logCoords, Sum.elim_inr, Bool.false_eq_true, if_false]
      have := c.res.1 (MvPolynomial.X i) (LogCharts.LogChartsNearGoodPoints.isPrimitive_X i)
      rw [MvPolynomial.aeval_X] at this
      exact this.1

theorem exists_isLogCoordSystem_and_isLogTranslation_iff (hTP : LogCharts.TaylorMapExistsUnique vk) (hLogCoordSeparatingBasis : LogCharts.LogCoordIsSeparatingTranscendenceBasis vk) (hMonomialEqUnitMulTerm : LogCharts.MonomialEqUnitMulTerm vk) (π : IdealSheaf vk K)
    (y : Subalgebra vk.integer K) (c : LogCoordinates y (π y)) (hy : IsPoint y) (hπ : π y ⊆ y) :
    (∃ τ₀, IsLogCoordSystem π y (logCoords c.e c.y c.W) (logCoordIsMonomial c.r c.c c.d) τ₀) ∧
    ∀ τ₀ : PowerSeriesHom vk K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d), IsDeformationMap τ₀ →
      (IsLogTranslation c 1 τ₀ ↔ IsLogCoordSystem π y (logCoords c.e c.y c.W) (logCoordIsMonomial c.r c.c c.d) τ₀) := by
  obtain ⟨τ, hτ0, hT, hkeep⟩ := (hTP K π y hy c).1 1
  have hk : MapsCoeffsInto τ (y : Set K) := hkeep (one_mem y)
  refine ⟨⟨τ, isLogCoordSystem_of_isLogTranslation hLogCoordSeparatingBasis hMonomialEqUnitMulTerm π y c hy hπ τ hτ0 hT hk⟩, fun τ₀ hmove => ⟨fun h => ?_, fun L => ?_⟩⟩
  · have heq : τ₀ = τ := (hTP K π y hy c).2 τ₀ τ hmove hτ0 (fun i => by rw [h.1 i, hT.1 i])
      (fun i => by rw [h.2.1 i, hT.2.1 i]) (fun i => by rw [h.2.2 i, hT.2.2 i])
    subst heq
    exact isLogCoordSystem_of_isLogTranslation hLogCoordSeparatingBasis hMonomialEqUnitMulTerm π y c hy hπ τ₀ hmove h hk
  · exact (isTranslationBy_logCoords_iff _ _ _ τ₀).1 L.tr

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogCoordinateSystems
