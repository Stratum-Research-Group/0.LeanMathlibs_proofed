import Desingularization.SemistableReduction.SeriesFamilies.LaurentMonomial
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.LogCoordinateSystems
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem translatesCoords_logChartCoords_iff {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K)
    (τ : SeriesAlgHom k K (Fin r ⊕ Fin c ⊕ Fin d)) :
    TranslatesCoords τ (logChartCoords e y W) (logChartFlags r c d) X 1 ↔
      (∀ i, τ (e i) = C (e i : K) * (1 + C 1 * X (Sum.inl i))) ∧
      (∀ i, τ (y i) = C (y i) + C 1 * X (Sum.inr (Sum.inl i))) ∧
      (∀ i, τ (W i) = C (W i) + C 1 * X (Sum.inr (Sum.inr i))) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · simpa [logChartCoords, logChartFlags] using h (Sum.inl i)
    · simpa [logChartCoords, logChartFlags] using h (Sum.inr (Sum.inl i))
    · simpa [logChartCoords, logChartFlags] using h (Sum.inr (Sum.inr i))
  · rintro ⟨h1, h2, h3⟩ (i | i | i)
    · simpa [logChartCoords, logChartFlags] using h1 i
    · simpa [logChartCoords, logChartFlags] using h2 i
    · simpa [logChartCoords, logChartFlags] using h3 i

theorem isLogCoordSystem_of_isLogTranslation (hLogCoordSepTrBasis : LogCharts.LogCoordSeparatingTranscendenceBasis k) (hMonomialDivisorUnitMul : LogCharts.MonomialDivisorUnitTimesMonomial k) (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K)
    (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (hR : IsPoint R) (hπ : π R ⊆ R) (τ : SeriesAlgHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d))
    (hmove : IsDeformation τ) (hT : IsLogTranslation c 1 τ) (hk : PreservesCoeffs τ (R : Set K)) :
    IsLogCoordSystem π R (logChartCoords c.e c.y c.W) (logChartFlags c.r c.c c.d) τ := by
  have htr : TranslatesCoords τ (logChartCoords c.e c.y c.W) (logChartFlags c.r c.c c.d) X 1 := (translatesCoords_logChartCoords_iff _ _ _ τ).2 hT
  have hQR : ∀ a ∈ c.Q, LogCharts.laurentMonomial c.e a ∈ R := by
    intro a ha
    by_cases h0 : a = 0
    · subst h0; simp [LogCharts.laurentMonomial, one_mem]
    · have : LogCharts.laurentMonomial c.e a ∈ Desingularization.LogRegularModels.nonUnits R := by
        rw [c.maxl]
        exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)
      exact this.1
  obtain ⟨a₀, -, hb, hrad⟩ := c.bdry
  have hMono := laurentMonomial_mem_monomials_of_rad_eq π R c.e c.Q a₀ hQR hπ hb hrad
  have hs : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range (logChartCoords c.e c.y c.W))) K :=
    (hLogCoordSepTrBasis K π R hR c).2
  refine ⟨hmove, htr, fun f => hs.isSeparable' f, ?_, hk, ?_, ?_⟩
  · rw [c.dim]
    simp [Fintype.card_sum, add_assoc]
  · intro m hm
    obtain ⟨a, -, hu⟩ := hMonomialDivisorUnitMul K π R hR c m hm
    have h := mapsToUnitMultiple_mul (mapsToUnitMultiple_of_isUnit hmove hk hu) (mapsToUnitMultiple_laurentMonomial c.e (fun i => mapsToUnitMultiple_of_eq_mul_one_add_X (Sum.inl i) (hT.1 i)) a)
    rwa [div_mul_cancel₀ _ (laurentMonomial_ne_zero c.e a)] at h
  · rintro (i | i | i)
    · simp only [logChartFlags, logChartCoords, Sum.elim_inl, if_true]
      obtain ⟨a, ha, b, hb', hab⟩ := exists_eq_sub_of_closure_eq_top c.gen (Pi.single i 1)
      refine ⟨_, hMono a ha, _, hMono b hb', ?_⟩
      rw [← laurentMonomial_sub, ← hab, laurentMonomial_single]
    · simp only [logChartFlags, logChartCoords, Sum.elim_inr, Sum.elim_inl, Bool.false_eq_true, if_false]
      have : c.y i ∈ Desingularization.LogRegularModels.nonUnits R := by
        rw [c.maxl]
        exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
      exact this.1
    · simp only [logChartFlags, logChartCoords, Sum.elim_inr, Bool.false_eq_true, if_false]
      have := c.res.1 (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
      rw [MvPolynomial.aeval_X] at this
      exact this.1

theorem exists_isLogCoordSystem_and_iff_isLogTranslation (hTP : LogCharts.ExistsUniqueTaylorMapAtPoint k) (hLogCoordSepTrBasis : LogCharts.LogCoordSeparatingTranscendenceBasis k) (hMonomialDivisorUnitMul : LogCharts.MonomialDivisorUnitTimesMonomial k) (π : Desingularization.LogRegularModels.IdealSheaf k K)
    (y : Subalgebra k K) (c : Desingularization.LogRegularModels.LogCoordinates y (π y)) (hy : IsPoint y) (hπ : π y ⊆ y) :
    (∃ τ₀, IsLogCoordSystem π y (logChartCoords c.e c.y c.W) (logChartFlags c.r c.c c.d) τ₀) ∧
    ∀ τ₀ : SeriesAlgHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d), IsDeformation τ₀ →
      (IsLogTranslation c 1 τ₀ ↔ IsLogCoordSystem π y (logChartCoords c.e c.y c.W) (logChartFlags c.r c.c c.d) τ₀) := by
  obtain ⟨τ, hτ0, hT, hkeep⟩ := (hTP K π y hy c).1 1
  have hk : PreservesCoeffs τ (y : Set K) := hkeep (one_mem y)
  refine ⟨⟨τ, isLogCoordSystem_of_isLogTranslation hLogCoordSepTrBasis hMonomialDivisorUnitMul π y c hy hπ τ hτ0 hT hk⟩, fun τ₀ hmove => ⟨fun h => ?_, fun L => ?_⟩⟩
  · have heq : τ₀ = τ := (hTP K π y hy c).2 τ₀ τ hmove hτ0 (fun i => by rw [h.1 i, hT.1 i])
      (fun i => by rw [h.2.1 i, hT.2.1 i]) (fun i => by rw [h.2.2 i, hT.2.2 i])
    subst heq
    exact isLogCoordSystem_of_isLogTranslation hLogCoordSepTrBasis hMonomialDivisorUnitMul π y c hy hπ τ₀ hmove h hk
  · exact (translatesCoords_logChartCoords_iff _ _ _ τ₀).1 L.tr

end Desingularization.SemistableReduction.BallFamilies.LogCoordinateSystems
