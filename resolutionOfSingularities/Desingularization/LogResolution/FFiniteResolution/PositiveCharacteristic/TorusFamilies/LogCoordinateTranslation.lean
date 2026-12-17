import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialOverCube
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LaurentMonomialUnitMultiples
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogCoordinateSystems
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem translates_logCoords_iff {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K)
    (τ : PowerSeriesHom k K (Fin r ⊕ Fin c ⊕ Fin d)) :
    Translates τ (logCoords e y W) (logCoordFlags r c d) X 1 ↔
      (∀ i, τ (e i) = C (e i : K) * (1 + C 1 * X (Sum.inl i))) ∧
      (∀ i, τ (y i) = C (y i) + C 1 * X (Sum.inr (Sum.inl i))) ∧
      (∀ i, τ (W i) = C (W i) + C 1 * X (Sum.inr (Sum.inr i))) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · simpa [logCoords, logCoordFlags] using h (Sum.inl i)
    · simpa [logCoords, logCoordFlags] using h (Sum.inr (Sum.inl i))
    · simpa [logCoords, logCoordFlags] using h (Sum.inr (Sum.inr i))
  · rintro ⟨h1, h2, h3⟩ (i | i | i)
    · simpa [logCoords, logCoordFlags] using h1 i
    · simpa [logCoords, logCoordFlags] using h2 i
    · simpa [logCoords, logCoordFlags] using h3 i

theorem isLogCoordinateSystem_of_isLogTaylorTranslation (hLogCoordIsPBasis : LogCharts.LogCoordIsPBasis k) (hMonomialDivisorEqUnitMulMonomial : LogCharts.MonomialDivisorEqUnitMulMonomial k) (π : IdealSheaf k K) (R : Subalgebra k K)
    (c : LogCoordinates R (π R)) (hR : IsPoint R) (hπ : π R ⊆ R) (τ : PowerSeriesHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d))
    (hmove : IsConstantCoeffSection τ) (hT : IsLogTaylorTranslation c 1 τ) (hk : Preserves τ (R : Set K)) :
    IsLogCoordinateSystem π R (logCoords c.e c.y c.W) (logCoordFlags c.r c.c c.d) τ := by
  have htr : Translates τ (logCoords c.e c.y c.W) (logCoordFlags c.r c.c c.d) X 1 := (translates_logCoords_iff _ _ _ τ).2 hT
  have hQR : ∀ a ∈ c.Q, LogCharts.laurentMonomial c.e a ∈ R := by
    intro a ha
    by_cases h0 : a = 0
    · subst h0; simp [LogCharts.laurentMonomial, one_mem]
    · have : LogCharts.laurentMonomial c.e a ∈ nonUnitsIn R := by
        rw [c.maxl]
        exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)
      exact this.1
  obtain ⟨a₀, -, hb, hrad⟩ := c.bdry
  have hMono := laurentMonomial_mem_monomials π R c.e c.Q a₀ hQR hπ hb hrad
  refine ⟨hmove, htr, Desingularization.LogResolution.FFiniteRings.PDegree.isPGenerating_top_of_pBasis c.dim.1 _ (hLogCoordIsPBasis K π R hR c).2, ?_, hk, ?_, ?_,
    RationalScaling.isRationalAt_of_isTaylorMap τ ⟨hmove, hT⟩ (hLogCoordIsPBasis K π R hR c).1 fun m hm => (hMonomialDivisorEqUnitMulMonomial K π R hR c m hm).imp fun _ h => h.2⟩
  · simpa [Fintype.card_sum, add_assoc] using c.dim
  · intro m hm
    obtain ⟨a, -, hu⟩ := hMonomialDivisorEqUnitMulMonomial K π R hR c m hm
    have h := isUnitMultiple_mul (isUnitMultiple_of_isUnitIn hmove hk hu) (isUnitMultiple_laurentMonomial c.e (fun i => isUnitMultiple_of_eq_C_mul_one_add_X (Sum.inl i) (hT.1 i)) a)
    rwa [div_mul_cancel₀ _ (laurentMonomial_ne_zero c.e a)] at h
  · rintro (i | i | i)
    · simp only [logCoordFlags, logCoords, Sum.elim_inl, if_true]
      obtain ⟨a, ha, b, hb', hab⟩ := exists_sub_eq_of_closure_eq_top c.gen (Pi.single i 1)
      refine ⟨_, hMono a ha, _, hMono b hb', ?_⟩
      rw [← laurentMonomial_sub, ← hab, laurentMonomial_single]
    · simp only [logCoordFlags, logCoords, Sum.elim_inr, Sum.elim_inl, Bool.false_eq_true, if_false]
      have : c.y i ∈ nonUnitsIn R := by
        rw [c.maxl]
        exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
      exact this.1
    · simp only [logCoordFlags, logCoords, Sum.elim_inr, Bool.false_eq_true, if_false]
      have := Desingularization.LogResolution.FFiniteRings.PDegree.isUnitIn_aeval_X_of_isResiduePBasisLift c.dim.1 c.res i
      rw [MvPolynomial.aeval_X] at this
      exact this.1

theorem exists_isLogCoordinateSystem_and_isLogTaylorTranslation_iff (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k) (hLogCoordIsPBasis : LogCharts.LogCoordIsPBasis k) (hMonomialDivisorEqUnitMulMonomial : LogCharts.MonomialDivisorEqUnitMulMonomial k) (π : IdealSheaf k K)
    (y : Subalgebra k K) (c : LogCoordinates y (π y)) (hy : IsPoint y) (hπ : π y ⊆ y) :
    (∃ τ₀, IsLogCoordinateSystem π y (logCoords c.e c.y c.W) (logCoordFlags c.r c.c c.d) τ₀) ∧
    ∀ τ₀ : PowerSeriesHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d), IsConstantCoeffSection τ₀ →
      (IsLogTaylorTranslation c 1 τ₀ ↔ IsLogCoordinateSystem π y (logCoords c.e c.y c.W) (logCoordFlags c.r c.c c.d) τ₀) := by
  obtain ⟨τ, hτ0, hT, hkeep⟩ := (hTP K π y hy c).1 1
  have hk : Preserves τ (y : Set K) := hkeep (one_mem y)
  refine ⟨⟨τ, isLogCoordinateSystem_of_isLogTaylorTranslation hLogCoordIsPBasis hMonomialDivisorEqUnitMulMonomial π y c hy hπ τ hτ0 hT hk⟩, fun τ₀ hmove => ⟨fun h => ?_, fun L => ?_⟩⟩
  · have heq : τ₀ = τ := (hTP K π y hy c).2 τ₀ τ hmove hτ0 (fun i => by rw [h.1 i, hT.1 i])
      (fun i => by rw [h.2.1 i, hT.2.1 i]) (fun i => by rw [h.2.2 i, hT.2.2 i])
    subst heq
    exact isLogCoordinateSystem_of_isLogTaylorTranslation hLogCoordIsPBasis hMonomialDivisorEqUnitMulMonomial π y c hy hπ τ₀ hmove h hk
  · exact (translates_logCoords_iff _ _ _ τ₀).1 L.tr

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogCoordinateSystems
