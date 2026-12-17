import Desingularization.SemistableReduction.LogChartAlgebra.StarChartCondition
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.StarCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K}
  {V : Desingularization.LogRegularModels.Model k K} {η : Subalgebra k K} {w : components V (Desingularization.LogRegularModels.pullback X π₀) η → ℚ}

theorem exists_threshold_starChartCondition_of_components_eq (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hL : LocalToricStructure k) (hGC : ExistsLogChartNearPoint k)
    (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorUnit : MonomialDivisorUnitTimesMonomial k) (hCC : ComponentsEqualChartFacets k) (hCF : LogChartFaceGeneralization k) (hN : NormalizedBlowupChartDescription k)
    (hBlowupChartEqAdjoinSat : NormalizedBlowupChartEqAdjoinSaturation k) (hCS : LogChartSaturatedExtension k) (hStarSubdivisionNormalFan : StarSubdivisionNormalFan) (hGS : IsGoodModelOver X π₀ V) (hηV : η ∈ V)
    (hηS : IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) η) (hw : ∀ ξ, 0 < w ξ)
    (hint : ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η, ∃ z : ℤ, weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w m = z)
    (hcard : 2 ≤ (components V (Desingularization.LogRegularModels.pullback X π₀) η).ncard) (C : Set (Subalgebra k K)) :
    ∃ n, 0 < n ∧ ∀ N, 0 < N → n ∣ N → ∀ R, R ∈ V → R ≤ η → components V (Desingularization.LogRegularModels.pullback X π₀) R = C →
      ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N), Desingularization.LogRegularModels.Dominates R' R → StarChartCondition X π₀ V η w N R R' := by
  have hex : ∀ i : {R : Subalgebra k K // R ∈ V ∧ R ≤ η ∧ components V (Desingularization.LogRegularModels.pullback X π₀) R = C},
      ∃ (A : Subalgebra k K) (r c d : ℕ) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
        (W : Fin d → K) (a₀ : Fin r → ℤ), IsEtaleLogChart (Desingularization.LogRegularModels.pullback X π₀) A e Q y W a₀ ∧ Desingularization.LogRegularModels.spec A ⊆ V ∧ i.1 ∈ Desingularization.LogRegularModels.spec A ∧
        (∀ a ∈ Q, Desingularization.LogRegularModels.IsUnitIn i.1 (laurentMonomial e a) → a = 0) ∧
        (∀ R₁ ∈ Desingularization.LogRegularModels.spec A, ∀ ρ ∈ strata V (Desingularization.LogRegularModels.pullback X π₀), R₁ ≤ ρ → i.1 ≤ ρ) :=
    fun i => exists_isEtaleLogChart_unitFace_eq_zero hB hVar hI hL hGC hGS i.2.1
  choose A r c d e Q y W a₀ hA using hex
  obtain ⟨s, hsfin, hcov⟩ := hVar.subcover (fun i => Desingularization.LogRegularModels.spec (A i)) hGS.2.2.1
    (fun i => isOpenIn_spec (hA i).1.1 (hA i).2.1)
  obtain ⟨n, hn, hP⟩ := exists_common_threshold_of_finite (fun i N => ∀ R₂ ∈ Desingularization.LogRegularModels.spec (A i), R₂ ≤ η →
      components V (Desingularization.LogRegularModels.pullback X π₀) R₂ = components V (Desingularization.LogRegularModels.pullback X π₀) i.1 →
      ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N), Desingularization.LogRegularModels.Dominates R' R₂ → StarChartCondition X π₀ V η w N R₂ R') s hsfin
    (fun i _ => exists_threshold_starChartCondition_on_chart hB hVar hI hL hGC hCG hMonomialDivisorUnit hCC hCF hN hBlowupChartEqAdjoinSat hCS hStarSubdivisionNormalFan hGS hηV hηS hw hint hcard
      (hA i).1 (hA i).2.1 (hA i).2.2.1 i.2.2.1 (hA i).2.2.2.1 (hA i).2.2.2.2)
  refine ⟨n, hn, fun N hNpos hdvd R hRV hRη hRC R' hR'N hdom => ?_⟩
  have hRi : R ∈ ⋃ i, Desingularization.LogRegularModels.spec (A i) := Set.mem_iUnion.mpr ⟨⟨R, hRV, hRη, hRC⟩, (hA _).2.2.1⟩
  rw [hcov] at hRi
  obtain ⟨i, hi, hRAi⟩ := Set.mem_iUnion₂.mp hRi
  exact hP i hi N hNpos hdvd R hRAi hRη (hRC.trans i.2.2.2.symm) R' hR'N hdom
end

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.StarCharts

namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.StarCharts
universe u

theorem starSubdivisionCharts_of_localToricStructure (k : Type u) [Field k] (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hL : LocalToricStructure k)
    (hGC : ExistsLogChartNearPoint k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorUnit : MonomialDivisorUnitTimesMonomial k) (hCC : ComponentsEqualChartFacets k) (hCF : LogChartFaceGeneralization k)
    (hN : NormalizedBlowupChartDescription k) (hBlowupChartEqAdjoinSat : NormalizedBlowupChartEqAdjoinSaturation k) (hCS : LogChartSaturatedExtension k) (hStarSubdivisionNormalFan : StarSubdivisionNormalFan) : StarSubdivisionCharts k := by
  intro K _ _ X π₀ V hGS η hηV hηS w hw hint hcard
  have hsub := pullback_subset_of_isGoodModelOver hGS
  have hcls : ((fun R => components V (Desingularization.LogRegularModels.pullback X π₀) R) '' {R | R ∈ V ∧ R ≤ η}).Finite := by
    apply ((hL.strata K X π₀ V hGS).image (fun R => components V (Desingularization.LogRegularModels.pullback X π₀) R)).subset
    rintro C ⟨R, ⟨hRV, -⟩, rfl⟩
    obtain ⟨ρ, hρV, hRρ, hρS, -, hρc⟩ := hL.face K X π₀ V hGS R hRV 1 (one_mem_mono (hsub _))
    refine ⟨ρ, ⟨hρV, hρS⟩, ?_⟩
    ext ξ
    constructor
    · intro hξ
      exact ⟨hξ.1, hRρ.trans hξ.2.1, hξ.2.2⟩
    · intro hξ
      exact ⟨hξ.1, (hρc ξ hξ).mpr (ord_one hL hGS hξ.1 hξ.2.2), hξ.2.2⟩
  obtain ⟨N₀, hN₀, hP⟩ := exists_common_threshold_of_finite (fun C N => ∀ R, R ∈ V → R ≤ η → components V (Desingularization.LogRegularModels.pullback X π₀) R = C →
      ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N), Desingularization.LogRegularModels.Dominates R' R → StarChartCondition X π₀ V η w N R R') _ hcls
    (fun C _ => exists_threshold_starChartCondition_of_components_eq hB hVar hI hL hGC hCG hMonomialDivisorUnit hCC hCF hN hBlowupChartEqAdjoinSat hCS hStarSubdivisionNormalFan hGS hηV hηS hw hint hcard C)
  refine ⟨N₀, hN₀, fun N hNpos hdvd => ⟨isIdealSheaf_starIdeal hB hVar hI hL hGC hCG hMonomialDivisorUnit hGS hηV hηS hw hcard N,
    fun R _ => isMonomialIdeal_starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N R, fun R hRV hRη R' hR'N hdom => ?_⟩⟩
  exact hP _ ⟨R, ⟨hRV, hRη⟩, rfl⟩ N hNpos hdvd R hRV hRη rfl R' hR'N hdom

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
