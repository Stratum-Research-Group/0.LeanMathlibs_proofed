import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.StarBlowupChartOfLogChart
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} {π₀ : IdealSheaf k K}
  {V : BirationalSpace k K} {η : Subalgebra k K} {w : components V (pullback X π₀) η → ℚ}

theorem exists_dvd_isStarBlowupChartOver_of_components_eq (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hL : LocalToricProperties k) (hGC : LogChartOnBasicOpen k)
    (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hCC : ComponentsEqChartFacets k) (hCF : LogChartFaceIsUnitFace k) (hN : NormalizedBlowupProperties k)
    (hBlowupChartEqAdjoinSaturation : BlowupChartEqAdjoinSaturation k) (hCS : LogChartSaturatedBaseChange k) (hStarSubdivisionNormalFan : StarSubdivisionNormalFan) (hGS : IsGoodOver X π₀ V) (hηV : η ∈ V)
    (hηS : IsStratum (pullback X π₀) η) (hw : ∀ ξ, 0 < w ξ)
    (hint : ∀ m ∈ monomials (pullback X π₀) η, ∃ z : ℤ, weightedOrder V (pullback X π₀) η w m = z)
    (hcard : 2 ≤ (components V (pullback X π₀) η).ncard) (C : Set (Subalgebra k K)) :
    ∃ n, 0 < n ∧ ∀ N, 0 < N → n ∣ N → ∀ R, R ∈ V → R ≤ η → components V (pullback X π₀) R = C →
      ∀ R' ∈ normalizedBlowup V (starIdeal V (pullback X π₀) η w N), Dominates R' R → IsStarBlowupChartOver X π₀ V η w N R R' := by
  have hex : ∀ i : {R : Subalgebra k K // R ∈ V ∧ R ≤ η ∧ components V (pullback X π₀) R = C},
      ∃ (A : Subalgebra k K) (r c d : ℕ) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
        (W : Fin d → K) (a₀ : Fin r → ℤ), IsLogChart (pullback X π₀) A e Q y W a₀ ∧ spec A ⊆ V ∧ i.1 ∈ spec A ∧
        (∀ a ∈ Q, IsUnitIn i.1 (laurentMonomial e a) → a = 0) ∧
        (∀ R₁ ∈ spec A, ∀ ρ ∈ strata V (pullback X π₀), R₁ ≤ ρ → i.1 ≤ ρ) :=
    fun i => exists_isLogChart_at hB hVar hI hL hGC hGS i.2.1
  choose A r c d e Q y W a₀ hA using hex
  obtain ⟨s, hsfin, hcov⟩ := hVar.subcover (fun i => spec (A i)) hGS.2.2.1
    (fun i => isOpenIn_spec (hA i).1.1 (hA i).2.1)
  obtain ⟨n, hn, hP⟩ := exists_pos_forall_dvd_of_finite (fun i N => ∀ R₂ ∈ spec (A i), R₂ ≤ η →
      components V (pullback X π₀) R₂ = components V (pullback X π₀) i.1 →
      ∀ R' ∈ normalizedBlowup V (starIdeal V (pullback X π₀) η w N), Dominates R' R₂ → IsStarBlowupChartOver X π₀ V η w N R₂ R') s hsfin
    (fun i _ => exists_dvd_isStarBlowupChartOver_of_logChart hB hVar hI hL hGC hCG hMonomialDivisorEqUnitMulMonomial hCC hCF hN hBlowupChartEqAdjoinSaturation hCS hStarSubdivisionNormalFan hGS hηV hηS hw hint hcard
      (hA i).1 (hA i).2.1 (hA i).2.2.1 i.2.2.1 (hA i).2.2.2.1 (hA i).2.2.2.2)
  refine ⟨n, hn, fun N hNpos hdvd R hRV hRη hRC R' hR'N hdom => ?_⟩
  have hRi : R ∈ ⋃ i, spec (A i) := Set.mem_iUnion.mpr ⟨⟨R, hRV, hRη, hRC⟩, (hA _).2.2.1⟩
  rw [hcov] at hRi
  obtain ⟨i, hi, hRAi⟩ := Set.mem_iUnion₂.mp hRi
  exact hP i hi N hNpos hdvd R hRAi hRη (hRC.trans i.2.2.2.symm) R' hR'N hdom
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts
universe u

theorem starSubdivisionCharts (k : Type u) [Field k] (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hL : LocalToricProperties k)
    (hGC : LogChartOnBasicOpen k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hCC : ComponentsEqChartFacets k) (hCF : LogChartFaceIsUnitFace k)
    (hN : NormalizedBlowupProperties k) (hBlowupChartEqAdjoinSaturation : BlowupChartEqAdjoinSaturation k) (hCS : LogChartSaturatedBaseChange k) (hStarSubdivisionNormalFan : StarSubdivisionNormalFan) : StarSubdivisionCharts k := by
  intro K _ _ X π₀ V hGS η hηV hηS w hw hint hcard
  have hsub := pullback_subset_of_isGoodOver hGS
  have hcls : ((fun R => components V (pullback X π₀) R) '' {R | R ∈ V ∧ R ≤ η}).Finite := by
    apply ((hL.strata K X π₀ V hGS).image (fun R => components V (pullback X π₀) R)).subset
    rintro C ⟨R, ⟨hRV, -⟩, rfl⟩
    obtain ⟨ρ, hρV, hRρ, hρS, -, hρc⟩ := hL.face K X π₀ V hGS R hRV 1 (one_mem_monomials (hsub _))
    refine ⟨ρ, ⟨hρV, hρS⟩, ?_⟩
    ext ξ
    constructor
    · intro hξ
      exact ⟨hξ.1, hRρ.trans hξ.2.1, hξ.2.2⟩
    · intro hξ
      exact ⟨hξ.1, (hρc ξ hξ).mpr (ord_one_eq_zero_of_mem hL hGS hξ.1 hξ.2.2), hξ.2.2⟩
  obtain ⟨N₀, hN₀, hP⟩ := exists_pos_forall_dvd_of_finite (fun C N => ∀ R, R ∈ V → R ≤ η → components V (pullback X π₀) R = C →
      ∀ R' ∈ normalizedBlowup V (starIdeal V (pullback X π₀) η w N), Dominates R' R → IsStarBlowupChartOver X π₀ V η w N R R') _ hcls
    (fun C _ => exists_dvd_isStarBlowupChartOver_of_components_eq hB hVar hI hL hGC hCG hMonomialDivisorEqUnitMulMonomial hCC hCF hN hBlowupChartEqAdjoinSaturation hCS hStarSubdivisionNormalFan hGS hηV hηS hw hint hcard C)
  refine ⟨N₀, hN₀, fun N hNpos hdvd => ⟨isCoherentIdeal_starIdeal hB hVar hI hL hGC hCG hMonomialDivisorEqUnitMulMonomial hGS hηV hηS hw hcard N,
    fun R _ => isMonomialIdeal_starIdeal V (pullback X π₀) η w N R, fun R hRV hRη R' hR'N hdom => ?_⟩⟩
  exact hP _ ⟨R, ⟨hRV, hRη⟩, rfl⟩ N hNpos hdvd R hRV hRη rfl R' hR'N hdom

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
