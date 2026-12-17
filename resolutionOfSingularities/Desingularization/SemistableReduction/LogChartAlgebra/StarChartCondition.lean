import Desingularization.SemistableReduction.LogChartAlgebra.StarBlowupComponents
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.StarCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals
universe u

def StarChartCondition {k K : Type u} [Field k] [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K)
    (η : Subalgebra k K) (w : components V (Desingularization.LogRegularModels.pullback X π₀) η → ℚ) (N : ℕ) (R R' : Subalgebra k K) : Prop :=
  Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback X π₀) R' ∧
  (∀ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R', ∃ m₁ ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, ∃ m₂ ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, Desingularization.LogRegularModels.IsUnitIn R' (m' * m₂ / m₁)) ∧
  ∃ ρ ∈ V, R ≤ ρ ∧ R' ≤ ρ ∧ ¬ ρ ≤ η ∧ IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) ρ ∧
    ¬ (components V (Desingularization.LogRegularModels.pullback X π₀) η ⊆ components V (Desingularization.LogRegularModels.pullback X π₀) ρ) ∧
    ∃ (ξ' : Subalgebra k K) (c : ℕ), 0 < c ∧ ξ' ∉ V ∧
      components (Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N)) (Desingularization.LogRegularModels.pullback X π₀) R' = insert ξ' (components V (Desingularization.LogRegularModels.pullback X π₀) ρ) ∧
      ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, (c : ℚ) * (ord (Desingularization.LogRegularModels.pullback X π₀) ξ' m : ℚ) = weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w m

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K}
  {V : Desingularization.LogRegularModels.Model k K} {η : Subalgebra k K} {w : components V (Desingularization.LogRegularModels.pullback X π₀) η → ℚ}

theorem exists_threshold_starChartCondition_on_chart (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hL : LocalToricStructure k) (hGC : ExistsLogChartNearPoint k) (hCG : LogChartPointHasLogCoord k)
    (hMonomialDivisorUnit : MonomialDivisorUnitTimesMonomial k) (hCC : ComponentsEqualChartFacets k) (hCF : LogChartFaceGeneralization k) (hN : NormalizedBlowupChartDescription k) (hBlowupChartEqAdjoinSat : NormalizedBlowupChartEqAdjoinSaturation k)
    (hCS : LogChartSaturatedExtension k) (hStarSubdivisionNormalFan : StarSubdivisionNormalFan) (hGS : IsGoodModelOver X π₀ V) (hηV : η ∈ V) (hηS : IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) η)
    (hw : ∀ ξ, 0 < w ξ) (hint : ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η, ∃ z : ℤ, weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w m = z)
    (hcard : 2 ≤ (components V (Desingularization.LogRegularModels.pullback X π₀) η).ncard) {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hch : IsEtaleLogChart (Desingularization.LogRegularModels.pullback X π₀) A e Q y W a₀) (hAV : Desingularization.LogRegularModels.spec A ⊆ V) {R₀ : Subalgebra k K} (hR₀A : R₀ ∈ Desingularization.LogRegularModels.spec A)
    (hR₀η : R₀ ≤ η) (hpt : ∀ a ∈ Q, Desingularization.LogRegularModels.IsUnitIn R₀ (laurentMonomial e a) → a = 0)
    (hU : ∀ R₁ ∈ Desingularization.LogRegularModels.spec A, ∀ ρ ∈ strata V (Desingularization.LogRegularModels.pullback X π₀), R₁ ≤ ρ → R₀ ≤ ρ) :
    ∃ n, 0 < n ∧ ∀ N, 0 < N → n ∣ N → ∀ R₂ ∈ Desingularization.LogRegularModels.spec A, R₂ ≤ η →
      components V (Desingularization.LogRegularModels.pullback X π₀) R₂ = components V (Desingularization.LogRegularModels.pullback X π₀) R₀ →
      ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N), Desingularization.LogRegularModels.Dominates R' R₂ → StarChartCondition X π₀ V η w N R₂ R' := by
  obtain ⟨D⟩ := nonempty_chartCombinatorialData hI hL hCG hMonomialDivisorUnit hCC hGS hηV hw hint hcard hch hAV hR₀A hR₀η hpt
  obtain ⟨N₀, hN₀, cc, hcc, ψ₀, hψ, hPsiSpec⟩ := hStarSubdivisionNormalFan r Q (Fin D.n) D.φ D.wt hch.2.1 D.memQ D.pointed D.inj
    D.facet D.wnn D.two D.face D.integ
  refine ⟨N₀, hN₀, fun N hNpos hdvd R₂ hR₂A hR₂η hcomp R' hR'N hdom => ?_⟩
  obtain ⟨Γ, hΓfin, hΓ, hcov, hface⟩ := hPsiSpec N hNpos hdvd
  have hJ := isIdealSheaf_starIdeal hB hVar hI hL hGC hCG hMonomialDivisorUnit hGS hηV hηS hw hcard N
  have hGoodNbl := hL.isGoodModelOver_normalizedBlowup K X π₀ V _ hGS hJ (fun R _ => isMonomialIdeal_starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N R)
  have hGen := isGeneratedOn_starIdeal hI hL hCG hMonomialDivisorUnit hGS hηV hηS hw hch hAV hR₀A hR₀η hU (N := N) (Γ := Γ)
    (fun g hg => ⟨(hΓ g hg).1, by rw [D.wsumE g (hΓ g hg).1]; exact (hΓ g hg).2⟩)
    (fun a ha h => hcov a ha (by rw [← D.wsumE a ha]; exact h))
  have hpt₂ := unitFace_eq_zero_of_components_subset hL hCC hGS hch hAV hR₀A hR₂A hpt (fun x hx => by rw [hcomp]; exact hx)
  obtain ⟨hmono, hrest⟩ := components_normalizedBlowup_eq_insert hB hVar hI hL hCG hMonomialDivisorUnit hCC hCF hN hBlowupChartEqAdjoinSat hCS hGS hJ hGoodNbl hch hAV hR₂A hR₂η hpt₂
    (D.ofComponentsEq hcomp) hcc hψ hΓfin (fun g hg => (hΓ g hg).1) hGen hface hR'N hdom
  exact ⟨hGoodNbl.2.2.2.2 R' hR'N, hmono, hrest⟩
end

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.StarCharts
