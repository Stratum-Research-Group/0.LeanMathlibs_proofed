import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizedBlowupComponents
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
universe u

def IsStarBlowupChartOver {k K : Type u} [Field k] [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K)
    (η : Subalgebra k K) (w : components V (pullback X π₀) η → ℚ) (N : ℕ) (R R' : Subalgebra k K) : Prop :=
  IsLogRegular (pullback X π₀) R' ∧
  (∀ m' ∈ monomials (pullback X π₀) R', ∃ m₁ ∈ monomials (pullback X π₀) R, ∃ m₂ ∈ monomials (pullback X π₀) R, IsUnitIn R' (m' * m₂ / m₁)) ∧
  ∃ ρ ∈ V, R ≤ ρ ∧ R' ≤ ρ ∧ ¬ ρ ≤ η ∧ IsStratum (pullback X π₀) ρ ∧
    ¬ (components V (pullback X π₀) η ⊆ components V (pullback X π₀) ρ) ∧
    ∃ (ξ' : Subalgebra k K) (c : ℕ), 0 < c ∧ ξ' ∉ V ∧
      components (normalizedBlowup V (starIdeal V (pullback X π₀) η w N)) (pullback X π₀) R' = insert ξ' (components V (pullback X π₀) ρ) ∧
      ∀ m ∈ monomials (pullback X π₀) R, (c : ℚ) * (ord (pullback X π₀) ξ' m : ℚ) = weightedOrder V (pullback X π₀) η w m

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} {π₀ : IdealSheaf k K}
  {V : BirationalSpace k K} {η : Subalgebra k K} {w : components V (pullback X π₀) η → ℚ}

theorem exists_dvd_isStarBlowupChartOver_of_logChart (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hL : LocalToricProperties k) (hGC : LogChartOnBasicOpen k) (hCG : LogChartPointHasLogCoord k)
    (hMonomialDivisorUnitMul : MonomialDivisorEqUnitMulMonomial k) (hCC : ComponentsEqChartFacets k) (hCF : LogChartFaceIsUnitFace k) (hN : NormalizedBlowupProperties k) (hBlowupChartEqAdjoinSat : BlowupChartEqAdjoinSaturation k)
    (hCS : LogChartSaturatedBaseChange k) (hStarSubdivisionNormalFan : StarSubdivisionNormalFan) (hGS : IsGoodOver X π₀ V) (hηV : η ∈ V) (hηS : IsStratum (pullback X π₀) η)
    (hw : ∀ ξ, 0 < w ξ) (hint : ∀ m ∈ monomials (pullback X π₀) η, ∃ z : ℤ, weightedOrder V (pullback X π₀) η w m = z)
    (hcard : 2 ≤ (components V (pullback X π₀) η).ncard) {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hch : IsLogChart (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V) {R₀ : Subalgebra k K} (hR₀A : R₀ ∈ spec A)
    (hR₀η : R₀ ≤ η) (hpt : ∀ a ∈ Q, IsUnitIn R₀ (laurentMonomial e a) → a = 0)
    (hU : ∀ R₁ ∈ spec A, ∀ ρ ∈ strata V (pullback X π₀), R₁ ≤ ρ → R₀ ≤ ρ) :
    ∃ n, 0 < n ∧ ∀ N, 0 < N → n ∣ N → ∀ R₂ ∈ spec A, R₂ ≤ η →
      components V (pullback X π₀) R₂ = components V (pullback X π₀) R₀ →
      ∀ R' ∈ normalizedBlowup V (starIdeal V (pullback X π₀) η w N), Dominates R' R₂ → IsStarBlowupChartOver X π₀ V η w N R₂ R' := by
  obtain ⟨D⟩ := logChartData_nonempty hI hL hCG hMonomialDivisorUnitMul hCC hGS hηV hw hint hcard hch hAV hR₀A hR₀η hpt
  obtain ⟨N₀, hN₀, cc, hcc, ψ₀, hψ, hPsiSpec⟩ := hStarSubdivisionNormalFan r Q (Fin D.n) D.φ D.wt hch.2.1 D.memQ D.pointed D.inj
    D.facet D.wnn D.two D.face D.integ
  refine ⟨N₀, hN₀, fun N hNpos hdvd R₂ hR₂A hR₂η hcomp R' hR'N hdom => ?_⟩
  obtain ⟨Γ, hΓfin, hΓ, hcov, hface⟩ := hPsiSpec N hNpos hdvd
  have hJ := isCoherentIdeal_starIdeal hB hVar hI hL hGC hCG hMonomialDivisorUnitMul hGS hηV hηS hw hcard N
  have hIsGoodOverBlowup := hL.isGoodOver_normalizedBlowup K X π₀ V _ hGS hJ (fun R _ => isMonomialIdeal_starIdeal V (pullback X π₀) η w N R)
  have hGen := isGeneratedOn_starIdeal hI hL hCG hMonomialDivisorUnitMul hGS hηV hηS hw hch hAV hR₀A hR₀η hU (N := N) (Γ := Γ)
    (fun g hg => ⟨(hΓ g hg).1, by rw [D.wsumE g (hΓ g hg).1]; exact (hΓ g hg).2⟩)
    (fun a ha h => hcov a ha (by rw [← D.wsumE a ha]; exact h))
  have hpt₂ := eq_zero_of_isUnitIn_of_components_subset hL hCC hGS hch hAV hR₀A hR₂A hpt (fun x hx => by rw [hcomp]; exact hx)
  obtain ⟨hmono, hrest⟩ := components_normalizedBlowup_eq_insert_of_dominates hB hVar hI hL hCG hMonomialDivisorUnitMul hCC hCF hN hBlowupChartEqAdjoinSat hCS hGS hJ hIsGoodOverBlowup hch hAV hR₂A hR₂η hpt₂
    (D.ofCompsEq hcomp) hcc hψ hΓfin (fun g hg => (hΓ g hg).1) hGen hface hR'N hdom
  exact ⟨hIsGoodOverBlowup.2.2.2.2 R' hR'N, hmono, hrest⟩
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts
