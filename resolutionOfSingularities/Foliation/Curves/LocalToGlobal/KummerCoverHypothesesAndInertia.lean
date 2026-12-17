import Foliation.Curves.LocalToGlobal.CoordinateDenominatorsGaloisStable

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

theorem co_finite (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : (S.chartCoords c M).Finite :=
  (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)

theorem kummerCover_hypotheses_and_inertiaSet (hS : S.IsStandard) {Ch : ExpansionChoices S} (hOK : Ch.IsValid) (h1 : CoefficientFieldLifts S) (hL2 : ValuationRingPreimageHenselian S)
    (hL4 : ScaledHenselizationPassesDown S) (hD5 : ChartScaledHenselizationIsRegular S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (h5 : BaseMonomialMembership S.residueField S.frame) (hin : ChartRingIndEtaleOverRegularLocal S Ch)
    (hE28 : Algebra.FaithfullyFlatLocalIndEtaleOverEssentiallyEtale.{u}) (hE28n : Algebra.EssentiallyEtaleOverNormalIsNormal.{u}) (hE28r : Algebra.EssentiallyEtaleOverRegularIsRegular.{u})
    (hE29 : Algebra.UnramifiedOverNormalIsEssentiallyEtale.{u}) (hE30 : Algebra.UnramifiedIffLeInertiaField.{u})
    {Cq : Ω → ℝ} (hCq : S.IsCentreBoundAdmissible Cq) {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ}
    (hCM : S.IsScaleChoice Ch Cq c s0 M γT) (hMB : S.ChartMeetsRequirements Ch Cq c s0 M γT)
    (hμ : ∀ ζ : Ω, ζ ^ S.kummerDegree c = 1 → ζ ∈ c.residueField) :
    (∃ (Co : Finset E) (α s : E → E), (Co : Set E) = S.chartCoords c (S.scaleExponent s0 M) ∧
      GaloisChartHypotheses S.affineRing (fun a => ‖S.residueEval a‖) Ch.idealGenerators (S.kummerExtension c) (S.chartInterKummer c (S.scaleExponent s0 M)) Co (S.chartMonomialCoord c) α s) ∧
    (∀ σ : E ≃ₐ[S.functionField] E, (∀ s, s ∈ S.chartInterKummer c (S.scaleExponent s0 M) ↔ σ s ∈ S.chartInterKummer c (S.scaleExponent s0 M)) →
      (∀ s ∈ S.chartInterKummer c (S.scaleExponent s0 M), σ s - s = 0 ∨ (σ s - s)⁻¹ ∉ S.chartInterKummer c (S.scaleExponent s0 M)) →
      (∀ i, σ (S.chartMonomialCoord c i) = S.chartMonomialCoord c i) → (∀ i : Fin S.dim, (i : ℕ) < S.numRoots →
        σ (S.scaledParam (S.scaleExponent s0 M) i) = S.scaledParam (S.scaleExponent s0 M) i) →
      ∀ h ∈ S.kummerExtension c, σ h = h) ∧
    (∀ i, S.chartMonomialCoord c i ^ S.kummerDegree c ∈ S.chartInterKummer c (S.scaleExponent s0 M) ∧ S.chartMonomialCoord c i ^ S.kummerDegree c ∈ S.functionField) ∧
    (∀ i : Fin S.dim, (i : ℕ) < S.numRoots → S.scaledParam (S.scaleExponent s0 M) i ^ S.kummerDegree c ∈ S.chartInterKummer c (S.scaleExponent s0 M) ∧
      S.scaledParam (S.scaleExponent s0 M) i ^ S.kummerDegree c ∈ S.functionField) := by
  classical
  have hc : c.IsTowerChart := hMB.1
  have hM := mv_mem_divisibleValueGroup_and_Lat hCM hMB
  have hMl : ∀ i, S.scaleExponent s0 M i ∈ c.lattice := fun i => (hM i).2
  have hMQ : ∀ i, S.scaleExponent s0 M i ∈ divisibleValueGroup S.residueField := fun i => (hM i).1
  obtain ⟨⟨hPdom, hPic, hPreg, -, -⟩, ⟨hPR, hRic, -⟩, ⟨hFK, hFalg⟩, -⟩ := hin Cq hCq c s0 M γT hCM hMB hμ
  haveI := hPdom; haveI := hPic; haveI := hPreg; haveI := hRic
  obtain ⟨-, ⟨h2a, ⟨hPS, hEss⟩, ⟨hreg, hspan, hdim⟩, -, -⟩, hpart3⟩ :=
    galoisClosureChartEtale_of_extensionFacts S Ch hS hOK h1 hL2 hL4 hD5 h7 hin hE28 hE28n hE28r hE29 hE30 Cq hCq c s0 M γT hCM hMB hμ
  haveI := hreg
  set St := S.chartInterKummer c (S.scaleExponent s0 M)
  have hIC : ∀ h ∈ S.kummerExtension c, IsIntegral (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) h → h ∈ St := by
    intro h hK hI
    have : h ∈ (St : Set E) := by
      rw [h2a]
      exact Algebra.subset_adjoin ⟨h, Algebra.subset_adjoin ⟨hK, hI⟩, 1, Subalgebra.one_mem _,
        one_not_mem_Pw hS, (div_one h).symm⟩
    exact this
  have hfrac := exists_div_Stil_of_mem_kummerExtension hPS hIC hFK hFalg
  have hfracR : ∀ x ∈ S.kummerExtension c, ∃ a ∈ S.chartScaledHenselization c (S.scaleExponent s0 M), ∃ b ∈ S.chartScaledHenselization c (S.scaleExponent s0 M), b ≠ 0 ∧ x = a / b :=
    fun x hx => ktil_subset_fractionSet hS hOK h1 hL2 hL4 hD5 h7 hCM hMB hμ hx
  have hAR := chartAlgebra_le_henselRing hS hOK hL4 h7 hCM hMB
  obtain ⟨hnorm, hIntSt⟩ := stil_isIntegrallyClosed_and_integralClosure_le hPS hEss hE28n hAR hfracR
  set Co := (co_finite c (S.scaleExponent s0 M)).toFinset
  have hCo : (Co : Set E) = S.chartCoords c (S.scaleExponent s0 M) := Set.Finite.coe_toFinset _
  obtain ⟨α, s, h3, h4⟩ := coordinate_monomialDenominators_and_galoisStable hS hOK h1 hL2 hL4 hD5 h7 hCM hMB hμ hspan hdim
    (fun x hx hi => hIntSt ⟨hx, hi⟩) Co hCo
  have hxpCo : ∀ i, S.chartMonomialCoord c i ∈ Co := by
    intro i
    rw [← Finset.mem_coe, hCo]
    exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
  refine ⟨⟨Co, α, s, hCo, ktil_finiteDimensional hS h1 hc, ktil_isGalois hS h1 hc, hreg.toIsLocalRing, fun x hx => hx.2, hfrac,
    fun x hx => mem_Stil_of_mem_Co hS h1 h7 hc hMl (hCo ▸ hx), hxpCo,
    hnorm, hIntSt, stil_eq_localisation_of_integralClosure hS h1 hL2 hD5 h7 hc hM h2a Co hCo, h3, h4,
    fun j => idealGen_mem_prod_chartMonomialCoord_mul_Stil hS hOK h1 hL2 hL4 hD5 h7 h5 hCM hMB j, exists_valuation_on_Stil hS hL2 hD5 hc hM⟩, ?_,
    fun i => chartMonomialCoord_pow_m'_mem_Stil_and_baseField hS h1 h7 hc _ i, fun i hi => omega_pow_m'_mem_Stil_and_baseField hS h1 hc hMl i hi⟩
  intro σ hσS hres hx hω
  exact inertiaSet_fixes_kummerExtension hS h1 h7 hc hMl hMQ hspan hdim (fun τ p => by obtain ⟨_, -, -, hz, -⟩ := (hpart3 τ).2.2.2 p; exact hz) hfrac σ hσS hres hx hω

end

end Foliation.Curves.LocalToGlobal
