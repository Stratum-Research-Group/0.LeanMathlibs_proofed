import Foliation.Curves.GlobalStep.ValuationChartDataAndLocalProps
import Foliation.Curves.GlobalStep.BlowupIdealsOnRootChart
import Foliation.Curves.GlobalStep.IntegralClosureInclusion
import Foliation.Curves.GlobalStep.KummerCoverDerivation
import Foliation.Curves.GlobalStep.PowersOfIteratedDerivatives
import Foliation.Curves.GlobalStep.TauIdealsDefinition
import Foliation.Curves.GlobalStep.ImprovingStructures

set_option linter.style.haveILetI false

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section

section val
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem valuation_le_of_mem_spanIn_of_restrict {μ : AddValuation L (WithTop ℤ)} {ν : AddValuation K (WithTop ℤ)} {n : ℕ}
    (hres : ∀ x : K, μ (algebraMap K L x) = n • ν x) {R₁ : Subalgebra k K} (hR₁ : ∀ y ∈ R₁, 0 ≤ ν y) {g x : K}
    (hx : x ∈ spanIn R₁ {g}) : μ (algebraMap K L g) ≤ μ (algebraMap K L x) := by
  unfold spanIn at hx
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx
  obtain ⟨r, rfl⟩ := hx
  rw [Subalgebra.smul_def, smul_eq_mul, map_mul, AddValuation.map_mul]
  exact le_add_of_nonneg_left (by rw [hres]; exact nsmul_nonneg (hR₁ _ r.2) n)

theorem valuation_div_eq_zero_and_inv_mem {μ : AddValuation L (WithTop ℤ)} {ξ : Subalgebra k L} (hO : ∀ y ∈ ξ, 0 ≤ μ y)
    (hU : ∀ y ∈ ξ, μ y = 0 → y⁻¹ ∈ ξ) {y ε : L} (hy : y ≠ 0) (hε : ε ≠ 0) (hyξ : y / ε ∈ ξ)
    (hle : μ y ≤ μ ε) : μ (y / ε) = 0 ∧ ε / y ∈ ξ := by
  obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero μ (div_ne_zero hy hε)
  obtain ⟨c, hc⟩ := exists_int_val_eq_of_ne_zero μ hε
  have e1 : y / ε * ε = y := div_mul_cancel₀ _ hε
  have h3 := congrArg μ e1
  rw [AddValuation.map_mul, ha, hc] at h3
  rw [← h3, hc, ← WithTop.coe_add, WithTop.coe_le_coe] at hle
  have h5 := hO _ hyξ
  rw [ha] at h5
  have h6 : (0 : ℤ) ≤ a := by exact_mod_cast h5
  have ha0 : a = 0 := by omega
  have hz : μ (y / ε) = 0 := by rw [ha, ha0]; rfl
  refine ⟨hz, ?_⟩
  have := hU _ hyξ hz
  rwa [inv_div] at this

end val

section main
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}

theorem valuationChartData_chart_memberships (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingSecondBlowupData D X W β) {ν : AddValuation K (WithTop ℤ)}
    {R R₀ : Subalgebra k K} (hC : IsCentredConfig G ν R R₀) {L : Type u} [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] (d : ValuationChartData G ν R₀ L) :
    (∀ x ∈ d.chart.A', d.chart.δ x ∈ d.chart.A') ∧ d.chart.T d.tauIndex ∈ d.chart.A ∧ d.chart.T d.boundaryIndex ∈ d.chart.A ∧
      d.chart.t d.tauIndex ∈ d.chart.A' ∧ algebraMap K L (d.chart.T d.boundaryIndex) ∈ d.chart.A' ∧
      (∀ a ∈ d.chart.A, algebraMap K L a ∈ d.chart.A') ∧ IsNormalVariety G.pairData.structureSpace₀ := by
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have hW₀M : IsPrincipalizingBlowupModel D X G.pairData.normalizedBlowup₀ := isPrincipalizingBlowupModel_nbl_of_isFrameSupportedIdeal hX hF G.pairData.isFrameSupportedIdeal_isStructure₀.1
  have hVχpg : IsPreGood D X G.pairData.normalizedBlowup₀ G.pairData.chiNonnegPart₀ :=
    GluingBlowupData.isPreGood_of_subset G.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1 (GluingDivisorData.isOpenIn_chiNonnegPart₀ hX hF G.pairData) (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ G.pairData)
  have hδA := kummerChart_derivation_mem_of_rootScaledDerivationPreservesKummerNormalisation rootScaledDerivationPreservesKummerNormalisation hX hW₀M hVχpg d.chart
  have hW₀v : IsNormalVariety G.pairData.normalizedBlowup₀ := GluingDivisorData.isVariety_normalizedBlowup₀ hX hF G.pairData
  have hV₀v : IsNormalVariety G.pairData.structureSpace₀ :=
    (ChartProperties.normalVarietyProperties k).openVar K _ _ hW₀v (GluingDivisorData.isOpenIn_structureSpace₀ G.pairData) ⟨R₀, GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ G.pairData hC.2.2.2.1⟩
  have hsubV : ∀ R' ∈ spec d.chart.A, R' ∈ G.pairData.structureSpace₀ := fun R' hR' => GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ G.pairData (d.chart.spec_subset hR')
  have hT0 : d.chart.T d.tauIndex ∈ d.chart.A := by
    refine hb.mem_local.2 (fun R' hR' => ?_)
    have h1 : d.chart.T d.tauIndex ∈ G.divisorData.Iτ R' := by rw [d.hτ R' hR']; exact mem_spanIn_singleton_self R' _
    exact isCoherentIdeal_subset hV₀v (GluingDivisorData.isCoherentIdeal_Iτ G.divisorData) (hsubV R' hR') h1
  have hT1 : d.chart.T d.boundaryIndex ∈ d.chart.A := by
    refine hb.mem_local.2 (fun R' hR' => ?_)
    have h1 : d.chart.T d.boundaryIndex ∈ G.divisorData.bIdeal R' := by rw [d.boundaryIdeal_eq R' hR']; exact mem_spanIn_singleton_self R' _
    exact isCoherentIdeal_subset hV₀v (GluingDivisorData.isCoherentIdeal_Ib G.divisorData) (hsubV R' hR') h1
  have hmemA' : ∀ x, x ∈ d.chart.A' ↔ IsIntegral d.chart.A x := fun x => by rw [← SetLike.mem_coe, d.chart.A'_eq]; rfl
  have hAA' : ∀ a ∈ d.chart.A, algebraMap K L a ∈ d.chart.A' := fun a ha =>
    (hmemA' _).2 (isIntegral_algebraMap (R := d.chart.A) (A := L) (x := ⟨a, ha⟩))
  have ht : d.chart.t d.tauIndex ∈ d.chart.A' := by
    refine (hmemA' _).2 (IsIntegral.of_pow d.chart.m_pos ?_)
    rw [d.chart.t_pow]
    exact isIntegral_algebraMap (R := d.chart.A) (A := L) (x := ⟨_, hT0⟩)
  exact ⟨hδA, hT0, hT1, ht, hAA' _ hT1, hAA', hV₀v⟩

theorem localRing_le_of_normal_dominated (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingSecondBlowupData D X W β) {ν : AddValuation K (WithTop ℤ)}
    {R R₀ : Subalgebra k K} (hC : IsCentredConfig G ν R R₀) (hνR : IsNormalizedValuationOf ν (R : Set K))
    {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (d : ValuationChartData G ν R₀ L)
    {e e' : L} (hM : d.IsLeastValuePair e e') {ρ : L} (hρ : ρ = d.ratioElement e e' ∨ ρ = (d.ratioElement e e')⁻¹)
    (ξ : Subalgebra k L) (hN : IsNormal ξ) (hO : ∀ y ∈ ξ, 0 ≤ d.μ y) (hU : ∀ y ∈ ξ, d.μ y = 0 → y⁻¹ ∈ ξ)
    (hBqξ : Algebra.adjoin k (ratioAlgebraGenerators (d.chart.A' : Set L) d.firstTauIdeal d.secondTauIdeal e e' ρ) ≤ ξ) :
    ∀ y ∈ R, algebraMap K L y ∈ ξ := by
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨hδA, -, -, ht, hT1A, hAA', hV₀v⟩ := valuationChartData_chart_memberships hX hF G hC d
  have hres := d.restrict_eq_nsmul
  have hνR' : ∀ y ∈ R, 0 ≤ ν y := fun y hy => (mem_iff_val_nonneg hνR y).1 hy
  obtain ⟨he1I, he2I, he0, he'0, -, -⟩ := hM
  set Bq := Algebra.adjoin k (ratioAlgebraGenerators (d.chart.A' : Set L) d.firstTauIdeal d.secondTauIdeal e e' ρ) with hBqdef
  have hA'Bq : d.chart.A' ≤ Bq := fun y hy => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl hy)))
  have hI1Bq : ∀ y ∈ d.firstTauIdeal, y / e ∈ Bq := fun y hy => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨y, hy, rfl⟩)))
  have hI2Bq : ∀ y ∈ d.secondTauIdeal, y / e' ∈ Bq := fun y hy => Algebra.subset_adjoin (Or.inl (Or.inr ⟨y, hy, rfl⟩))
  have hρξ : ρ ∈ ξ := hBqξ (Algebra.subset_adjoin (Or.inr rfl))
  have hAξ : ∀ a ∈ d.chart.A, algebraMap K L a ∈ ξ := fun a ha => hBqξ (hA'Bq (hAA' a ha))

  have hR₀χ : R₀ ∈ G.pairData.chiNonnegPart₀ := hC.2.2.2.1
  have hdR₀ : Dominates R R₀ := hC.2.2.2.2
  have hR₀V : R₀ ∈ G.pairData.structureSpace₀ := GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ G.pairData hR₀χ
  have hR₀V' : R₀ ∈ G.divisorData.blowupData.pairData.chiOrPsiLeOnePart := Or.inl hR₀χ
  have hV₀'v : IsNormalVariety G.divisorData.blowupData.pairData.chiOrPsiLeOnePart := GluingDivisorData.isVariety_V₀' hX hF G.divisorData ⟨R₀, hR₀V'⟩
  have hRs : R ∈ normalizedBlowup G.centreBlowup G.secondBlowupCentre := by rw [← sig0_eq_nbl hX hF bracketPushforwardIntegralClosureBound G]; exact hC.1
  obtain ⟨R₁, hR₁, j, hj, hj0, A₀, hA₀, hRA₀, hdR⟩ := hRs
  have hR₁S : R₁ ∈ G.divisorData.centreBlowup := hR₁
  obtain ⟨R₂, hR₂, j', hj', hj'0, A₁, hA₁, hR₁A₁, hd₁⟩ := hR₁S
  have hlocR : IsLocalSubalgebra R := GluingDivisorData.isLocalSubalgebra_of_mem_spec hRA₀
  have hlocR₁ : IsLocalSubalgebra R₁ := GluingDivisorData.isLocalSubalgebra_of_mem_spec hR₁A₁
  have h20 : R₂ = R₀ := (ChartProperties.normalVarietyProperties k).dom_eq hV₀'v hR₂ hR₀V' hlocR (Seeing.dominates_trans hdR hd₁) hdR₀
  subst h20
  have hνR₁ : ∀ y ∈ R₂, 0 ≤ ν y := fun y hy => hνR' y (hdR₀.1 hy)

  have hR₀ξ : ∀ y ∈ R₂, algebraMap K L y ∈ ξ := map_mem_of_mem_spec_of_map_mem hres hU hAξ d.mem_spec_chart hνR₁

  have f2a := tauBracketSup_div_mem_and_exists_le d.chart d.chart_index_eq G.divisorData.isTwistedBracketPower_centre d.tauIndex d.hτ d.firstGens d.firstGens_generate hδA ht (Jx := G.divisorData.bIdeal) d.mem_spec_chart (d.boundaryIdeal_eq R₂ d.mem_spec_chart) hT1A d.μ
    d.nonneg_on_integralClosure he0 he1I
  have hT1MA : algebraMap K L (d.chart.T d.boundaryIndex ^ G.divisorData.twistExp) ∈ d.chart.A' := by
    rw [map_pow]; exact Subalgebra.pow_mem _ hT1A _
  have he2I' : e' ∈ ((Submodule.span d.chart.A' (tauBracketGenerators d.chart.δ (d.chart.t d.tauIndex) (fun i => algebraMap K L (d.secondGens i)))) ^
      G.divisorData.tauMult ⊔ Submodule.span d.chart.A' {algebraMap K L (d.chart.T d.boundaryIndex ^ G.divisorData.twistExp)} : Submodule d.chart.A' L) := by
    rw [map_pow]; exact he2I
  have f2b := tauBracketSup_div_mem_and_exists_le d.chart d.chart_index_eq G.divisorData.isTwistedBracketPower_twisted d.tauIndex d.hτ d.secondGens d.secondGens_generate hδA ht (Jx := powIdeal G.divisorData.bIdeal G.divisorData.twistExp) d.mem_spec_chart
    (powIdeal_eq_spanIn_pow_of_principal (d.boundaryIdeal_eq R₂ d.mem_spec_chart) G.divisorData.twistExp) hT1MA d.μ d.nonneg_on_integralClosure he'0 he2I'
  have hc1 : ∀ x ∈ G.divisorData.firstCentreIdeal R₂, algebraMap K L x / e ∈ ξ :=
    f2a.1 Bq ξ hA'Bq hI1Bq hN hBqξ hR₀ξ
  have hc2 : ∀ x ∈ G.divisorData.secondCentreIdeal R₂, algebraMap K L x / e' ∈ ξ := by
    refine f2b.1 Bq ξ hA'Bq ?_ hN hBqξ hR₀ξ
    intro y hy; rw [map_pow] at hy; exact hI2Bq y hy
  obtain ⟨a₀, ha₀, ha₀e⟩ := f2a.2
  obtain ⟨b₀, hb₀, hb₀e⟩ := f2b.2

  have ex1 : extendByUnitIdeal G.divisorData.blowupData.pairData.chiNonnegPart₀ G.divisorData.firstCentreIdeal R₂ = G.divisorData.firstCentreIdeal R₂ := if_pos hR₀χ
  have ex2 : extendByUnitIdeal G.divisorData.blowupData.pairData.chiNonnegPart₀ G.divisorData.secondCentreIdeal R₂ = G.divisorData.secondCentreIdeal R₂ := if_pos hR₀χ
  set J12 := mulIdeal (extendByUnitIdeal G.divisorData.blowupData.pairData.chiNonnegPart₀ G.divisorData.firstCentreIdeal) (extendByUnitIdeal G.divisorData.blowupData.pairData.chiNonnegPart₀ G.divisorData.secondCentreIdeal) R₂ with hJ12
  have hee0 : e * e' ≠ 0 := mul_ne_zero he0 he'0
  have hJ12ξ : ∀ x ∈ J12, algebraMap K L x / (e * e') ∈ ξ := by
    refine div_mem_of_mem_spanIn hR₀ξ ?_
    rintro s ⟨a, ha, b, hb', rfl⟩
    rw [ex1] at ha; rw [ex2] at hb'
    rw [map_mul, mul_div_mul_comm]
    exact Subalgebra.mul_mem _ (hc1 a ha) (hc2 b hb')
  have hx₀ : a₀ * b₀ ∈ J12 := Submodule.subset_span ⟨a₀, by rw [ex1]; exact ha₀, b₀, by rw [ex2]; exact hb₀, rfl⟩
  have hx₀e : d.μ (algebraMap K L (a₀ * b₀)) ≤ d.μ (e * e') := by
    rw [map_mul, AddValuation.map_mul, AddValuation.map_mul]; exact add_le_add ha₀e hb₀e
  have hA₁R : A₁ ≤ R := le_trans (GluingDivisorData.le_of_mem_spec hR₁A₁) hdR.1
  have hJ12ν : ∀ x ∈ J12, 0 ≤ ν (x / j') := by
    intro x hx
    refine hνR' _ (hA₁R ?_)
    rw [hA₁]
    exact GluingDivisorData.le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩))
  have hJ12' := chart_ratio_mem_of_valuation_le hres hO hU hj'0 hj' hJ12ν hee0 hJ12ξ hx₀ hx₀e
  have hR₁ξ : ∀ y ∈ R₁, algebraMap K L y ∈ ξ :=
    map_mem_nbl_chart_of_normal hres hU hN hR₀ξ hJ12' (hA₁ ▸ hR₁A₁) (fun y hy => hνR' y (hdR.1 hy))
  have hνR₁' : ∀ y ∈ R₁, 0 ≤ ν y := fun y hy => hνR' y (hdR.1 hy)

  obtain ⟨e₁, e₂, h1, h2, he1, he2⟩ := GluingDivisorData.exists_generators_firstCentreIdeal_secondCentreIdeal_of_mem_Sig' hX hF G.divisorData hR₁
  have hp1 : pullback G.divisorData.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal G.divisorData.blowupData.pairData.chiNonnegPart₀ G.divisorData.firstCentreIdeal) R₁ = spanIn R₁ (G.divisorData.firstCentreIdeal R₂) := by
    rw [pull_eq_spanIn hV₀'v _ hR₀V' hlocR₁ hd₁, ex1]
  have hp2 : pullback G.divisorData.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal G.divisorData.blowupData.pairData.chiNonnegPart₀ G.divisorData.secondCentreIdeal) R₁ = spanIn R₁ (G.divisorData.secondCentreIdeal R₂) := by
    rw [pull_eq_spanIn hV₀'v _ hR₀V' hlocR₁ hd₁, ex2]
  have he1m : e₁ ∈ spanIn R₁ (G.divisorData.firstCentreIdeal R₂) := by rw [← hp1, he1]; exact mem_spanIn_singleton_self R₁ e₁
  have he2m : e₂ ∈ spanIn R₁ (G.divisorData.secondCentreIdeal R₂) := by rw [← hp2, he2]; exact mem_spanIn_singleton_self R₁ e₂
  have he1ξ : algebraMap K L e₁ / e ∈ ξ := div_mem_of_mem_spanIn hR₁ξ hc1 e₁ he1m
  have he2ξ : algebraMap K L e₂ / e' ∈ ξ := div_mem_of_mem_spanIn hR₁ξ hc2 e₂ he2m
  have ha₀1 : a₀ ∈ spanIn R₁ {e₁} := by rw [← he1, hp1]; exact Submodule.subset_span ha₀
  have hb₀2 : b₀ ∈ spanIn R₁ {e₂} := by rw [← he2, hp2]; exact Submodule.subset_span hb₀
  have hι1 : algebraMap K L e₁ ≠ 0 := (map_ne_zero _).2 h1
  have hι2 : algebraMap K L e₂ ≠ 0 := (map_ne_zero _).2 h2
  obtain ⟨hu1, hu1ξ⟩ := valuation_div_eq_zero_and_inv_mem hO hU hι1 he0 he1ξ (le_trans (valuation_le_of_mem_spanIn_of_restrict hres hνR₁' ha₀1) ha₀e)
  obtain ⟨hu2, hu2ξ⟩ := valuation_div_eq_zero_and_inv_mem hO hU hι2 he'0 he2ξ (le_trans (valuation_le_of_mem_spanIn_of_restrict hres hνR₁' hb₀2) hb₀e)

  have hmN : G.divisorData.tauMult * G.divisorData.deltaDiffMult ∣ G.secondMult := G.isSecondBlowupMultiple.2
  have hmm : G.divisorData.tauMult ∣ G.secondMult := dvd_trans (dvd_mul_right _ _) hmN
  set q := G.secondMult / G.divisorData.tauMult with hq
  set q' := G.secondMult / (G.divisorData.tauMult * G.divisorData.deltaDiffMult) with hq'
  have hmq : G.divisorData.tauMult * q = G.secondMult := Nat.mul_div_cancel' hmm
  have hmq' : G.divisorData.tauMult * G.divisorData.deltaDiffMult * q' = G.secondMult := Nat.mul_div_cancel' hmN
  have ht0 : d.chart.t d.tauIndex ≠ 0 := by
    intro h0
    have := d.chart.t_pow d.tauIndex
    rw [h0, zero_pow d.chart.m_pos.ne'] at this
    exact d.chart.T_ne_zero d.tauIndex ((map_eq_zero _).1 this.symm)
  have htT : algebraMap K L (d.chart.T d.tauIndex ^ q) = d.chart.t d.tauIndex ^ G.secondMult := by
    rw [map_pow, ← d.chart.t_pow, d.chart_index_eq, ← pow_mul, hmq]
  have hOτ : G.divisorData.tauPowIdeal G.secondMult R₁ = spanIn R₁ (powIdeal G.divisorData.Iτ q R₂) := pull_eq_spanIn hV₀v _ hR₀V hlocR₁ hd₁
  have hpw : powIdeal G.divisorData.Iτ q R₂ = spanIn R₂ {d.chart.T d.tauIndex ^ q} := powIdeal_eq_spanIn_pow_of_principal (d.hτ R₂ d.mem_spec_chart) q
  have hOmH : G.divisorData.defectIdeal G.secondMult R₁ = spanIn R₁ {(e₂ / e₁ ^ G.divisorData.twistExp) ^ q'} := GluingDivisorData.defectIdeal_eq_spanIn G.divisorData G.secondMult h1 he1 he2
  have hc3 : G.secondBlowupCentre R₁ = spanIn R₁ (G.divisorData.tauPowIdeal G.secondMult R₁ ∪ G.divisorData.defectIdeal G.secondMult R₁) := rfl
  set W₀ : L := (e' / e ^ G.divisorData.twistExp) ^ q' with hW₀
  set u : L := ((algebraMap K L e₂ / e') * (e / algebraMap K L e₁) ^ G.divisorData.twistExp) ^ q' with hu
  have huξ : u ∈ ξ := Subalgebra.pow_mem _ (Subalgebra.mul_mem _ he2ξ (Subalgebra.pow_mem _ hu1ξ _)) _
  have hu0 : d.μ u = 0 := by
    rw [hu, AddValuation.map_pow, AddValuation.map_mul, AddValuation.map_pow, hu2,
      show e / algebraMap K L e₁ = (algebraMap K L e₁ / e)⁻¹ from (inv_div _ _).symm, AddValuation.map_inv, hu1]
    simp
  have hW₀0 : W₀ ≠ 0 := pow_ne_zero _ (div_ne_zero he'0 (pow_ne_zero _ he0))
  have hgen : algebraMap K L ((e₂ / e₁ ^ G.divisorData.twistExp) ^ q') = u * W₀ := by
    rw [hu, hW₀, ← mul_pow, map_pow, map_div₀, map_pow]
    congr 1
    field_simp
    rw [← mul_pow]
    congr 1
    field_simp
  have hrW : (d.ratioElement e e') ^ q' * W₀ = d.chart.t d.tauIndex ^ G.secondMult := by
    unfold ValuationChartData.ratioElement ValuationChartData.tauRoot
    rw [hW₀, ← mul_pow]
    have : d.chart.t d.tauIndex ^ (G.divisorData.tauMult * G.divisorData.deltaDiffMult) * e ^ G.divisorData.twistExp / e' * (e' / e ^ G.divisorData.twistExp) =
        d.chart.t d.tauIndex ^ (G.divisorData.tauMult * G.divisorData.deltaDiffMult) := by field_simp
    rw [this, ← pow_mul, hmq']
  have hr0 : d.ratioElement e e' ≠ 0 := by
    unfold ValuationChartData.ratioElement
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ he0)) he'0
  obtain ⟨ε₃, hε₃0, hε₃, x₀, hx₀3, hx₀3e⟩ : ∃ ε₃ : L, ε₃ ≠ 0 ∧ (∀ x ∈ G.secondBlowupCentre R₁, algebraMap K L x / ε₃ ∈ ξ) ∧
      ∃ x₀ ∈ G.secondBlowupCentre R₁, d.μ (algebraMap K L x₀) ≤ d.μ ε₃ := by
    have hc3sub : ∀ ε : L, algebraMap K L (d.chart.T d.tauIndex ^ q) / ε ∈ ξ →
        algebraMap K L ((e₂ / e₁ ^ G.divisorData.twistExp) ^ q') / ε ∈ ξ → ∀ x ∈ G.secondBlowupCentre R₁, algebraMap K L x / ε ∈ ξ := by
      intro ε hε1 hε2
      rw [hc3]
      refine div_mem_of_mem_spanIn hR₁ξ ?_
      rintro s (hs | hs)
      · rw [hOτ] at hs
        refine div_mem_of_mem_spanIn hR₁ξ ?_ s hs
        rw [hpw]
        refine div_mem_of_mem_spanIn hR₀ξ ?_
        intro z hz; rw [Set.mem_singleton_iff.1 hz]; exact hε1
      · rw [hOmH] at hs
        refine div_mem_of_mem_spanIn hR₁ξ ?_ s hs
        intro z hz; rw [Set.mem_singleton_iff.1 hz]; exact hε2
    have hmemOτ : d.chart.T d.tauIndex ^ q ∈ G.secondBlowupCentre R₁ := by
      rw [hc3]
      refine Submodule.subset_span (Or.inl ?_)
      rw [hOτ]
      refine Submodule.subset_span ?_
      rw [hpw]; exact mem_spanIn_singleton_self R₂ _
    have hmemOmH : (e₂ / e₁ ^ G.divisorData.twistExp) ^ q' ∈ G.secondBlowupCentre R₁ := by
      rw [hc3]
      refine Submodule.subset_span (Or.inr ?_)
      rw [hOmH]; exact mem_spanIn_singleton_self R₁ _
    rcases hρ with rfl | rfl
    · refine ⟨W₀, hW₀0, hc3sub W₀ ?_ ?_, _, hmemOmH, ?_⟩
      · rw [htT, ← hrW, mul_div_assoc, div_self hW₀0, mul_one]; exact Subalgebra.pow_mem _ hρξ _
      · rw [hgen, mul_div_assoc, div_self hW₀0, mul_one]; exact huξ
      · rw [hgen, AddValuation.map_mul, hu0, zero_add]
    · refine ⟨d.chart.t d.tauIndex ^ G.secondMult, pow_ne_zero _ ht0, hc3sub _ ?_ ?_, _, hmemOτ, ?_⟩
      · rw [htT, div_self (pow_ne_zero _ ht0)]; exact Subalgebra.one_mem _
      · rw [hgen, ← hrW, mul_div_mul_right _ _ hW₀0, div_eq_mul_inv, ← inv_pow]
        exact Subalgebra.mul_mem _ huξ (Subalgebra.pow_mem _ hρξ _)
      · rw [htT]
  have hJ3ν : ∀ x ∈ G.secondBlowupCentre R₁, 0 ≤ ν (x / j) := by
    intro x hx
    refine hνR' _ (GluingDivisorData.le_of_mem_spec hRA₀ ?_)
    rw [hA₀]
    exact GluingDivisorData.le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩))
  have hJ3' := chart_ratio_mem_of_valuation_le hres hO hU hj0 hj hJ3ν hε₃0 hε₃ hx₀3 hx₀3e
  exact map_mem_nbl_chart_of_normal hres hU hN hR₁ξ hJ3' (hA₀ ▸ hRA₀) hνR'

end main

end

section
open GlobalStep

theorem ratioAlgebraHasCentreAtPrimeDivisor : RatioAlgebraHasCentreAtPrimeDivisor.{u} := by
  intro k K _ _ _ _ D X W β hX hF G ν R R₀ hC hRd hνR L _ _ _ _ d e e' hM
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hδA, -, -, ht, hT1A, hAA', -⟩ := valuationChartData_chart_memberships hX hF G hC d

  have hgint : ∀ x ∈ insert d.chart.g (Set.range d.chart.t), IsIntegral K x := by
    rintro z (rfl | ⟨i, rfl⟩)
    · exact IsIntegral.of_pow d.chart.m_pos (by rw [d.chart.g_pow]; exact isIntegral_algebraMap)
    · exact IsIntegral.of_pow d.chart.m_pos (by rw [d.chart.t_pow]; exact isIntegral_algebraMap)
  haveI : FiniteDimensional K L := by
    have h := IntermediateField.finiteDimensional_adjoin hgint
    rw [d.chart.adjoin_eq_top] at h
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have hA'c : IsAffineChart d.chart.A' := isChart_integralClosure_of_finite d.chart.A d.chart.isChart (insert d.chart.g (Set.range d.chart.t))
    ((Set.finite_range _).insert _) (fun z hz => (hgint z hz).isAlgebraic) d.chart.adjoin_eq_top d.chart.A' d.chart.A'_eq
  obtain ⟨hA'n, -, -, -⟩ := Localizations.isNoetherian_isNormal_finiteType_of_isChart hA'c
  haveI := hA'n

  have hfA : ∀ i, algebraMap K L (d.firstGens i) ∈ d.chart.A' := fun i => hAA' _ (d.firstGens_generate.1 ⟨i, rfl⟩)
  have hfA' : ∀ i, algebraMap K L (d.secondGens i) ∈ d.chart.A' := fun i => hAA' _ (d.secondGens_generate.1 ⟨i, rfl⟩)
  have hg1 := tauBracketGenerators_subset d.chart.δ d.chart.A' hδA ht _ hfA
  have hg2 := tauBracketGenerators_subset d.chart.δ d.chart.A' hδA ht _ hfA'
  have hI1 := span_tauBracketGenerators_pow_sup_le_one d.chart d.tauIndex d.firstGens G.divisorData.tauMult hg1 hT1A
  have hT1MA : algebraMap K L (d.chart.T d.boundaryIndex ^ G.divisorData.twistExp) ∈ d.chart.A' := by
    rw [map_pow]; exact Subalgebra.pow_mem _ hT1A _
  have hI2 := span_tauBracketGenerators_pow_sup_le_one d.chart d.tauIndex d.secondGens G.divisorData.tauMult hg2 hT1MA
  rw [map_pow] at hI2

  have hW''v : IsNormalVariety (normalizedBlowup W G.secondModelIdeal) := Seeing.isVariety_of_isPrincipalizingBlowupModel hX (isPrincipalizingBlowupModel_nbl_of_isFrameSupportedIdeal hX hF G.secondBlowupOpenInModel.1)
  obtain ⟨B, hBc, hRB, -⟩ := (ChartProperties.normalVarietyProperties k).pt hW''v hRd.1
  obtain ⟨p, hp, hRp⟩ := hRB
  haveI := hp
  have hp1 : p.height = 1 := by
    letI : Algebra B (localizationAt B p) := (Subalgebra.inclusion (le_localizationAt B p)).toRingHom.toAlgebra
    have hl := Localizations.isLocalizationAtPrime_localizationAt hp (le_localizationAt B p)
    have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height p (localizationAt B p)
    have hRd2 : ringKrullDim (localizationAt B p) = 1 := hRp ▸ hRd.2
    rw [hRd2] at h1
    exact_mod_cast h1.symm
  have hνB : IsNormalizedValuationOf ν (localizationAt B p : Set K) := hRp ▸ hνR
  have hBR : ∀ b ∈ B, b ∈ R := fun b hb => by rw [hRp]; exact le_localizationAt B p hb

  have hfπ : 0 < d.μ d.zLocusEquation := by
    unfold ValuationChartData.zLocusEquation
    rw [d.restrict_eq_nsmul, withTopInt_nsmul_pos_iff d.ramificationIndex_pos]
    have hRmem : d.chart.T d.iπ ∈ nonUnits R := hC.2.2.2.2.2 d.hπ
    refine ((hC.2.1 _ hRmem.1).2).2 ?_
    by_cases h0 : d.chart.T d.iπ = 0
    · left; exact h0
    · right; intro hinv; exact hRmem.2 ⟨hRmem.1, h0, hinv⟩
  have key : ∀ ρ : L, (ρ = d.ratioElement e e' ∨ ρ = (d.ratioElement e e')⁻¹) → 0 ≤ d.μ ρ →
      RatioAlgebraHasCentre d.chart.A' d.firstTauIdeal d.secondTauIdeal e e' ρ d.zLocusEquation d.μ := by
    intro ρ hρ hρμ
    have hBqFG := adjoin_ratioAlgebraGenerators_fg hA'c.1 hI1 hI2 e e' ρ
    have hA'Bq : d.chart.A' ≤ Algebra.adjoin k (ratioAlgebraGenerators (d.chart.A' : Set L) d.firstTauIdeal d.secondTauIdeal e e' ρ) :=
      fun y hy => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl hy)))
    have hBqFrac : ∀ x : L, ∃ a ∈ Algebra.adjoin k (ratioAlgebraGenerators (d.chart.A' : Set L) d.firstTauIdeal d.secondTauIdeal e e' ρ),
        ∃ b ∈ Algebra.adjoin k (ratioAlgebraGenerators (d.chart.A' : Set L) d.firstTauIdeal d.secondTauIdeal e e' ρ), b ≠ 0 ∧ x = a / b := by
      intro x; obtain ⟨a, ha, b, hb', hb0, rfl⟩ := hA'c.2.1 x; exact ⟨a, hA'Bq ha, b, hA'Bq hb', hb0, rfl⟩
    have hk : ∀ c : k, 0 ≤ d.μ (algebraMap k L c) := fun c => d.nonneg_on_integralClosure _ (Subalgebra.algebraMap_mem _ c)
    have hBqμ := valuation_nonneg_on_adjoin_ratioAlgebraGenerators d.μ d.nonneg_on_integralClosure hk hM.2.2.1 hM.2.2.2.1 hM.2.2.2.2.1 hM.2.2.2.2.2 hρμ
    obtain ⟨P, hP, hPh, hPmem, hnorm⟩ := valuationRing_eq_localizationAt_normalisation_of_ratioAlgebra B hBc p hp1 ν hνB d.μ d.ramificationIndex d.ramificationIndex_pos d.restrict_eq_nsmul d.isDivisorial.2.1 _ hBqFG hBqFrac
      hBqμ (fun ξ hN hO hU hBqξ b hb => localRing_le_of_normal_dominated hX hF G hC hνR d hM hρ ξ hN hO hU hBqξ b (hBR b hb))
      ((integralClosure (Algebra.adjoin k (ratioAlgebraGenerators (d.chart.A' : Set L) d.firstTauIdeal d.secondTauIdeal e e' ρ)) L).restrictScalars k) rfl
    refine ⟨hBqFG, hBqFrac, _, P, rfl, hP, hPh, fun a ha => (hPmem a).2 (by rw [ha]; exact hfπ), ?_⟩
    exact hnorm
  exact ⟨key _ (Or.inl rfl), key _ (Or.inr rfl)⟩

end

end Foliation.Curves.GlobalStep
