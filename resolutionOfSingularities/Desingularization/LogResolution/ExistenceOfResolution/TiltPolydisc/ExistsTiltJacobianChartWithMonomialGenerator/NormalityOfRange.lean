import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterMatchingConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.LocalizationMembership
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.NormalizationLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.LocalizedQuotientMap
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValueLeLiftsGivenEvalSeminorm.UntiltValuationLifts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralClosureProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativeCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.NormalityOfRange
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {S₁ : Type u} [CommRing S₁] (F : S₁) (z₁ : Ideal S₁) [hzp : z₁.IsPrime]
  [hz' : (z₁.map (Ideal.Quotient.mk (Ideal.span {F}))).IsPrime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.exists_eq_div_localizedQuotient (hFz : F ∈ z₁) {K' : Type u} [Field K'] [Algebra (Localization.AtPrime
    (z₁.map (Ideal.Quotient.mk (Ideal.span {F})))) K'] (hinj : Function.Injective (algebraMap (Localization.AtPrime
    (z₁.map (Ideal.Quotient.mk (Ideal.span {F})))) K'))
    (b : Localization.AtPrime (z₁.map (Ideal.Quotient.mk (Ideal.span {F})))) :
    ∃ y m : S₁, m ∉ z₁ ∧ algebraMap _ K' b = algebraMap _ K' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap F z₁ y) / algebraMap _ K' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap F z₁ m) := by
  obtain ⟨y, m, hm, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.exists_localizedQuotient_mul_eq F z₁ hFz b
  have hu := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.isUnit_localizedQuotient F z₁ hFz m hm
  have h0 : algebraMap _ K' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap F z₁ m) ≠ 0 := fun h0 =>
    hu.ne_zero ((map_eq_zero_iff _ hinj).1 h0)
  refine ⟨y, m, hm, ?_⟩
  rw [eq_div_iff h0, ← map_mul, mul_comm, h]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.fg_of_range {Λ S₁ K' : Type u} [CommRing Λ] [CommRing S₁] [Field K'] [Algebra Λ K'] (algΛ₁ : Λ →+* S₁)
    (hft : algΛ₁.FiniteType) (ψ : S₁ →+* K') (hc : ∀ r, ψ (algΛ₁ r) = algebraMap Λ K' r) (A' : Subalgebra Λ K')
    (hA : ∀ x, x ∈ A' ↔ ∃ y, ψ y = x) : A'.FG := by
  letI := algΛ₁.toAlgebra
  haveI : Algebra.FiniteType Λ S₁ := hft
  let ψa : S₁ →ₐ[Λ] K' := { ψ with commutes' := hc }
  have : A' = ψa.range := by
    ext x; rw [hA, AlgHom.mem_range]; rfl
  rw [this, ← Algebra.map_top]
  exact Subalgebra.FG.map _ Algebra.FiniteType.out

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.normal_of_range_integrallyClosed {k K B : Type u} [CommRing k] [Field K] [Algebra k K] [CommRing B] [IsDomain B]
    [Algebra B K] [IsFractionRing B K] [IsIntegrallyClosed B] (R : Subalgebra k K)
    (hRB : ∀ x : K, x ∈ R ↔ ∃ b₀ : B, algebraMap B K b₀ = x) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormal R := by
  intro x hx
  have hBK : Function.Injective (algebraMap B K) := IsFractionRing.injective B K
  have hc : ∀ r : R, ∃ b₀ : B, algebraMap B K b₀ = (r : K) := fun r => (hRB r).1 r.2
  have hs : ∀ r, algebraMap B K (Classical.choose (hc r)) = (r : K) := fun r => Classical.choose_spec (hc r)
  let e : R →+* B :=
    { toFun := fun r => Classical.choose (hc r)
      map_one' := hBK (by rw [hs, map_one, OneMemClass.coe_one])
      map_mul' := fun r s => hBK (by rw [map_mul, hs, hs, hs, MulMemClass.coe_mul])
      map_zero' := hBK (by rw [hs, map_zero, ZeroMemClass.coe_zero])
      map_add' := fun r s => hBK (by rw [map_add, hs, hs, hs, AddMemClass.coe_add]) }
  have he : (algebraMap B K).comp e = algebraMap R K := RingHom.ext fun r => hs r
  have hxB : IsIntegral B x := by
    obtain ⟨P, hP, hPe⟩ := hx
    refine ⟨P.map e, hP.map e, ?_⟩
    rw [Polynomial.eval₂_map, he]; exact hPe
  obtain ⟨b₀, hb₀⟩ := (IsIntegrallyClosed.isIntegral_iff (R := B) (K := K)).1 hxB
  exact (hRB x).2 ⟨b₀, hb₀⟩

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltNorm_ratio (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V)
    (Λ : Type u) [CommRing Λ] (M0 : Submonoid ℤ) [IsLocalization M0 Λ] (hNL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalLocalizationIsPoint Λ)
    {n : ℕ} {S₁ : Type u} [CommRing S₁] (C₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S₁) (algΛ₁ : Λ →+* S₁) (hft : algΛ₁.FiniteType)
    (z₁ : Ideal S₁) [hzp : z₁.IsPrime] (hFz : C₁.equation p ∈ z₁)
    [hz' : (z₁.map (Ideal.Quotient.mk (Ideal.span {C₁.equation p}))).IsPrime]
    [hreg : IsRegularLocalRing (Localization.AtPrime (z₁.map (Ideal.Quotient.mk (Ideal.span {C₁.equation p}))))]
    (hΛB : Function.Injective ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C₁.equation p) z₁).comp algΛ₁))
    (hDom : ∀ y, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C₁.equation p) z₁ y = 0 → y ∈ Ideal.span {C₁.equation p})
    (hxα : (∏ l, C₁.coord l ^ C₁.α l) ∈ z₁)
    (hxs : ∀ i ∈ C₁.xs, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C₁.equation p) z₁ (C₁.coord i) ≠ 0)
    (a b : S₁) (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C₁.equation p) z₁ b ≠ 0)
    (hle : ∀ (j' : S₁ →+* WittVector p O) (τ' : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C₁ j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C₁.equation p)) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C₁.equation p)) (j' a) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C₁.equation p)) (j' b)) :
    ∃ c m : S₁, m ∉ z₁ ∧ m * a - b * c ∈ Ideal.span {C₁.equation p} := by
  classical
  set F := C₁.equation p with hF
  set B := Localization.AtPrime (z₁.map (Ideal.Quotient.mk (Ideal.span {F})))
  set β := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap F z₁ with hβ
  haveI : IsDomain B := inferInstance
  haveI : Nontrivial Λ := RingHom.domain_nontrivial (β.comp algΛ₁)
  have hM : M0 ≤ nonZeroDivisors ℤ := by
    intro x hx
    refine mem_nonZeroDivisors_of_ne_zero ?_
    rintro rfl
    exact not_isUnit_zero (M₀ := Λ) (by simpa using IsLocalization.map_units Λ (⟨0, hx⟩ : M0))
  haveI : IsDomain Λ := IsLocalization.isDomain_of_le_nonZeroDivisors (M := M0) (S := Λ) hM
  haveI : IsNoetherianRing Λ := IsLocalization.isNoetherianRing M0 Λ inferInstance
  set K' := FractionRing B
  have hBK : Function.Injective (algebraMap B K') := IsFractionRing.injective B K'
  set ψ : S₁ →+* K' := (algebraMap B K').comp β with hψ
  letI iK : Algebra Λ K' := (ψ.comp algΛ₁).toAlgebra
  haveI : FaithfulSMul Λ K' := (faithfulSMul_iff_algebraMap_injective Λ K').2 (hBK.comp hΛB)
  let A' : Subalgebra Λ K' := { toSubsemiring := ψ.rangeS, algebraMap_mem' := fun r => ⟨algΛ₁ r, rfl⟩ }
  let σ' : S₁ →+* A' := ψ.codRestrict A' (fun x => ⟨x, rfl⟩)
  have hσv : ∀ s, ((σ' s : A') : K') = ψ s := fun _ => rfl
  have hsurj : Function.Surjective σ' := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  have hβF : β F = 0 := by
    rw [hβ]; unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
  have hψ0 : ∀ s, ψ s = 0 ↔ s ∈ Ideal.span {F} := fun s => by
    constructor
    · intro h; exact hDom s ((map_eq_zero_iff _ hBK).1 h)
    · intro h
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h
      simp [hψ, hβF]
  have hker : RingHom.ker σ' = Ideal.span {F} := by
    ext s
    rw [RingHom.mem_ker, ← hψ0, ← hσv]
    exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
  have hkz : RingHom.ker σ' ≤ z₁ := by
    rw [hker, Ideal.span_le, Set.singleton_subset_iff]; exact hFz
  set q : Ideal A' := z₁.map σ'
  haveI hq : q.IsPrime := Ideal.map_isPrime_of_surjective hsurj hkz
  have hqz : ∀ s, σ' s ∈ q → s ∈ z₁ := fun s hs => by
    obtain ⟨x, hx, hxs⟩ := (Ideal.mem_map_iff_of_surjective σ' hsurj).1 hs
    have : x - s ∈ RingHom.ker σ' := by rw [RingHom.mem_ker, map_sub, hxs, sub_self]
    have h2 := hkz this
    have := z₁.sub_mem hx h2
    simpa using this
  have hzq : ∀ s, s ∈ z₁ → σ' s ∈ q := fun s hs => Ideal.mem_map_of_mem σ' hs
  set R := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' q
  have hAR : A' ≤ R := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.le_localizationAt A' q
  have hunit : ∀ m, m ∉ z₁ → IsUnit (β m) := fun m hm => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.isUnit_localizedQuotient F z₁ hFz m hm
  have hψu : ∀ m, m ∉ z₁ → ψ m ≠ 0 := fun m hm h => (hunit m hm).ne_zero ((map_eq_zero_iff _ hBK).1 h)
  have hRB : ∀ x : K', x ∈ R ↔ ∃ b₀ : B, algebraMap B K' b₀ = x := by
    intro x
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mem_localizationAt_iff A' q x]
    constructor
    · rintro ⟨a₁, b₁, hb₁, rfl⟩
      obtain ⟨u, rfl⟩ := hsurj a₁
      obtain ⟨v, rfl⟩ := hsurj b₁
      have hv : v ∉ z₁ := fun h => hb₁ (hzq v h)
      obtain ⟨w, hw⟩ := (hunit v hv).exists_right_inv
      refine ⟨β u * w, ?_⟩
      have h0 : ((σ' v : A') : K') ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.coe_ne_zero_of_notMem hb₁
      rw [eq_div_iff h0, hσv, hσv, hψ, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, mul_assoc,
        mul_comm w, hw, mul_one]
    · rintro ⟨b₀, rfl⟩
      obtain ⟨y, m, hm, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.exists_eq_div_localizedQuotient F z₁ hFz hBK b₀
      exact ⟨σ' y, σ' m, fun h => hm (hqz m h), he⟩
  have hfrac : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsFractionField A' := by
    intro x
    obtain ⟨b₁, b₂, hb₂, rfl⟩ := (IsFractionRing.div_surjective B x :
      ∃ x₁ y₁ : B, y₁ ∈ nonZeroDivisors B ∧ algebraMap B K' x₁ / algebraMap B K' y₁ = x)
    obtain ⟨y₁, m₁, hm₁, e₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.exists_eq_div_localizedQuotient F z₁ hFz hBK b₁
    obtain ⟨y₂, m₂, hm₂, e₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.exists_eq_div_localizedQuotient F z₁ hFz hBK b₂
    have hb0 : algebraMap B K' b₂ ≠ 0 := (map_ne_zero_iff _ hBK).2 (nonZeroDivisors.ne_zero hb₂)
    change algebraMap B K' b₂ = ψ y₂ / ψ m₂ at e₂
    change algebraMap B K' b₁ = ψ y₁ / ψ m₁ at e₁
    have hy₂0 : ψ y₂ ≠ 0 := fun h => hb0 (by rw [e₂, h, zero_div])
    refine ⟨ψ (y₁ * m₂), ⟨_, rfl⟩, ψ (m₁ * y₂), ⟨_, rfl⟩, by rw [map_mul]; exact mul_ne_zero (hψu m₁ hm₁) hy₂0, ?_⟩
    rw [e₁, e₂, map_mul, map_mul]
    rw [div_div_div_eq]
  haveI : IsIntegrallyClosed B := _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing B
  have hnorm : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormal R := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.normal_of_range_integrallyClosed R hRB
  have hPt : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsChartPoint R := hNL K' A' q hq (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.fg_of_range algΛ₁ hft ψ (fun _ => rfl) A' (fun x => RingHom.mem_rangeS))
    hfrac hnorm
  have hVT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion Λ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.valuativeCriterion_of_integralClosureProperties Λ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing Λ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureProperties_of_chartAxioms Λ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing Λ))
  have hRspec : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A' := ⟨q, hq, rfl⟩
  have hxs' : ∀ i ∈ C₁.xs, ((σ' (C₁.coord i) : A') : K') ≠ 0 := fun i hi h =>
    hxs i hi ((map_eq_zero_iff _ hBK).1 h)
  have hnon : ((σ' (∏ l, C₁.coord l ^ C₁.α l) : A') : K') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R :=
    ⟨hAR (σ' _).2, fun hU => (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isUnitIn_localizationAt_iff A' q _).1 hU (hzq _ hxα)⟩
  have hw := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untilt_valuation_lifts V Λ hF1 hAC K' n S₁ C₁ A' σ' R a b hsurj hker hRspec hxs' hnon hle
  have hb0 : ((σ' b : A') : K') ≠ 0 := fun h => hb ((map_eq_zero_iff _ hBK).1 h)
  have hmem : ((σ' a : A') : K') / ((σ' b : A') : K') ∈ R := by
    rw [hVT.mem hPt]
    intro w hwR hwc
    have h1 := hw w hwR hwc
    have hT : ∀ y : K', y ∈ w.R := fun y => by rw [hwR]; exact Algebra.mem_top
    have hmul := w.mul (((σ' a : A') : K') / ((σ' b : A') : K')) (hT _) ((σ' b : A') : K') (hT _)
    rw [div_mul_cancel₀ _ hb0] at hmul
    have hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn w.R ((σ' b : A') : K') := ⟨hT _, hb0, hT _⟩
    have hpos : 0 < w.v ((σ' b : A') : K') := by
      rcases (w.nonneg ((σ' b : A') : K')).lt_or_eq with h | h
      · exact h
      · exact absurd hU ((w.supp _ (hT _)).1 h.symm)
    rw [hmul] at h1
    nlinarith [w.nonneg (((σ' a : A') : K') / ((σ' b : A') : K'))]
  obtain ⟨c₁, m₁, hm₁, he⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mem_localizationAt_iff A' q _).1 hmem
  obtain ⟨c, rfl⟩ := hsurj c₁
  obtain ⟨m, rfl⟩ := hsurj m₁
  have hmz : m ∉ z₁ := fun h => hm₁ (hzq m h)
  have hm0 : ((σ' m : A') : K') ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.coe_ne_zero_of_notMem hm₁
  refine ⟨c, m, hmz, ?_⟩
  rw [← hker, RingHom.mem_ker]
  apply Subtype.ext
  rw [div_eq_div_iff hb0 hm0] at he
  simp only [map_sub, map_mul, Subalgebra.coe_sub, Subalgebra.coe_mul, ZeroMemClass.coe_zero]
  linear_combination he

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.NormalityOfRange
