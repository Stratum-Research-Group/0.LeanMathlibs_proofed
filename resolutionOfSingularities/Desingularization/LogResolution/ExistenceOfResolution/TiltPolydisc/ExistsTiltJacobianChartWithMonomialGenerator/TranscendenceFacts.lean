import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryValuationConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.LocalizedQuotientMap
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.TranscendenceFacts
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isDomain_noetherian_charZero_of_localization (Λ K : Type u) [CommRing Λ] [Field K] [Algebra Λ K] (M0 : Submonoid ℤ) [IsLocalization M0 Λ] :
    IsDomain Λ ∧ IsNoetherianRing Λ ∧ CharZero Λ := by
  haveI : Nontrivial Λ := RingHom.domain_nontrivial (f := algebraMap Λ K)
  have hM : M0 ≤ nonZeroDivisors ℤ := by
    intro x hx
    refine mem_nonZeroDivisors_of_ne_zero ?_
    rintro rfl
    exact not_isUnit_zero (M₀ := Λ) (by simpa using IsLocalization.map_units Λ (⟨0, hx⟩ : M0))
  haveI : IsDomain Λ := IsLocalization.isDomain_of_le_nonZeroDivisors (M := M0) (S := Λ) hM
  exact ⟨inferInstance, IsLocalization.isNoetherianRing M0 Λ inferInstance,
    charZero_of_injective_algebraMap (IsLocalization.injective Λ hM)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isPrime_of_bijective {S Rk : Type u} [CommRing S] [CommRing Rk] [IsDomain Rk] (I : Ideal S) (ι : Rk →+* S ⧸ I)
    (h : Function.Bijective ι) : I.IsPrime := by
  haveI : IsDomain (S ⧸ I) := Function.Injective.isDomain (RingEquiv.ofBijective ι h).symm.toRingHom
    (RingEquiv.ofBijective ι h).symm.injective
  exact (Ideal.Quotient.isDomain_iff_prime I).1 inferInstance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.transcendenceFacts_apply {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [CommRing kb]
    [Field Kb] [Algebra kb Kb] (M0 : Submonoid ℤ) [IsLocalization M0 Λ] (hDAF : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TrdegPreservedAtBoundaryPrime.{u} p)
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hιbij : Function.Bijective D.ι) (hιbbij : Function.Bijective D.ιb)
    (hftΛ : D.algΛ.FiniteType) {S₁ : Type u} [CommRing S₁] (C₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S₁) (L₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C₁)
    (A₁ : Subalgebra kb Kb) (σ₁ : S₁ →+* A₁) (z₁ : Ideal S₁)
    (hker : RingHom.ker σ₁ = Ideal.span {(p : S₁)})
    (hι : ∀ (s : D.S) (x : D.Rb), D.ιb x = Ideal.Quotient.mk _ s → ((σ₁ (L₁.Φ s) : A₁) : Kb) = (x : Kb))
    (algΛ₁ : Λ →+* S₁) (hft₁ : algΛ₁.FiniteType) (hcomp : L₁.Φ.comp D.algΛ = algΛ₁)
    (hzp : z₁.IsPrime) (hpz : (p : S₁) ∈ z₁) (hFFz : C₁.equation p ∈ z₁) (hxz : (∏ l, C₁.coord l ^ C₁.α l) ∈ z₁)
    [hz : (z₁.map (Ideal.Quotient.mk (Ideal.span {C₁.equation p}))).IsPrime]
    [hreg : IsRegularLocalRing (Localization.AtPrime (z₁.map (Ideal.Quotient.mk (Ideal.span {C₁.equation p}))))] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C₁.equation p) z₁ (p : S₁) ≠ 0 ∧ Function.Injective ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C₁.equation p) z₁).comp algΛ₁) := by
  obtain ⟨hΛd, hΛn, hΛ0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isDomain_noetherian_charZero_of_localization Λ K M0
  letI iS : Algebra Λ D.S := D.algΛ.toAlgebra
  letI iS' : Algebra Λ S₁ := algΛ₁.toAlgebra
  have hcomm : ∀ r : Λ, L₁.Φ (algebraMap Λ D.S r) = algebraMap Λ S₁ r := fun r => by
    change L₁.Φ (D.algΛ r) = algΛ₁ r
    rw [← hcomp]; rfl
  let Φ : D.S →ₐ[Λ] S₁ := { toRingHom := L₁.Φ, commutes' := hcomm }
  set B := Localization.AtPrime (z₁.map (Ideal.Quotient.mk (Ideal.span {C₁.equation p})))
  let β : S₁ →ₐ[Λ] B := IsScalarTower.toAlgHom Λ S₁ B
  have hβ : ∀ y, β y = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C₁.equation p) z₁ y := fun _ => rfl
  have hβFF : β (C₁.equation p) = 0 := by
    rw [hβ]; unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
  have hunit : ∀ m : S₁, m ∉ z₁ → IsUnit (β m) := fun m hm => by
    rw [hβ]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.isUnit_localizedQuotient (C₁.equation p) z₁ hFFz m hm
  have hsurj : ∀ b : B, ∃ y m : S₁, m ∉ z₁ ∧ β m * b = β y := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.exists_localizedQuotient_mul_eq (C₁.equation p) z₁ hFFz
  have hkerβ : ∀ y : S₁, β y = 0 ↔ ∃ m : S₁, m ∉ z₁ ∧ m * y ∈ Ideal.span {C₁.equation p} := fun y => by
    rw [hβ]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.localizedQuotient_eq_zero_iff (C₁.equation p) z₁ hFFz y
  have hFFprime : (Ideal.span {D.C.equation p}).IsPrime := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isPrime_of_bijective _ D.ι hιbij
  have hpprime : (Ideal.span {(p : D.S)}).IsPrime := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isPrime_of_bijective _ D.ιb hιbbij
  have hp'prime : (Ideal.span {(p : S₁)}).IsPrime := by rw [← hker]; exact RingHom.ker_isPrime σ₁
  have hpne : Ideal.Quotient.mk (Ideal.span {D.C.equation p}) (p : D.S) ≠ 0 := by
    intro h
    have h2 : D.ι (p : D.R) = D.ι 0 := by rw [map_natCast, map_zero, ← map_natCast (Ideal.Quotient.mk _)]; exact h
    have h3 : (p : D.R) = 0 := hιbij.1 h2
    have h3' : ((p : D.R) : K) = 0 := by rw [h3]; rfl
    have h4 : algebraMap Λ K (p : Λ) = 0 := by rw [map_natCast]; simpa using h3'
    rw [map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective Λ K)] at h4
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h4
  have hpinj : ∀ s : D.S, (∃ m : S₁, m ∉ z₁ ∧ m * Φ s ∈ Ideal.span {(p : S₁)}) → s ∈ Ideal.span {(p : D.S)} := by
    rintro s ⟨m, hm, hms⟩
    rw [← hker, RingHom.mem_ker, map_mul] at hms
    have hm0 : σ₁ m ≠ 0 := by
      intro h0
      apply hm
      have : m ∈ Ideal.span {(p : S₁)} := by rw [← hker]; exact h0
      exact (Ideal.span_le.2 (Set.singleton_subset_iff.2 hpz)) this
    have hs0 : σ₁ (L₁.Φ s) = 0 := (mul_eq_zero.1 hms).resolve_left hm0
    set x := (RingEquiv.ofBijective D.ιb hιbbij).symm (Ideal.Quotient.mk _ s)
    have hx : D.ιb x = Ideal.Quotient.mk _ s := (RingEquiv.ofBijective D.ιb hιbbij).apply_symm_apply _
    have hxv : ((σ₁ (L₁.Φ s) : A₁) : Kb) = (x : Kb) := hι s x hx
    rw [hs0] at hxv
    have hx0 : x = 0 := Subtype.ext hxv.symm
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hx, hx0, map_zero]
  have hprimeLoc := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.isPrime_map_span (C₁.equation p) z₁ hFFz
  obtain ⟨hβp, hΛB, -⟩ := hDAF Λ M0 D.n D.S S₁ B D.C C₁ Φ β z₁ hftΛ hft₁ ⟨L₁.v, L₁.v_unit, L₁.map_relation⟩
    ⟨L₁.wπ, L₁.wπ_unit, L₁.hπ⟩ hFFprime hpprime hpne hp'prime hzp hpz hxz hprimeLoc hpinj hβFF hunit hsurj hkerβ
  exact ⟨hβp, hΛB⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.TranscendenceFacts
