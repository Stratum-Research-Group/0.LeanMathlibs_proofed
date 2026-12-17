import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryValuationConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityOfEqualTrdeg.KernelAndSeparability
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EtaleChartCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.Birationality
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.LocalizedQuotientMap
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.MonomialUnits
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.LocalQuotientDescent
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.isDomain_noetherian_charZero_of_localization (Λ K : Type u) [CommRing Λ] [Field K] [Algebra Λ K] (M0 : Submonoid ℤ) [IsLocalization M0 Λ] :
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.isPrime_of_bijective {S Rk : Type u} [CommRing S] [CommRing Rk] [IsDomain Rk] (I : Ideal S) (ι : Rk →+* S ⧸ I)
    (h : Function.Bijective ι) : I.IsPrime := by
  haveI : IsDomain (S ⧸ I) := Function.Injective.isDomain (RingEquiv.ofBijective ι h).symm.toRingHom
    (RingEquiv.ofBijective ι h).symm.injective
  exact (Ideal.Quotient.isDomain_iff_prime I).1 inferInstance

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.localQuotientDescent_of_transcendenceFacts (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (M0 : Submonoid ℤ) [IsLocalization M0 Λ] (hDAF : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TrdegPreservedAtBoundaryPrime.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue V Λ kb := by
  intro hAC _hF1 K Kb _ _ _ _ _ _ jj F Fb red D T Tb P τP R Rb hset _hsnc S' _ C' L Lb A' σ' z δ f₀ Del μ h1
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.lifts_agree_of_firstDescentCondition V hAC D Tb Rb C' L Lb A' σ' z δ f₀ Del μ h1, ?_⟩
  obtain ⟨hιbij, hιbbij, hftΛ, -⟩ := hset
  obtain ⟨hΛd, hΛn, hΛ0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.isDomain_noetherian_charZero_of_localization Λ K M0
  obtain ⟨⟨hP, hxz⟩, -, ⟨Mm, hMm, hdetM⟩, ⟨a, b, ha, hb, hab⟩, hμ, -, -⟩ := h1
  obtain ⟨hΦL, -, -, -, -, hker, hι, ⟨algΛ', hft', hcomp⟩, hzp, hpz, hFFz, -, -, -, -, -, -, -, -, -,
    ⟨hz, hreg, hrsp⟩⟩ := hP
  letI iS : Algebra Λ D.S := D.algΛ.toAlgebra
  letI iS' : Algebra Λ S' := algΛ'.toAlgebra
  have hcomm : ∀ r : Λ, L.Φ (algebraMap Λ D.S r) = algebraMap Λ S' r := fun r => by
    change L.Φ (D.algΛ r) = algΛ' r
    rw [← hcomp]; rfl
  let Φ : D.S →ₐ[Λ] S' := { toRingHom := L.Φ, commutes' := hcomm }
  letI := hz
  haveI : IsRegularLocalRing (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p})))) := hreg
  set B := Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C'.equation p})))
  let β : S' →ₐ[Λ] B := IsScalarTower.toAlgHom Λ S' B
  have hβ : ∀ y, β y = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (C'.equation p) z y := fun _ => rfl
  have hβFF : β (C'.equation p) = 0 := by
    rw [hβ]; unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
  have hunit : ∀ m : S', m ∉ z → IsUnit (β m) := fun m hm => by
    rw [hβ]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.isUnit_localizedQuotient (C'.equation p) z hFFz m hm
  have hsurj : ∀ b : B, ∃ y m : S', m ∉ z ∧ β m * b = β y := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.exists_localizedQuotient_mul_eq (C'.equation p) z hFFz
  have hkerβ : ∀ y : S', β y = 0 ↔ ∃ m : S', m ∉ z ∧ m * y ∈ Ideal.span {C'.equation p} := fun y => by
    rw [hβ]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.localizedQuotient_eq_zero_iff (C'.equation p) z hFFz y
  have hFFprime : (Ideal.span {D.C.equation p}).IsPrime := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.isPrime_of_bijective _ D.ι hιbij
  have hpprime : (Ideal.span {(p : D.S)}).IsPrime := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.isPrime_of_bijective _ D.ιb hιbbij
  have hp'prime : (Ideal.span {(p : S')}).IsPrime := by rw [← hker]; exact RingHom.ker_isPrime σ'
  have hpne : Ideal.Quotient.mk (Ideal.span {D.C.equation p}) (p : D.S) ≠ 0 := by
    intro h
    have h2 : D.ι (p : D.R) = D.ι 0 := by rw [map_natCast, map_zero, ← map_natCast (Ideal.Quotient.mk _)]; exact h
    have h3 : (p : D.R) = 0 := hιbij.1 h2
    have h3' : ((p : D.R) : K) = 0 := by rw [h3]; rfl
    have h4 : algebraMap Λ K (p : Λ) = 0 := by rw [map_natCast]; simpa using h3'
    rw [map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective Λ K)] at h4
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h4
  have hpinj : ∀ s : D.S, (∃ m : S', m ∉ z ∧ m * Φ s ∈ Ideal.span {(p : S')}) → s ∈ Ideal.span {(p : D.S)} := by
    rintro s ⟨m, hm, hms⟩
    rw [← hker, RingHom.mem_ker, map_mul] at hms
    have hm0 : σ' m ≠ 0 := by
      intro h0
      apply hm
      have : m ∈ Ideal.span {(p : S')} := by rw [← hker]; exact h0
      exact (Ideal.span_le.2 (Set.singleton_subset_iff.2 hpz)) this
    have hs0 : σ' (L.Φ s) = 0 := (mul_eq_zero.1 hms).resolve_left hm0
    set x := (RingEquiv.ofBijective D.ιb hιbbij).symm (Ideal.Quotient.mk _ s)
    have hx : D.ιb x = Ideal.Quotient.mk _ s := (RingEquiv.ofBijective D.ιb hιbbij).apply_symm_apply _
    have hxv : ((σ' (L.Φ s) : A') : Kb) = (x : Kb) := hι s x hx
    rw [hs0] at hxv
    have hx0 : x = 0 := Subtype.ext hxv.symm
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hx, hx0, map_zero]
  have hprimeLoc := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.isPrime_map_span (C'.equation p) z hFFz
  obtain ⟨hβp, hΛB, htr⟩ := hDAF Λ M0 D.n D.S S' B D.C C' Φ β z hftΛ hft' ⟨L.v, L.v_unit, L.map_relation⟩
    ⟨L.wπ, L.wπ_unit, L.hπ⟩ hFFprime hpprime hpne hp'prime hzp hpz hxz hprimeLoc hpinj hβFF hunit hsurj hkerβ
  haveI := hΛd; haveI := hΛn; haveI := hΛ0; haveI := hFFprime
  obtain ⟨hEt, hFt⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.chartCoordinates_formallyEtale_finiteType Λ M0 D.n D.S D.C hftΛ
  obtain ⟨hEt', hFt'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.chartCoordinates_formallyEtale_finiteType Λ M0 D.n S' C' hft'
  haveI : Algebra.FiniteType Λ D.S := hftΛ
  haveI : Algebra.FiniteType Λ (D.S ⧸ Ideal.span {D.C.equation p}) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ Λ _) (Ideal.Quotient.mkₐ_surjective Λ _)
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1
    (trdeg_lt_aleph0_of_finiteType (R := Λ) (S := D.S ⧸ Ideal.span {D.C.equation p}))
  set xp : S' := ∏ l ∈ C'.xs, C'.coord l
  have hxp : β xp ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun l hl => ?_
    obtain ⟨i, rfl⟩ : l ∈ Set.range (C'.xs.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hl
    obtain ⟨hm, hli⟩ := hrsp
    intro h0
    have h0' : algebraMap _ B (Ideal.Quotient.mk (Ideal.span {C'.equation p}) (C'.coord (C'.xs.orderEmbOfFin rfl i))) = 0 := h0
    apply hli.ne_zero i
    rw [Ideal.toCotangent_eq_zero]
    show algebraMap _ B (Ideal.Quotient.mk (Ideal.span {C'.equation p}) (C'.coord (C'.xs.orderEmbOfFin rfl i))) ∈ _
    rw [h0']; exact zero_mem _
  obtain ⟨gR, hgR⟩ : ∃ g : S' →+* Localization.Away (β xp), g = (algebraMap B _).comp β.toRingHom := ⟨_, rfl⟩
  have hgRv : ∀ s, gR s = algebraMap B (Localization.Away (β xp)) (β s) := fun s => by rw [hgR]; rfl
  have hxpU : IsUnit (gR xp) := by rw [hgRv]; exact IsLocalization.Away.algebraMap_isUnit (β xp)
  have hgu : ∀ m, m ∉ z → IsUnit (gR m) := fun m hm => by rw [hgRv]; exact (hunit m hm).map (algebraMap B _)
  have hβab : gR Del * gR a = gR (∏ l, C'.coord l ^ μ l) * gR b := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hab
    have h0 : β (Del * a - (∏ l, C'.coord l ^ μ l) * b) = 0 := by rw [← hc, map_mul, hβFF, mul_zero]
    rw [map_sub, sub_eq_zero] at h0
    rw [← map_mul, ← map_mul, hgRv, hgRv, h0]
  have hDel : IsUnit (gR Del) :=
    isUnit_of_mul_isUnit_left (hβab ▸ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.isUnit_map_prod_pow gR C'.coord C'.xs hxpU μ hμ).mul (hgu b hb))
  have hc₂ : IsUnit (gR (∏ i, L.Φ (D.C.logCoordOrOne i))) := by
    rw [map_prod gR]
    refine Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one fun i _ => ?_
    by_cases hi : i ∈ D.C.xs
    · have e : D.C.logCoordOrOne i = D.C.coord i := if_pos hi
      rw [e, L.hx i hi, map_mul]
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.isUnit_map_prod_pow gR C'.coord C'.xs hxpU _ (fun l hl => L.a_zero i l hl)).mul ((L.u_unit i).map _)
    · have e : D.C.logCoordOrOne i = 1 := if_neg hi
      rw [e, map_one, map_one]; exact isUnit_one
  rw [hgRv] at hDel hc₂
  have hspan := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.span_eq_top β xp C'.coord (fun i => Φ (D.C.coord i)) hEt'
    (fun b => by obtain ⟨y, m, hm, h⟩ := hsurj b; exact ⟨y, m, hunit m hm, h⟩) Mm hMm (∏ k, C'.logCoordOrOne k)
    (∏ i, L.Φ (D.C.logCoordOrOne i)) Del hdetM hDel hc₂
  have hsp : Ideal.span {Φ (D.C.equation p)} = Ideal.span {C'.equation p} := by
    show Ideal.span {L.Φ (D.C.equation p)} = _
    rw [L.map_relation, Ideal.span_singleton_mul_left_unit L.v_unit]
  have hloc : ∃ M : Submonoid S', (∀ m ∈ M, IsUnit (β m)) ∧ (∀ b : B, ∃ y : S', ∃ m ∈ M, β m * b = β y) ∧
      ∀ y, β y = 0 ↔ ∃ m ∈ M, m * y ∈ Ideal.span {Φ (D.C.equation p)} :=
    ⟨z.primeCompl, fun m hm => hunit m hm, fun b => by obtain ⟨y, m, hm, h⟩ := hsurj b; exact ⟨y, m, hm, h⟩,
      fun y => by rw [hsp, hkerβ]; rfl⟩
  have hβE : β (Φ (D.C.equation p)) = 0 := by
    show β (L.Φ (D.C.equation p)) = 0
    rw [L.map_relation, map_mul, hβFF, mul_zero]
  obtain ⟨hinj, halg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.chartKernelAndSeparabilityOfEqualTrdeg p Λ D.n d D.S S' B (fun i => Φ (D.C.coord i)) C'.coord Φ D.C.coord (D.C.equation p) β xp hEt hFt
    hEt' hFt' (fun _ => rfl) (Ideal.Quotient.isDomain _) hβE hβp hΛB hloc hxp hspan hd (htr.symm.trans hd)
  exact ⟨hz, hinj, halg⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.LocalQuotientDescent
