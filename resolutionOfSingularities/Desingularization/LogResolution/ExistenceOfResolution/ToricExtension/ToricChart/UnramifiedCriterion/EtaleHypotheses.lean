import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.AlgebraicClosure
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ComapMaximalIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypothesesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundarySupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FlatToricBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChartSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.EtaleHypotheses
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.eq_zero_of_pow_mul_eq_zero {R : Type u} [CommRing R] {x : R} (hnzd : ∀ y, x * y = 0 → y = 0) :
    ∀ n : ℕ, ∀ y, x ^ n * y = 0 → y = 0 := by
  intro n
  induction n with
  | zero => intro y h; simpa using h
  | succ n ih => intro y h; rw [pow_succ, mul_assoc] at h; exact hnzd _ (ih _ h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.isDomain_of_isDomain_quotient_nonZeroDivisor {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (x : R)
    (hx : x ∈ IsLocalRing.maximalIdeal R) (hnzd : ∀ y, x * y = 0 → y = 0)
    (hq : IsDomain (R ⧸ Ideal.span {x})) : IsDomain R := by
  have hI : Ideal.span {x} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact (IsLocalRing.mem_maximalIdeal x).1 hx
  have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span {x}) hI
  have hP : (Ideal.span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 hq
  have fac : ∀ a : R, a ≠ 0 → ∃ (i : ℕ) (a' : R), a = x ^ i * a' ∧ a' ∉ Ideal.span {x} := by
    intro a ha
    classical
    have hex : ∃ n, a ∉ Ideal.span {x} ^ n := by
      by_contra hc
      push Not at hc
      apply ha
      have : a ∈ ⨅ i, Ideal.span {x} ^ i := Ideal.mem_iInf.2 hc
      rw [hK] at this
      exact this
    set n := Nat.find hex with hn
    have hn0 : n ≠ 0 := by
      intro h0
      have := Nat.find_spec hex
      rw [← hn, h0, pow_zero, Ideal.one_eq_top] at this
      exact this Submodule.mem_top
    have hmem : a ∈ Ideal.span {x} ^ (n - 1) := by
      have := Nat.find_min hex (show n - 1 < n by omega)
      push Not at this
      exact this
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hmem
    obtain ⟨a', ha'⟩ := hmem
    refine ⟨n - 1, a', by rw [← ha', mul_comm], fun h => Nat.find_spec hex ?_⟩
    rw [← hn, Ideal.span_singleton_pow, ← ha']
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 h
    rw [← hb, Ideal.mem_span_singleton']
    refine ⟨b, ?_⟩
    rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn0)]
  have : Nontrivial R := IsLocalRing.toNontrivial
  have hnzdv : NoZeroDivisors R := ⟨fun {a b} hab => by
    by_contra hc
    push Not at hc
    obtain ⟨i, a', rfl, ha'⟩ := fac a hc.1
    obtain ⟨j, b', rfl, hb'⟩ := fac b hc.2
    have e : x ^ (i + j) * (a' * b') = 0 := by rw [← hab]; ring
    have e2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.eq_zero_of_pow_mul_eq_zero hnzd _ _ e
    have : a' * b' ∈ Ideal.span {x} := by rw [e2]; exact Ideal.zero_mem _
    rcases hP.mem_or_mem this with h | h
    · exact ha' h
    · exact hb' h⟩
  exact NoZeroDivisors.to_isDomain R

variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.etaleToricBoundaryHypotheses_of_unramified [IsDomain k] [CharZero k] {R : Subalgebra k K} [IsLocalRing R] {r c : ℕ}
    {Q : AddSubmonoid (Fin r → ℤ)} (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsToric Q) {e : Fin r → Kˣ} {S : Type u} [CommRing S]
    [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S] (σ : S →+* K) (h : ∀ x, σ x ∈ R)
    (hmono : ∀ q : Q, σ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q c q)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (q : Fin r → ℤ))
    {p : ℕ} (hp : p.Prime) (hPU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMaximalSpanNatCast k p) (het : Algebra.Etale (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S) {α : Fin r → ℤ} (hα : α ∈ Q)
    (hαR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R) {G : S}
    (hG : G ∈ Ideal.span {algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q c ⟨α, hα⟩)}) (hFz : σ ((p : S) - G) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R) :
    letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.monoidAlgebraAlgebra k Q c S; _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundaryHypotheses k Q c (p : k) S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.comapMaximalIdeal σ h) ((p : S) - G) := by
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.monoidAlgebraAlgebra k Q c S
  have hαn : α ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.nonUnitExponents k Q S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.comapMaximalIdeal σ h) := by
    refine ⟨hα, ?_⟩
    rintro ⟨h', hchi⟩
    apply hchi
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.monomial_eq_algebraMap_toricMonomial, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.mem_comapMaximalIdeal_iff, hmono]
    exact hαR
  exact {
    dom := inferInstance
    noethk := inferInstance
    p0 := Nat.cast_ne_zero.2 hp.ne_zero
    pmax := hPU
    toric := hQ
    tower := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.isScalarTower_monoidAlgebraAlgebra Q c S
    etale := het
    FFz := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.mem_comapMaximalIdeal_iff]; exact hFz
    bdry := ⟨α, hαn⟩
    sub_const_mem_monomialIdeal := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.const_natCast, sub_sub_cancel_left]
      refine (Ideal.neg_mem_iff _).2 ?_
      refine (Ideal.span_le.2 ?_) hG
      rintro _ rfl
      exact Submodule.subset_span ⟨⟨α, hα⟩, hαn, (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.monomial_eq_algebraMap_toricMonomial Q c S _).symm⟩ }

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.EtaleHypotheses
