import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.FlatHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ChartQuotientLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ChartQuotientLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypothesesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FlatToricBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonUnitExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChartSupplement
namespace Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonUnitExponentsSupplement
open scoped BigOperators
section
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} {A : Subalgebra k K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}

attribute [local instance] _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.algebraMonoidAlgebra

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.isUnitIn_evalHom_iff (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (s : T.S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) (T.σ s) ↔ s ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P := by
  constructor
  · rintro ⟨-, hs0, hinv⟩ hs
    obtain ⟨o, ho⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_quotientLift_eq T P hinv
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective o
    obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P).primeCompl y
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.localizationLift_mk_eq_evalHom_mul_inv] at ho
    have ht : T.σ t = T.σ (s * a) := by
      have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.evalHom_ne_zero_of_mem_primeCompl T P t t.2
      rw [map_mul]
      field_simp at ho
      linear_combination -ho
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartMapRestrict T t = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartMapRestrict T (s * a) := Subtype.ext ht
    apply t.2
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartMapRestrict T t ∈ P
    rw [this, map_mul]
    exact P.mul_mem_right _ hs
  · intro hs
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_localizationAt_of_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.evalHom_mem T s), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.evalHom_ne_zero_of_mem_primeCompl T P s hs, ?_⟩
    exact Algebra.subset_adjoin (Or.inr ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartMapRestrict T s, hs, rfl⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.monomial_add (B : Type u) [CommRing B] [Algebra (AddMonoidAlgebra k Q) B] (a b : Q) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q B (a + b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q B a * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q B b := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial; rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.monomial_nsmul (B : Type u) [CommRing B] [Algebra (AddMonoidAlgebra k Q) B] (a : Q) (n : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q B (n • a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q B a ^ n := by
  induction n with
  | zero => unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial; rw [zero_smul, pow_zero]; exact map_one _
  | succ n ih => rw [succ_nsmul, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.monomial_add, ih, pow_succ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.monomial_mem_comapPrime_iff (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (q : Q) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q T.S q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (q : Fin r → ℤ) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.isUnitIn_evalHom_iff T P (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q T.S q)
  rw [show T.σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q T.S q) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (q : Fin r → ℤ) from T.σmono q] at h
  constructor
  · intro hz
    exact ⟨by rw [← T.σmono q]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_localizationAt_of_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.evalHom_mem T _), fun hu => h.1 hu hz⟩
  · intro hn
    by_contra hz
    exact hn.2 (h.2 hz)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_nonUnitExponents_iff (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (a : Fin r → ℤ) :
    a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.nonUnitExponents k Q T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) ↔ a ∈ Q ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) := by
  constructor
  · rintro ⟨haQ, hu⟩
    refine ⟨haQ, (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.monomial_mem_comapPrime_iff T P ⟨a, haQ⟩).1 ?_⟩
    by_contra hz
    exact hu ⟨haQ, hz⟩
  · rintro ⟨haQ, hn⟩
    refine ⟨haQ, ?_⟩
    rintro ⟨h', hz⟩
    exact hz ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.monomial_mem_comapPrime_iff T P ⟨a, h'⟩).2 hn)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_unitFace_iff (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (a : Fin r → ℤ) :
    a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.unitFace k Q T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) ↔ a ∈ Q ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a) := by
  constructor
  · rintro ⟨haQ, hz⟩
    refine ⟨haQ, ?_⟩
    have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.isUnitIn_evalHom_iff T P (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q T.S ⟨a, haQ⟩)).2 hz
    rwa [show T.σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q T.S ⟨a, haQ⟩) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a from T.σmono _] at this
  · rintro ⟨haQ, hu⟩
    refine ⟨haQ, fun hz => ?_⟩
    exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.monomial_mem_comapPrime_iff T P ⟨a, haQ⟩).1 hz).2 hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.etaleToricBoundaryHypotheses_of_mem_nonUnitsIn [IsDomain k] [IsNoetherianRing k] (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime]
    (hp0 : (p : k) ≠ 0) (hpu : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMaximalSpanNatCast k p) (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundaryHypotheses k Q T.c (p : k) T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T) := by
  have hαz : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q T.S ⟨α, T.αint.1⟩ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.monomial_mem_comapPrime_iff T P ⟨α, T.αint.1⟩).2 hb
  have hint : ∀ q : Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q (q : Fin r → ℤ) → (q : Fin r → ℤ) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.nonUnitExponents k Q T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) := by
    intro q hq
    obtain ⟨n, hn⟩ := hq.2 α T.αint.1
    have heq : n • q = (⟨α, T.αint.1⟩ : Q) + ⟨n • (q : Fin r → ℤ) - α, hn⟩ := by
      apply Subtype.ext; simp
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q T.S q ^ n ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.monomial_nsmul, heq, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.monomial_add]; exact Ideal.mul_mem_right _ _ hαz
    refine ⟨q.2, ?_⟩
    rintro ⟨h', hz⟩
    exact hz (Ideal.IsPrime.mem_of_pow_mem inferInstance n h1)
  refine ⟨inferInstance, inferInstance, hp0, hpu, T.toric, inferInstance, T.etale, ?_, ?_, ?_⟩
  · show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartMapRestrict T (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T) ∈ P
    rw [show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartMapRestrict T (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T) = 0 from Subtype.ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.evalHom_chartEquation T)]; exact P.zero_mem
  · exact ⟨α, T.αint.1, fun ⟨_, hz⟩ => hz hαz⟩
  · have hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.const k Q T.S (p : k) = (p : T.S) := by
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.const; rw [← AddMonoidAlgebra.natCast_def, map_natCast]
    rw [hc, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation, sub_sub_cancel_left]
    refine (Ideal.neg_mem_iff _).2 ?_
    have := T.Gint
    refine (Ideal.span_le.2 ?_) this
    rintro _ ⟨q, hq, rfl⟩
    exact Ideal.subset_span ⟨q, hint q hq, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.image_quotientLift_monomial (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (E : Set (Fin r → ℤ))
    (hE : E ⊆ (Q : Set (Fin r → ℤ))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P '' {t | ∃ q : Q, (q : Fin r → ℤ) ∈ E ∧ t = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) q} =
      {f | ∃ q ∈ E, f = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q} := by
  ext f
  constructor
  · rintro ⟨t, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_monomial T P q⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨_, ⟨⟨q, hE hq⟩, hq, rfl⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_monomial T P ⟨q, hE hq⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialIdeal_iff (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (E : Set (Fin r → ℤ))
    (hE : E ⊆ (Q : Set (Fin r → ℤ))) (o : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) :
    o ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) E ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P o ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e E := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_span_iff_quotientLift_mem_spanIn, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.image_quotientLift_monomial T P E hE]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_mem_monomialIdeal_quotientLift_eq (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (E : Set (Fin r → ℤ))
    (hE : E ⊆ (Q : Set (Fin r → ℤ))) (x : K) (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e E) :
    ∃ o ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) E, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P o = x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet at hx
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.image_quotientLift_monomial T P E hE] at hx
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_mem_span_quotientLift_eq_of_mem_spanIn T P _ x hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.nonunitMonomialIdeal_eq_monomialSpanOfSet_nonUnitExponents (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonunitMonomialIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e Q = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.nonUnitExponents k Q T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonunitMonomialIdeal _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet
  congr 1
  ext f
  constructor
  · rintro ⟨q, hq, rfl, hn⟩; exact ⟨q, (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_nonUnitExponents_iff T P q).2 ⟨hq, hn⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨h1, h2⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_nonUnitExponents_iff T P q).1 hq
    exact ⟨q, h1, rfl, h2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.nonUnitExponents_subset (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.nonUnitExponents k Q T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) ⊆ (Q : Set (Fin r → ℤ)) := fun _ h => h.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialIdeal_nonUnitExponents_iff (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (o : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) :
    o ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.nonUnitExponents k Q T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P o ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonunitMonomialIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e Q := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.nonunitMonomialIdeal_eq_monomialSpanOfSet_nonUnitExponents, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialIdeal_iff T P _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.nonUnitExponents_subset T P)]

end

end Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonUnitExponentsSupplement
