import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ChartQuotientLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ChartQuotientLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FlatToricBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonUnitExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonUnitExponentsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.Antichains
open scoped BigOperators
section
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} {A : Subalgebra k K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}

attribute [local instance] _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.algebraMonoidAlgebra

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLiftInv (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (x : K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T) := by
  classical
  exact if H : ∃ o, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P o = x then H.choose else 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_quotientLiftInv (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] {x : K} (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLiftInv T P x) = x := by
  have H := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_quotientLift_eq T P hx
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLiftInv
  rw [dif_pos H]
  exact H.choose_spec

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLiftInv_quotientLift (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (o : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLiftInv T P (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P o) = o :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_injective T P (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_quotientLiftInv T P (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_mem_localizationAt T P o))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_monomial_of_mem (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] {q : Fin r → ℤ} (hq : q ∈ Q) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) ⟨q, hq⟩) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_monomial T P _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_sum (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (s : Finset (Fin r → ℤ))
    (hs : ↑s ⊆ (Q : Set (Fin r → ℤ))) (h : (Fin r → ℤ) → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P (∑ q ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialOrZero k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) q * h q) = ∑ q ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P (h q) := by
  rw [map_sum]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_monomialOrZero T P (hs hq)]

section
variable [IsDomain k] (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime]
  (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FlatToricBoundaryHypotheses k Q (p : k) T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.QuotientMonomialIdealProperties k) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.QuotientIsDomainWithMonomialValuations k)
include hC

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_add_eq_of_div_mem (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.QuotientMonomialIdealProperties k) {q q' : Fin r → ℤ} (hq : q ∈ Q) (hq' : q' ∈ Q)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q' / _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) :
    ∃ b ∈ Q, ∃ f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.unitFace k Q T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P), q' + f = q + b := by
  obtain ⟨m, hm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_quotientLift_eq T P h
  let E : Set (Fin r → ℤ) := {x | ∃ c ∈ Q, x = q + c}
  have hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonoidIdeal Q E := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨c, hc, rfl⟩; exact Q.add_mem hq hc
    · rintro _ ⟨c, hc, rfl⟩ b hb; exact ⟨c + b, Q.add_mem hc hb, by abel⟩
  have heq : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) ⟨q', hq'⟩ = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) ⟨q, hq⟩ * m := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_injective T P
    rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_monomial_of_mem, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_monomial_of_mem, hm, mul_div_cancel₀ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_ne_zero q)]
  have hmem : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) ⟨q', hq'⟩ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) E := by
    rw [heq]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨⟨q, hq⟩, ⟨0, Q.zero_mem, (add_zero q).symm⟩, rfl⟩)
  obtain ⟨f, hf, c, hc, hfc⟩ := ((hA Q (p : k) T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T) hC).2.1 E hE ⟨q', hq'⟩).1 hmem
  exact ⟨c, hc, f, hf, hfc⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.isMonomialAntichain_iff_isAntichainModFace (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.QuotientMonomialIdealProperties k) (s : Finset (Fin r → ℤ)) (hs : ↑s ⊆ (Q : Set (Fin r → ℤ))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonomialAntichain (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e s ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.IsAntichainModFace Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.unitFace k Q T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P)) s := by
  constructor
  · intro h q hq q' hq' ⟨b, hb, f, hf, heq⟩
    apply h q hq q' hq'
    obtain ⟨-, ⟨-, -, hfinv⟩⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_unitFace_iff T P f).1 hf
    have hbR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P := by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_monomial_of_mem T P hb]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_mem_localizationAt T P _
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q' / _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e b * (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e f)⁻¹ := by
      rw [← div_eq_mul_inv, div_eq_div_iff (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_ne_zero q) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_ne_zero f), ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_add, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_add,
        heq, add_comm]
    rw [this]; exact Subalgebra.mul_mem _ hbR hfinv
  · intro h q hq q' hq' hR
    exact h q hq q' hq' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_add_eq_of_div_mem T P hC hA (hs hq) (hs hq') hR)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_monomialExpansion (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.QuotientIsDomainWithMonomialValuations k) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.QuotientMonomialIdealProperties k) : ∀ f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P, f ≠ 0 → ∃ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsReducedMonomialExpansion (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e Q s h ∧ f = ∑ q ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q * h q := by
  intro f hf hf0
  obtain ⟨o, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_quotientLift_eq T P hf
  have ho : o ≠ 0 := by rintro rfl; exact hf0 (map_zero _)
  obtain ⟨s, h, hs, hanti, hh, hoe⟩ := (hB Q (p : k) T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T) hC).2.1 o ho
  refine ⟨s, fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P (h q), ⟨hs, (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.isMonomialAntichain_iff_isAntichainModFace T P hC hA s hs).2 hanti, fun q hq => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_mem_localizationAt T P _,
    fun hc => hh q hq ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialIdeal_nonUnitExponents_iff T P _).2 hc)⟩⟩, ?_⟩
  rw [hoe, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_sum T P s hs]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_monomialValuation_of_linearForm (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.QuotientIsDomainWithMonomialValuations k) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.QuotientMonomialIdealProperties k) : ∀ lam : (Fin r → ℤ) →+ ℤ, (∀ q ∈ Q, 0 ≤ lam q) →
    (∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q) → lam q = 0) →
    (∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) → 0 < lam q) →
    ∃ v : K → WithTop ℤ, (∀ f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P, ∀ g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P, v (f * g) = v f + v g ∧ min (v f) (v g) ≤ v (f + g)) ∧
      (∀ f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P, v f = ⊤ ↔ f = 0) ∧
      ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsReducedMonomialExpansion (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e Q s h →
        v (∑ q ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q * h q) = s.inf (fun q => ((lam q : ℤ) : WithTop ℤ)) := by
  intro lam h0 h1 h2
  obtain ⟨v, hv1, hv2, hv3⟩ := (hB Q (p : k) T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T) hC).2.2.1 lam h0
    (fun q hq => h1 q ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_unitFace_iff T P q).1 hq).1 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_unitFace_iff T P q).1 hq).2)
    (fun q hq => h2 q ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_nonUnitExponents_iff T P q).1 hq).1 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_nonUnitExponents_iff T P q).1 hq).2)
  refine ⟨fun x => v (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLiftInv T P x), ?_, ?_, ?_⟩
  · intro f hf g hg
    obtain ⟨a, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_quotientLift_eq T P hf
    obtain ⟨b, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_quotientLift_eq T P hg
    simp only
    rw [← map_mul, ← map_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLiftInv_quotientLift, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLiftInv_quotientLift, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLiftInv_quotientLift, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLiftInv_quotientLift]
    exact hv1 a b
  · intro f hf
    obtain ⟨a, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_quotientLift_eq T P hf
    simp only
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLiftInv_quotientLift, hv2, map_eq_zero_iff _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_injective T P)]
  · rintro s h ⟨hs, hanti, hh⟩
    have hsum : ∑ q ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q * h q =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P (∑ q ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialOrZero k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) q * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLiftInv T P (h q)) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_sum T P s hs]
      exact Finset.sum_congr rfl (fun q hq => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_quotientLiftInv T P (hh q hq).1])
    simp only
    rw [hsum, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLiftInv_quotientLift]
    refine hv3 s _ hs ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.isMonomialAntichain_iff_isAntichainModFace T P hC hA s hs).1 hanti) (fun q hq hm => (hh q hq).2 ?_)
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_quotientLiftInv T P (hh q hq).1]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialIdeal_nonUnitExponents_iff T P _).1 hm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.eq_unit_mul_unitMonomial_of_pow_div_mem (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.QuotientIsDomainWithMonomialValuations k) : ∀ m ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P, m ≠ 0 → (∃ n : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (n • α) / m ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) →
    ∃ q ∈ Q, ∃ u, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) u ∧ m = u * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q := by
  rintro m hm hm0 ⟨n, hn⟩
  obtain ⟨a, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_quotientLift_eq T P hm
  obtain ⟨b, hb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_quotientLift_eq T P hn
  have hnα : n • α ∈ Q := Q.nsmul_mem T.αint.1 n
  have hab : a * b = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) ⟨n • α, hnα⟩ := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_injective T P
    rw [map_mul, hb, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_monomial_of_mem, mul_div_cancel₀ _ hm0]
  obtain ⟨q, w, hw⟩ := (hB Q (p : k) T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T) hC).2.2.2 a b _ hab
  exact ⟨q, q.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P w, (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.isUnitIn_quotientLift_iff T P w).2 w.isUnit, by rw [hw, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_monomial]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_mem_monomialSpanOfSet_iff_of_quotientMonomialIdealProperties (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.QuotientMonomialIdealProperties k) : ∀ E, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonoidIdeal Q E → ∀ q ∈ Q,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e E ↔ ∃ b ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e b) ∧ q + b ∈ E := by
  intro E hE q hq
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_monomial_of_mem T P hq, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialIdeal_iff T P E hE.1, (hA Q (p : k) T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T) hC).2.1 E hE ⟨q, hq⟩]
  constructor
  · rintro ⟨f, hf, hqf⟩
    exact ⟨f, ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_unitFace_iff T P f).1 hf).1, ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_unitFace_iff T P f).1 hf).2, hqf⟩
  · rintro ⟨b, hb, hu, hqb⟩
    exact ⟨b, (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_unitFace_iff T P b).2 ⟨hb, hu⟩, hqb⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.monomialSpanOfSet_inter_and_colon (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.QuotientMonomialIdealProperties k) : ∀ E E', _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonoidIdeal Q E → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonoidIdeal Q E' →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e E ∩ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e E' = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e (E ∩ E') ∧
    ∀ q ∈ Q, {f | f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q * f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e E} =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e {b | b ∈ Q ∧ q + b ∈ E} := by
  intro E E' hE hE'
  have hA' := hA Q (p : k) T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T) hC
  have hsub : E ∩ E' ⊆ (Q : Set (Fin r → ℤ)) := fun x h => hE.1 h.1
  have hsub' : ∀ q : Fin r → ℤ, {b | b ∈ Q ∧ q + b ∈ E} ⊆ (Q : Set (Fin r → ℤ)) := fun _ _ h => h.1
  refine ⟨?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨o, ho, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_mem_monomialIdeal_quotientLift_eq T P E hE.1 x hx
      have ho' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialIdeal_iff T P E' hE'.1 o).2 hx'
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialIdeal_iff T P _ hsub, ← (hA'.2.2.1 E E' hE hE').1]
      exact ⟨ho, ho'⟩
    · intro hx
      obtain ⟨o, ho, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_mem_monomialIdeal_quotientLift_eq T P _ hsub x hx
      rw [← (hA'.2.2.1 E E' hE hE').1] at ho
      exact ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialIdeal_iff T P E hE.1 o).1 ho.1, (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialIdeal_iff T P E' hE'.1 o).1 ho.2⟩
  · intro q hq
    ext f
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hf, hqf⟩
      obtain ⟨o, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_quotientLift_eq T P hf
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_monomial_of_mem T P hq, ← map_mul, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialIdeal_iff T P E hE.1] at hqf
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialIdeal_iff T P _ (hsub' q) o).1 (((hA'.2.2.1 E E' hE hE').2 ⟨q, hq⟩ o).1 hqf)
    · intro hf
      obtain ⟨o, ho, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_mem_monomialIdeal_quotientLift_eq T P _ (hsub' q) f hf
      refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_mem_localizationAt T P o, ?_⟩
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_monomial_of_mem T P hq, ← map_mul, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialIdeal_iff T P E hE.1]
      exact ((hA'.2.2.1 E E' hE hE').2 ⟨q, hq⟩ o).2 ho

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.sum_mem_monomialSpanOfSet_iff_of_quotientMonomialIdealProperties (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.QuotientMonomialIdealProperties k) : ∀ E, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonoidIdeal Q E → ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsReducedMonomialExpansion (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e Q s h →
    ((∑ q ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q * h q) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e E ↔ ∀ q ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e E) := by
  rintro E hE s h ⟨hs, hanti, hh⟩
  have hsum : ∑ q ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q * h q =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift T P (∑ q ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialOrZero k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T)) q * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLiftInv T P (h q)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_sum T P s hs]
    exact Finset.sum_congr rfl (fun q hq => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_quotientLiftInv T P (hh q hq).1])
  rw [hsum, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialIdeal_iff T P E hE.1, (hA Q (p : k) T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.comapPrime T P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.chartEquation T) hC).2.2.2 E hE s _ hs
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.isMonomialAntichain_iff_isAntichainModFace T P hC hA s hs).1 hanti)]
  · refine forall₂_congr (fun q hq => ?_)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialIdeal_iff T P E hE.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_monomialOrZero T P (hs hq)]
  · intro q hq hm
    apply (hh q hq).2
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.quotientLift_quotientLiftInv T P (hh q hq).1]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialIdeal_nonUnitExponents_iff T P _).1 hm

end

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.Antichains
