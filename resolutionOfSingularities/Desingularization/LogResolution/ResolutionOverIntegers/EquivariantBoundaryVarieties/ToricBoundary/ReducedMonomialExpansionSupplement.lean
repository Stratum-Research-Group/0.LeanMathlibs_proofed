import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ChartQuotientLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonUnitExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ReducedMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ReducedMonomialExpansionSupplement
open scoped BigOperators
section
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} {A : Subalgebra k K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}

section
variable (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α))
include T hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_mem_localizationAt {q : Fin r → ℤ} (hq : q ∈ Q) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P := by
  rw [← T.σmono ⟨q, hq⟩]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_localizationAt_of_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.evalHom_mem T _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.isUnitIn_unitMonomial {q : Fin r → ℤ} (hq : q ∈ Q) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q) := by
  obtain ⟨n, hn⟩ := T.αint.2 q hq
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_mem_localizationAt T P hu hq, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_ne_zero q, ?_⟩
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (n • α) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (n • α - q) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_add, add_sub_cancel]
  have h2 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q)⁻¹ = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (n • α - q) * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α)⁻¹) ^ n := by
    rw [inv_pow, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_nsmul, h1]
    have h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (n • α - q) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_ne_zero _
    rw [mul_inv, mul_comm (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q)⁻¹, ← mul_assoc, mul_inv_cancel₀ h3, one_mul]
  rw [h2]
  exact Subalgebra.mul_mem _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_mem_localizationAt T P hu hn) (Subalgebra.pow_mem _ hu.2.2 n)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialSpanOfSet_iff {E : Set (Fin r → ℤ)} (hE : E ⊆ (Q : Set (Fin r → ℤ))) (x : K) :
    x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e E ↔ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P ∧ (E.Nonempty ∨ x = 0) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn
  rw [SetLike.mem_coe]
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · induction hx using Submodule.span_induction with
      | mem y hy => obtain ⟨q, hq, rfl⟩ := hy; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_mem_localizationAt T P hu (hE hq)
      | zero => exact Subalgebra.zero_mem _
      | add y y' _ _ h1 h2 => exact Subalgebra.add_mem _ h1 h2
      | smul a y _ h1 => exact Subalgebra.mul_mem _ a.2 h1
    · rcases E.eq_empty_or_nonempty with h | h
      · right
        have : {f | ∃ q ∈ E, f = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q} = (∅ : Set K) := by
          ext f; simp [h]
        rw [this, Submodule.span_empty, Submodule.mem_bot] at hx
        exact hx
      · left; exact h
  · rintro ⟨hx, h | rfl⟩
    · obtain ⟨a, ha⟩ := h
      have hU := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.isUnitIn_unitMonomial T P hu (hE ha)
      have : x = (⟨x * (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a)⁻¹, Subalgebra.mul_mem _ hx hU.2.2⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) • _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a := by
        show x = x * (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a)⁻¹ * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a
        rw [mul_assoc, inv_mul_cancel₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_ne_zero a), mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
    · exact Submodule.zero_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.eq_zero_of_mem_nonunitMonomialIdeal (x : K) (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonunitMonomialIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e Q) : x = 0 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonunitMonomialIdeal _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn at hx
  have : {f | ∃ q ∈ Q, f = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∧ f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P)} = (∅ : Set K) := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨q, hq, rfl, hn⟩
    exact hn.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.isUnitIn_unitMonomial T P hu hq)
  rw [this, Submodule.span_empty, SetLike.mem_coe, Submodule.mem_bot] at hx
  exact hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.eq_empty_or_singleton_of_isReducedMonomialExpansion (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsReducedMonomialExpansion (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e Q s h) :
    s = ∅ ∨ ∃ q ∈ Q, s = {q} ∧ h q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P ∧ h q ≠ 0 := by
  obtain ⟨hs, hanti, hh⟩ := hE
  rcases s.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · left; rfl
  · right
    refine ⟨q, hs hq, ?_, (hh q hq).1, fun h0 => (hh q hq).2 ?_⟩
    · refine Finset.eq_singleton_iff_unique_mem.2 ⟨hq, fun q' hq' => (hanti q hq q' hq' ?_).symm⟩
      rw [div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_mem_localizationAt T P hu (hs hq')) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.isUnitIn_unitMonomial T P hu (hs hq)).2.2
    · rw [h0]; exact Submodule.zero_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_isReducedMonomialExpansion : ∀ f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P, f ≠ 0 → ∃ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsReducedMonomialExpansion (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e Q s h ∧ f = ∑ q ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q * h q := by
  intro f hf hf0
  refine ⟨{0}, fun _ => f, ⟨?_, ?_, fun q _ => ⟨hf, fun hm => hf0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.eq_zero_of_mem_nonunitMonomialIdeal T P hu f hm)⟩⟩, ?_⟩
  · intro q hq; rw [Finset.coe_singleton, Set.mem_singleton_iff] at hq; rw [hq]; exact Q.zero_mem
  · intro q hq q' hq' _
    rw [Finset.mem_singleton] at hq hq'; rw [hq, hq']
  · rw [Finset.sum_singleton, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_zero, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_valuation_monomialExpansion_eq_inf : ∀ lam : (Fin r → ℤ) →+ ℤ, (∀ q ∈ Q, 0 ≤ lam q) →
    (∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q) → lam q = 0) →
    (∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) → 0 < lam q) →
    ∃ v : K → WithTop ℤ, (∀ f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P, ∀ g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P, v (f * g) = v f + v g ∧ min (v f) (v g) ≤ v (f + g)) ∧
      (∀ f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P, v f = ⊤ ↔ f = 0) ∧
      ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsReducedMonomialExpansion (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e Q s h →
        v (∑ q ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q * h q) = s.inf (fun q => ((lam q : ℤ) : WithTop ℤ)) := by
  classical
  intro lam _ h1 _
  refine ⟨fun x => if x = 0 then ⊤ else 0, ?_, ?_, ?_⟩
  · intro f _ g _
    refine ⟨?_, ?_⟩
    · by_cases hf : f = 0
      · simp [hf]
      · by_cases hg : g = 0
        · simp [hg]
        · simp [hf, hg]
    · by_cases hfg : f + g = 0
      · simp [hfg]
      · by_cases hf : f = 0
        · simp [hf]
        · simp [hf, hfg]
  · intro f _; simp
  · intro s h hE
    rcases _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.eq_empty_or_singleton_of_isReducedMonomialExpansion T P hu s h hE with rfl | ⟨q, hq, rfl, _, hq0⟩
    · simp
    · rw [Finset.sum_singleton, Finset.inf_singleton, h1 q hq (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.isUnitIn_unitMonomial T P hu hq)]
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_ne_zero q, hq0]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_eq_unit_mul_unitMonomial_of_dvd_pow : ∀ m ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P, m ≠ 0 → (∃ n : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (n • α) / m ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) →
    ∃ q ∈ Q, ∃ u, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) u ∧ m = u * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q := by
  rintro m hm hm0 ⟨n, hn⟩
  refine ⟨0, Q.zero_mem, m, ⟨hm, hm0, ?_⟩, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_zero, mul_one]⟩
  have hα := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.isUnitIn_unitMonomial T P hu (Q.nsmul_mem T.αint.1 n)
  have : m⁻¹ = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (n • α) / m * (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (n • α))⁻¹ := by
    rw [div_eq_mul_inv, mul_comm (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (n • α)), mul_assoc, mul_inv_cancel₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_ne_zero _), mul_one]
  rw [this]; exact Subalgebra.mul_mem _ hn hα.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_add_mem_iff_nonempty {E : Set (Fin r → ℤ)} (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonoidIdeal Q E) {q : Fin r → ℤ} (hq : q ∈ Q) :
    (∃ b ∈ Q, q + b ∈ E) ↔ E.Nonempty := by
  constructor
  · rintro ⟨b, _, hb⟩; exact ⟨_, hb⟩
  · rintro ⟨a, ha⟩
    obtain ⟨n, hn⟩ := T.αint.2 q hq
    refine ⟨(n • α - q) + a, Q.add_mem hn (hE.1 ha), ?_⟩
    have : q + ((n • α - q) + a) = a + n • α := by abel
    rw [this]; exact hE.2 a ha _ (Q.nsmul_mem T.αint.1 n)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_mem_monomialSpanOfSet_iff : ∀ E, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonoidIdeal Q E → ∀ q ∈ Q,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e E ↔ ∃ b ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e b) ∧ q + b ∈ E := by
  intro E hE q hq
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialSpanOfSet_iff T P hu hE.1]
  have h1 : (∃ b ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e b) ∧ q + b ∈ E) ↔ ∃ b ∈ Q, q + b ∈ E :=
    ⟨fun ⟨b, hb, _, h⟩ => ⟨b, hb, h⟩, fun ⟨b, hb, h⟩ => ⟨b, hb, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.isUnitIn_unitMonomial T P hu hb, h⟩⟩
  rw [h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_add_mem_iff_nonempty T P hu hE hq]
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_ne_zero q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_mem_localizationAt T P hu hq]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.monomialSpanOfSet_inter_eq_and_colon_eq : ∀ E E', _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonoidIdeal Q E → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonoidIdeal Q E' →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e E ∩ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e E' = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e (E ∩ E') ∧
    ∀ q ∈ Q, {f | f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q * f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e E} =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e {b | b ∈ Q ∧ q + b ∈ E} := by
  intro E E' hE hE'
  have hsub : E ∩ E' ⊆ (Q : Set (Fin r → ℤ)) := fun x h => hE.1 h.1
  have hne : (E ∩ E').Nonempty ↔ E.Nonempty ∧ E'.Nonempty := by
    constructor
    · rintro ⟨a, ha, ha'⟩; exact ⟨⟨a, ha⟩, ⟨a, ha'⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨a', ha'⟩⟩
      exact ⟨a + a', hE.2 a ha a' (hE'.1 ha'), by rw [add_comm]; exact hE'.2 a' ha' a (hE.1 ha)⟩
  refine ⟨?_, ?_⟩
  · ext x
    rw [Set.mem_inter_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialSpanOfSet_iff T P hu hE.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialSpanOfSet_iff T P hu hE'.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialSpanOfSet_iff T P hu hsub, hne]
    tauto
  · intro q hq
    ext f
    have hsub' : {b | b ∈ Q ∧ q + b ∈ E} ⊆ (Q : Set (Fin r → ℤ)) := fun _ h => h.1
    rw [Set.mem_ofPred_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialSpanOfSet_iff T P hu hE.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialSpanOfSet_iff T P hu hsub']
    have hne' : ({b | b ∈ Q ∧ q + b ∈ E} : Set (Fin r → ℤ)).Nonempty ↔ E.Nonempty := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.exists_add_mem_iff_nonempty T P hu hE hq]
      exact ⟨fun ⟨b, hb⟩ => ⟨b, hb.1, hb.2⟩, fun ⟨b, hb, h⟩ => ⟨b, hb, h⟩⟩
    rw [hne']
    constructor
    · rintro ⟨hf, -, h | h⟩
      · exact ⟨hf, Or.inl h⟩
      · exact ⟨hf, Or.inr ((mul_eq_zero.1 h).resolve_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_ne_zero q))⟩
    · rintro ⟨hf, h | rfl⟩
      · exact ⟨hf, Subalgebra.mul_mem _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_mem_localizationAt T P hu hq) hf, Or.inl h⟩
      · exact ⟨hf, by rw [mul_zero]; exact Subalgebra.zero_mem _, Or.inr (mul_zero _)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.sum_mem_monomialSpanOfSet_iff : ∀ E, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonoidIdeal Q E → ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsReducedMonomialExpansion (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e Q s h →
    ((∑ q ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q * h q) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e E ↔ ∀ q ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e E) := by
  intro E hE s h hx
  rcases _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.eq_empty_or_singleton_of_isReducedMonomialExpansion T P hu s h hx with rfl | ⟨q, hq, rfl, hqR, hq0⟩
  · simp only [Finset.sum_empty, Finset.notMem_empty, false_imp_iff, imp_true_iff, iff_true]
    exact Submodule.zero_mem _
  · rw [Finset.sum_singleton, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialSpanOfSet_iff T P hu hE.1]
    simp only [Finset.mem_singleton, forall_eq]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialSpanOfSet_iff T P hu hE.1]
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_ne_zero q, hq0, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.unitMonomial_mem_localizationAt T P hu hq, hqR, Subalgebra.mul_mem]

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ReducedMonomialExpansionSupplement
