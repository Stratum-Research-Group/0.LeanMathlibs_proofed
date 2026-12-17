import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ReducedMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FaceChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart

universe u

namespace MonomialIdealExpansion

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {r : ℕ}

theorem unitMonomial_zero (e : Fin r → Kˣ) : unitMonomial e 0 = 1 := by
  simp [unitMonomial]

theorem unitMonomial_nsmul (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) : unitMonomial e (n • a) = unitMonomial e a ^ n := by
  induction n with
  | zero => rw [zero_nsmul, unitMonomial_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, unitMonomial_add, ih, pow_succ]

section
variable (R : Subalgebra Λ K) (e : Fin r → Kˣ) {Q : AddSubmonoid (Fin r → ℤ)} {α : Fin r → ℤ}
  (hQR : ∀ q ∈ Q, unitMonomial e q ∈ R) (hα : IsInterior Q α) (hu : IsUnitIn R (unitMonomial e α))

include hQR hα hu in
theorem isUnitIn_unitMonomial : ∀ q ∈ Q, IsUnitIn R (unitMonomial e q) := by
  intro q hq
  obtain ⟨n, hn⟩ := hα.2 q hq
  have h1 : (⟨unitMonomial e q, hQR q hq⟩ : R) * ⟨unitMonomial e (n • α - q), hQR _ hn⟩ = ⟨unitMonomial e α, hQR α hα.1⟩ ^ n :=
    Subtype.ext (show unitMonomial e q * unitMonomial e (n • α - q) = unitMonomial e α ^ n by
      rw [← unitMonomial_add, add_sub_cancel, unitMonomial_nsmul])
  have h2 : IsUnit ((⟨unitMonomial e α, hQR α hα.1⟩ : R) ^ n) := ((isUnitIn_iff_isUnit R _).1 hu).pow n
  rw [← h1] at h2
  exact (isUnitIn_iff_isUnit R ⟨unitMonomial e q, hQR q hq⟩).2 (isUnit_of_mul_isUnit_left h2)

theorem eq_zero_of_mem_monomialSpanOfSet_empty {E : Set (Fin r → ℤ)} (hE : ∀ a, a ∉ E) {x : K} (hx : x ∈ monomialSpanOfSet R e E) : x = 0 := by
  have h : {f | ∃ q ∈ E, f = unitMonomial e q} = (∅ : Set K) := by
    ext f; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨q, hq, -⟩; exact hE q hq
  unfold monomialSpanOfSet spanIn at hx
  rw [h, Submodule.span_empty] at hx
  simpa using hx

include hQR hα hu in
theorem mem_monomialSpanOfSet_iff {E : Set (Fin r → ℤ)} (hE : E ⊆ Q) (x : K) :
    x ∈ monomialSpanOfSet R e E ↔ x ∈ R ∧ (x = 0 ∨ ∃ a, a ∈ E) := by
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · have hx' := hx
      rw [monomialSpanOfSet_eq_image_val_monomialIdeal R e hQR hE] at hx'
      obtain ⟨y, -, rfl⟩ := hx'
      exact y.2
    by_cases h : ∃ a, a ∈ E
    · exact Or.inr h
    · push_neg at h; exact Or.inl (eq_zero_of_mem_monomialSpanOfSet_empty R e h hx)
  · rintro ⟨hxR, h | ⟨a, ha⟩⟩
    · rw [h]; exact zero_mem (Submodule.span R _)
    · have hua := isUnitIn_unitMonomial R e hQR hα hu a (hE ha)
      have hx' : x = (⟨x * (unitMonomial e a)⁻¹, R.mul_mem hxR hua.2.2⟩ : R) • unitMonomial e a := by
        show x = x * (unitMonomial e a)⁻¹ * unitMonomial e a
        rw [inv_mul_cancel_right₀ (unitMonomial_ne_zero e a)]
      rw [hx']
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)

include hQR hα hu in
theorem eq_zero_of_mem_nonunitMonomialIdeal {x : K} (hx : x ∈ nonunitMonomialIdeal R e Q) : x = 0 := by
  have h : {f | ∃ q ∈ Q, f = unitMonomial e q ∧ f ∈ nonUnitsIn R} = (∅ : Set K) := by
    ext f; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨q, hq, rfl, hN⟩; exact hN.2 (isUnitIn_unitMonomial R e hQR hα hu q hq)
  unfold nonunitMonomialIdeal spanIn at hx
  rw [h, Submodule.span_empty] at hx
  simpa using hx

include hQR hα hu in
theorem eq_empty_or_singleton_of_isMonomialAntichain {s : Finset (Fin r → ℤ)} (hsQ : ↑s ⊆ (Q : Set (Fin r → ℤ))) (hs : IsMonomialAntichain R e s) :
    s = ∅ ∨ ∃ q ∈ s, s = {q} := by
  rcases s.eq_empty_or_nonempty with h | ⟨q, hq⟩
  · exact Or.inl h
  · refine Or.inr ⟨q, hq, Finset.eq_singleton_iff_unique_mem.2 ⟨hq, fun q' hq' => ?_⟩⟩
    refine (hs q hq q' hq' ?_).symm
    rw [div_eq_mul_inv]
    exact R.mul_mem (hQR q' (hsQ hq')) (isUnitIn_unitMonomial R e hQR hα hu q (hsQ hq)).2.2

theorem exists_add_mem_of_isMonoidIdeal (hα : IsInterior Q α) {E : Set (Fin r → ℤ)} (hE : IsMonoidIdeal Q E) {q : Fin r → ℤ}
    (hq : q ∈ Q) {a : Fin r → ℤ} (ha : a ∈ E) : ∃ b ∈ Q, q + b ∈ E := by
  obtain ⟨n, hn⟩ := hα.2 q hq
  refine ⟨(n • α - q) + a, Q.add_mem hn (hE.1 ha), ?_⟩
  have h := hE.2 a ha (n • α) (AddSubmonoid.nsmul_mem _ hα.1 n)
  have e1 : q + (n • α - q + a) = a + n • α := by abel
  rw [e1]; exact h

end
section
variable (R : Subalgebra Λ K) (e : Fin r → Kˣ) {Q : AddSubmonoid (Fin r → ℤ)} {α : Fin r → ℤ}
  (hQR : ∀ q ∈ Q, unitMonomial e q ∈ R) (hα : IsInterior Q α) (hu : IsUnitIn R (unitMonomial e α))

include hQR hα hu

theorem exists_reducedExpansion_of_isUnitIn : ∀ f ∈ R, f ≠ 0 → ∃ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h ∧
    f = ∑ q ∈ s, unitMonomial e q * h q := by
  intro f hfR hf0
  refine ⟨{0}, fun _ => f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx; rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx; rw [hx]; exact Q.zero_mem
  · intro q hq q' hq' _; rw [Finset.mem_singleton] at hq hq'; rw [hq, hq']
  · intro q _; exact ⟨hfR, fun h => hf0 (eq_zero_of_mem_nonunitMonomialIdeal R e hQR hα hu h)⟩
  · rw [Finset.sum_singleton, unitMonomial_zero, one_mul]

theorem exists_valuation_of_isUnitIn : ∀ lam : (Fin r → ℤ) →+ ℤ, (∀ q ∈ Q, 0 ≤ lam q) → (∀ q ∈ Q, IsUnitIn R (unitMonomial e q) → lam q = 0) →
    (∀ q ∈ Q, unitMonomial e q ∈ nonUnitsIn R → 0 < lam q) →
    ∃ v : K → WithTop ℤ, (∀ f ∈ R, ∀ g ∈ R, v (f * g) = v f + v g ∧ min (v f) (v g) ≤ v (f + g)) ∧
      (∀ f ∈ R, v f = ⊤ ↔ f = 0) ∧
      ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h →
        v (∑ q ∈ s, unitMonomial e q * h q) = s.inf (fun q => ((lam q : ℤ) : WithTop ℤ)) := by
  intro lam _ hU _
  classical
  refine ⟨fun x => if x = 0 then ⊤ else 0, ?_, ?_, ?_⟩
  · intro f _ g _
    dsimp only
    constructor
    · by_cases hf : f = 0
      · simp [hf]
      by_cases hg : g = 0
      · simp [hg]
      rw [if_neg (mul_ne_zero hf hg), if_neg hf, if_neg hg, add_zero]
    · by_cases hfg : f + g = 0
      · rw [if_pos hfg]; exact le_top
      rw [if_neg hfg]
      by_cases hf : f = 0
      · have hg : g ≠ 0 := by rintro rfl; exact hfg (by rw [hf, add_zero])
        rw [if_neg hg]; exact min_le_right _ _
      · rw [if_neg hf]; exact min_le_left _ _
  · intro f _
    dsimp only
    by_cases hf : f = 0
    · simp [hf]
    · simp [hf]
  · intro s h hEx
    dsimp only
    rcases eq_empty_or_singleton_of_isMonomialAntichain R e hQR hα hu hEx.1 hEx.2.1 with hs | ⟨q, hq, rfl⟩
    · subst hs; simp
    · have hq0 : h q ≠ 0 := fun h0 => (hEx.2.2 q hq).2 (by rw [h0]; exact zero_mem (Submodule.span R _))
      have hne : unitMonomial e q * h q ≠ 0 := mul_ne_zero (unitMonomial_ne_zero e q) hq0
      rw [Finset.sum_singleton, Finset.inf_singleton, if_neg hne,
        hU q (hEx.1 hq) (isUnitIn_unitMonomial R e hQR hα hu q (hEx.1 hq))]
      rfl

theorem exists_eq_unit_mul_unitMonomial_of_isUnitIn : ∀ m ∈ R, m ≠ 0 → (∃ n : ℕ, unitMonomial e (n • α) / m ∈ R) → ∃ q ∈ Q, ∃ u, IsUnitIn R u ∧ m = u * unitMonomial e q := by
  rintro m hm hm0 ⟨n, hn⟩
  have hnα : n • α ∈ Q := AddSubmonoid.nsmul_mem _ hα.1 n
  have hU := isUnitIn_unitMonomial R e hQR hα hu _ hnα
  refine ⟨0, Q.zero_mem, m, ⟨hm, hm0, ?_⟩, by rw [unitMonomial_zero, mul_one]⟩
  have h1 : unitMonomial e (n • α) / m * (unitMonomial e (n • α))⁻¹ = m⁻¹ := by
    rw [div_mul_eq_mul_div, mul_inv_cancel₀ (unitMonomial_ne_zero e _), one_div]
  rw [← h1]
  exact R.mul_mem hn hU.2.2

theorem unitMonomial_mem_monomialSpanOfSet_iff_of_isUnitIn : ∀ E, IsMonoidIdeal Q E → ∀ q ∈ Q,
    (unitMonomial e q ∈ monomialSpanOfSet R e E ↔ ∃ b ∈ Q, IsUnitIn R (unitMonomial e b) ∧ q + b ∈ E) := by
  intro E hE q hq
  rw [mem_monomialSpanOfSet_iff R e hQR hα hu hE.1]
  constructor
  · rintro ⟨-, h | ⟨a, ha⟩⟩
    · exact absurd h (unitMonomial_ne_zero e q)
    · obtain ⟨b, hb, hqb⟩ := exists_add_mem_of_isMonoidIdeal hα hE hq ha
      exact ⟨b, hb, isUnitIn_unitMonomial R e hQR hα hu b hb, hqb⟩
  · rintro ⟨b, -, -, hqb⟩
    exact ⟨hQR q hq, Or.inr ⟨_, hqb⟩⟩

theorem monomialSpanOfSet_inter_and_colon_of_isUnitIn : ∀ E E', IsMonoidIdeal Q E → IsMonoidIdeal Q E' →
    monomialSpanOfSet R e E ∩ monomialSpanOfSet R e E' = monomialSpanOfSet R e (E ∩ E') ∧
    ∀ q ∈ Q, {f | f ∈ R ∧ unitMonomial e q * f ∈ monomialSpanOfSet R e E} = monomialSpanOfSet R e {b | b ∈ Q ∧ q + b ∈ E} := by
  intro E E' hE hE'
  have hEE : E ∩ E' ⊆ Q := fun q hq => hE.1 hq.1
  constructor
  · ext x
    rw [Set.mem_inter_iff, mem_monomialSpanOfSet_iff R e hQR hα hu hE.1, mem_monomialSpanOfSet_iff R e hQR hα hu hE'.1,
      mem_monomialSpanOfSet_iff R e hQR hα hu hEE]
    constructor
    · rintro ⟨⟨hx, h1⟩, -, h2⟩
      refine ⟨hx, ?_⟩
      rcases h1 with h1 | ⟨a, ha⟩
      · exact Or.inl h1
      rcases h2 with h2 | ⟨a', ha'⟩
      · exact Or.inl h2
      exact Or.inr ⟨a + a', hE.2 a ha a' (hE'.1 ha'), by rw [add_comm]; exact hE'.2 a' ha' a (hE.1 ha)⟩
    · rintro ⟨hx, h | ⟨a, ha, ha'⟩⟩
      · exact ⟨⟨hx, Or.inl h⟩, hx, Or.inl h⟩
      · exact ⟨⟨hx, Or.inr ⟨a, ha⟩⟩, hx, Or.inr ⟨a, ha'⟩⟩
  · intro q hq
    ext f
    have hB : {b | b ∈ Q ∧ q + b ∈ E} ⊆ (Q : Set (Fin r → ℤ)) := fun b hb => hb.1
    rw [Set.mem_setOf_eq, mem_monomialSpanOfSet_iff R e hQR hα hu hE.1, mem_monomialSpanOfSet_iff R e hQR hα hu hB]
    constructor
    · rintro ⟨hfR, -, h | ⟨a, ha⟩⟩
      · exact ⟨hfR, Or.inl ((mul_eq_zero.1 h).resolve_left (unitMonomial_ne_zero e q))⟩
      · obtain ⟨b, hb, hqb⟩ := exists_add_mem_of_isMonoidIdeal hα hE hq ha
        exact ⟨hfR, Or.inr ⟨b, hb, hqb⟩⟩
    · rintro ⟨hfR, h | ⟨b, hb, hqb⟩⟩
      · exact ⟨hfR, R.mul_mem (hQR q hq) hfR, Or.inl (by rw [h, mul_zero])⟩
      · exact ⟨hfR, R.mul_mem (hQR q hq) hfR, Or.inr ⟨_, hqb⟩⟩

theorem sum_mem_monomialSpanOfSet_iff_of_isUnitIn : ∀ E, IsMonoidIdeal Q E → ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h →
    ((∑ q ∈ s, unitMonomial e q * h q) ∈ monomialSpanOfSet R e E ↔ ∀ q ∈ s, unitMonomial e q ∈ monomialSpanOfSet R e E) := by
  intro E hE s h hEx
  rcases eq_empty_or_singleton_of_isMonomialAntichain R e hQR hα hu hEx.1 hEx.2.1 with hs | ⟨q, hq, rfl⟩
  · subst hs
    rw [Finset.sum_empty]
    exact ⟨fun _ q hq => by simp at hq, fun _ => zero_mem (Submodule.span R _)⟩
  · have hq0 : h q ≠ 0 := fun h0 => (hEx.2.2 q hq).2 (by rw [h0]; exact zero_mem (Submodule.span R _))
    have hqQ : q ∈ Q := hEx.1 hq
    rw [Finset.sum_singleton, mem_monomialSpanOfSet_iff R e hQR hα hu hE.1]
    constructor
    · rintro ⟨-, h1 | h1⟩ q' hq'
      · exact absurd h1 (mul_ne_zero (unitMonomial_ne_zero e q) hq0)
      · rw [Finset.mem_singleton.1 hq', mem_monomialSpanOfSet_iff R e hQR hα hu hE.1]
        exact ⟨hQR q hqQ, Or.inr h1⟩
    · intro H'
      have h2 := H' q hq
      rw [mem_monomialSpanOfSet_iff R e hQR hα hu hE.1] at h2
      rcases h2 with ⟨-, h1 | h1⟩
      · exact absurd h1 (unitMonomial_ne_zero e q)
      · exact ⟨R.mul_mem (hQR q hqQ) (hEx.2.2 q hq).1, Or.inr h1⟩

end

end MonomialIdealExpansion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
