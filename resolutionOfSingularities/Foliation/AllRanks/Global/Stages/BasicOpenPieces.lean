import Foliation.AllRanks.Global.Stages.RootPieceChart

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem locE_awayE {B : Subalgebra k E} {g : E} (hg : g ∈ B) (hg0 : g ≠ 0) (Q' : Ideal (awayE B g)) (hQ' : Q'.IsPrime) :
    locE (awayE B g) Q' = locE B (Q'.comap (Subalgebra.inclusion (subalgebra_le_awayE B g))) := by
  have hp : (Q'.comap (Subalgebra.inclusion (subalgebra_le_awayE B g))).IsPrime := Ideal.comap_isPrime _ Q'
  have hps := idealSet_comap_inclusion_eq_inter (subalgebra_le_awayE B g) Q'
  have hgU : IsUnitIn (locE (awayE B g) Q') g := by
    refine ⟨le_locE_self _ Q' (subalgebra_le_awayE B g hg), hg0, le_locE_self _ Q' (inv_mem_awayE_self B g)⟩
  have hgQ : g ∉ idealSet Q' := fun h => not_isUnitIn_locE_of_mem Q' hQ' h hgU
  apply le_antisymm
  · show localizationAt _ Q' ≤ _
    unfold localizationAt
    rw [Algebra.adjoin_le_iff]
    rintro y (hy | ⟨b, hb, rfl⟩)
    · refine awayE_le_of_inv_mem (le_locE_self B _) ?_ hy
      refine (isUnitIn_locE_of_not_mem _ hp hg ?_).2.2
      rw [hps]; exact fun h => hgQ h.1
    · obtain ⟨a, ha, n, hbe⟩ := exists_eq_div_pow_of_mem_awayE B g hg b.2
      have hbQ : (b : E) ∉ idealSet Q' := fun h => hb (by obtain ⟨b', hb', hbe'⟩ := h; rwa [← Subtype.ext hbe'])
      have hbU : IsUnitIn (locE (awayE B g) Q') (b : E) := isUnitIn_locE_of_not_mem Q' hQ' b.2 hbQ
      have haU : IsUnitIn (locE (awayE B g) Q') a := by
        have e1 : a = (b : E) * g ^ n := by
          rw [hbe, div_mul_cancel₀ _ (pow_ne_zero _ hgU.2.1)]
        rw [e1]; exact isUnitIn_mul hbU (isUnitIn_pow hgU n)
      have haQ : a ∉ idealSet (Q'.comap (Subalgebra.inclusion (subalgebra_le_awayE B g))) := by
        rw [hps]; rintro ⟨h, -⟩; exact not_isUnitIn_locE_of_mem Q' hQ' h haU
      have haU' := isUnitIn_locE_of_not_mem _ hp ha haQ
      have e2 : (b : E)⁻¹ = g ^ n * a⁻¹ := by
        rw [hbe, inv_div, div_eq_mul_inv]
      rw [e2]
      exact Subalgebra.mul_mem _ (le_locE_self B _ (B.pow_mem hg n)) haU'.2.2
  · show localizationAt B _ ≤ _
    unfold localizationAt
    rw [Algebra.adjoin_le_iff]
    rintro y (hy | ⟨b, hb, rfl⟩)
    · exact le_locE_self _ Q' (subalgebra_le_awayE B g hy)
    · have hbQ : (b : E) ∉ idealSet Q' := by
        intro h
        apply hb
        have : (b : E) ∈ idealSet (Q'.comap (Subalgebra.inclusion (subalgebra_le_awayE B g))) := by rw [hps]; exact ⟨h, b.2⟩
        obtain ⟨b', hb', hbe'⟩ := this
        rwa [← Subtype.ext hbe']
      exact (isUnitIn_locE_of_not_mem Q' hQ' (subalgebra_le_awayE B g b.2) hbQ).2.2

theorem exists_prime_awayE {B : Subalgebra k E} {g : E} (hg : g ∈ B) (hg0 : g ≠ 0) (Q : Ideal B) (hQ : Q.IsPrime)
    (hgQ : g ∉ idealSet Q) : ∃ Q' : Ideal (awayE B g), Q'.IsPrime ∧ Q'.comap (Subalgebra.inclusion (subalgebra_le_awayE B g)) = Q := by
  letI : Algebra B (awayE B g) := (Subalgebra.inclusion (subalgebra_le_awayE B g)).toRingHom.toAlgebra
  haveI := awayE_isLocalization_away B g hg hg0
  have hdisj : Disjoint (Submonoid.powers (⟨g, hg⟩ : B) : Set B) (Q : Set B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hgQ ⟨_, hQ.mem_of_pow_mem n hn, rfl⟩
  refine ⟨Q.map (algebraMap B (awayE B g)),
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (⟨g, hg⟩ : B)) _ Q hQ hdisj, ?_⟩
  exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (⟨g, hg⟩ : B)) (awayE B g) hQ hdisj

theorem adjoin_awayE (B : Subalgebra k E) {g : E} (hgB : g ∈ B) :
    IntermediateField.adjoin k (awayE B g : Set E) = IntermediateField.adjoin k (B : Set E) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    have : awayE B g ≤ (IntermediateField.adjoin k (B : Set E)).toSubalgebra := by
      refine Algebra.adjoin_le ?_
      rintro y (hy | hy)
      · exact IntermediateField.subset_adjoin k _ hy
      · rw [Set.mem_singleton_iff] at hy
        rw [hy]
        exact IntermediateField.inv_mem _ (IntermediateField.subset_adjoin k _ hgB)
    exact fun y hy => this hy
  · exact IntermediateField.adjoin.mono k _ _ (fun y hy => subalgebra_le_awayE B g hy)

theorem adjoinK_awayE (K : IntermediateField k E) (B : Subalgebra k E) {g : E} (hgB : g ∈ B) :
    IntermediateField.adjoin K (awayE B g : Set E) = IntermediateField.adjoin K (B : Set E) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    have : awayE B g ≤ (IntermediateField.adjoin K (B : Set E)).toSubalgebra.restrictScalars k := by
      refine Algebra.adjoin_le ?_
      rintro y (hy | hy)
      · exact IntermediateField.subset_adjoin K _ hy
      · rw [Set.mem_singleton_iff] at hy
        rw [hy]
        exact IntermediateField.inv_mem _ (IntermediateField.subset_adjoin K _ hgB)
    exact fun y hy => this hy
  · exact IntermediateField.adjoin.mono K _ _ (fun y hy => subalgebra_le_awayE B g hy)

theorem span_spanIn {B T : Subalgebra k E} (h : B ≤ T) (S : Set E) :
    Submodule.span T (spanIn B S) = Submodule.span T S := by
  apply le_antisymm
  · exact Submodule.span_le.2 (spanIn_subset_of_le' h)
  · exact Submodule.span_mono (subset_spanIn_self B S)

theorem pow_mem_spanIn_of_valuation {O' T : Subalgebra k E} (hO' : Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra O') (hTO : T ≤ O') {I S : Set E} {N' : ℕ}
    (hN' : 0 < N') (hS : ∀ x ∈ S, x ^ N' ∈ spanIn O' I) : ∀ x ∈ Submodule.span T S, x ^ N' ∈ spanIn O' I := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS y hy
  | zero => rw [zero_pow hN'.ne']; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    by_cases hy0 : y = 0
    · rw [hy0, add_zero]; exact hx
    by_cases hx0 : x = 0
    · rw [hx0, zero_add]; exact hy
    rcases hO' (x / y) with h | h
    · have e1 : (x + y) ^ N' = (x / y + 1) ^ N' * y ^ N' := by
        rw [← mul_pow, add_mul, div_mul_cancel₀ _ hy0, one_mul]
      rw [e1]
      have h1 : (x / y + 1) ^ N' ∈ O' := O'.pow_mem (O'.add_mem h O'.one_mem) N'
      have := (Submodule.span O' I).smul_mem (⟨_, h1⟩ : O') hy
      rwa [Algebra.smul_def] at this
    · have e1 : (x + y) ^ N' = (1 + y / x) ^ N' * x ^ N' := by
        rw [← mul_pow, add_mul, div_mul_cancel₀ _ hx0, one_mul]
      rw [e1]
      have hyx : y / x ∈ O' := by rw [← inv_div]; exact h
      have h1 : (1 + y / x) ^ N' ∈ O' := O'.pow_mem (O'.add_mem O'.one_mem hyx) N'
      have := (Submodule.span O' I).smul_mem (⟨_, h1⟩ : O') hx
      rwa [Algebra.smul_def] at this
  | smul t x _ hx =>
    rw [Algebra.smul_def, mul_pow]
    have h1 : ((t : E)) ^ N' ∈ O' := O'.pow_mem (hTO t.2) N'
    have := (Submodule.span O' I).smul_mem (⟨_, h1⟩ : O') hx
    rwa [Algebra.smul_def] at this

end Foliation.AllRanks.Global.Stages

end
