import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IdealProductsAndPowers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupCompEq
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem adjoin_union_div_le_normalizedBlowupChart (A : Subalgebra vk.integer K) (S : Set K) (s : K) :
    Algebra.adjoin vk.integer ((A : Set K) ∪ (fun f => f / s) '' S) ≤ normalizedBlowupChart A S s := le_normalization _

theorem le_normalizedBlowupChart (A : Subalgebra vk.integer K) (S : Set K) (s : K) : A ≤ normalizedBlowupChart A S s := fun _ hx =>
  adjoin_union_div_le_normalizedBlowupChart A S s (Algebra.subset_adjoin (Or.inl hx))

theorem div_mem_normalizedBlowupChart (A : Subalgebra vk.integer K) {S : Set K} (s : K) {f : K} (hf : f ∈ S) :
    f / s ∈ normalizedBlowupChart A S s :=
  adjoin_union_div_le_normalizedBlowupChart A S s (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))

theorem mul_mem_of_mem_subalgebra {R : Subalgebra vk.integer K} {N : Submodule R K} {a x : K} (ha : a ∈ R) (hx : x ∈ N) :
    a * x ∈ N := by
  have := N.smul_mem ⟨a, ha⟩ hx
  simpa [Subalgebra.smul_def] using this

theorem normalizedBlowupChart_le_of_isValuationSubalgebra (hB : SpecLocalizationProperties vk) {A O : Subalgebra vk.integer K} {S : Set K} {g : K} (hO : IsValuationSubalgebra O) (hA : A ≤ O)
    (hg : g ≠ 0) (hS : S ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O {g}) : normalizedBlowupChart A S g ≤ O := by
  have hC : Algebra.adjoin vk.integer ((A : Set K) ∪ (fun f => f / g) '' S) ≤ O := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hA hx
    · obtain ⟨a, ha⟩ := mem_span_singleton.1 (hS hf)
      show f / g ∈ O
      rw [← ha, Subalgebra.smul_def, smul_eq_mul, mul_div_assoc, div_self hg, mul_one]
      exact a.2
  intro x hx
  exact (hB.normal_val).1 (mem_normalization_iff.1 hx) O hO hC

theorem away_normalizedBlowupChart_div_le (hB : SpecLocalizationProperties vk) (hN : NormalizedBlowupProperties vk) {A : Subalgebra vk.integer K} (hA : IsAffineChart A) {S : Set K} (hSf : S.Finite)
    {s s' : K} (_hs : s ∈ S) (hs' : s' ∈ S) (h0 : s ≠ 0) (h0' : s' ≠ 0) :
    away (normalizedBlowupChart A S s') (s / s') ≤ away (normalizedBlowupChart A S s) (s' / s) := by
  set E := away (normalizedBlowupChart A S s) (s' / s)
  have hBE : normalizedBlowupChart A S s ≤ E := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hinv : (s' / s)⁻¹ ∈ E := Algebra.subset_adjoin (Or.inr rfl)
  have hE : IsAffineChart E :=
    (hB.away_chart (hN.blc_chart hA hSf).1 (div_mem_normalizedBlowupChart A s hs') (div_ne_zero h0' h0)).1
  have hC : Algebra.adjoin vk.integer ((A : Set K) ∪ (fun f => f / s') '' S) ≤ E := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hBE (le_normalizedBlowupChart A S s hx)
    · have : f / s' = (f / s) * (s' / s)⁻¹ := by field_simp
      show f / s' ∈ E
      rw [this]
      exact E.mul_mem (hBE (div_mem_normalizedBlowupChart A s hf)) hinv
  refine Algebra.adjoin_le ?_
  rintro x (hx | hx)
  · refine hE.2.2 x ((hB.normal_val).2 fun O hO hEO => ?_)
    exact (hB.normal_val).1 (mem_normalization_iff.1 hx) O hO (hC.trans hEO)
  · rw [Set.mem_singleton_iff.1 hx, inv_div]
    exact hBE (div_mem_normalizedBlowupChart A s hs')

theorem away_normalizedBlowupChart_div_comm (hB : SpecLocalizationProperties vk) (hN : NormalizedBlowupProperties vk) {A : Subalgebra vk.integer K} (hA : IsAffineChart A) {S : Set K} (hSf : S.Finite)
    {s s' : K} (hs : s ∈ S) (hs' : s' ∈ S) (h0 : s ≠ 0) (h0' : s' ≠ 0) :
    away (normalizedBlowupChart A S s') (s / s') = away (normalizedBlowupChart A S s) (s' / s) :=
  le_antisymm (away_normalizedBlowupChart_div_le hB hN hA hSf hs hs' h0 h0') (away_normalizedBlowupChart_div_le hB hN hA hSf hs' hs h0' h0)

theorem eventually_div_pow_mul_mem_span (hB : SpecLocalizationProperties vk) (hN : NormalizedBlowupProperties vk) {A : Subalgebra vk.integer K} (hA : IsAffineChart A) {S : Set K} (hSf : S.Finite)
    (_hSA : S ⊆ A) {s s' : K} (hs : s ∈ S) (hs' : s' ∈ S) (h0 : s ≠ 0) (h0' : s' ≠ 0) {J' : IdealSheaf vk K}
    {T T' : Set K} (hT : ∀ R ∈ spec (normalizedBlowupChart A S s), J' R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T)
    (hT' : ∀ R ∈ spec (normalizedBlowupChart A S s'), J' R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T') {t : K} (ht : t ∈ T) :
    ∃ n, ∀ m ≥ n, (s / s') ^ m * t ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (normalizedBlowupChart A S s') T' := by
  have hf : s / s' ∈ normalizedBlowupChart A S s' := div_mem_normalizedBlowupChart A s' hs
  have hf0 : s / s' ≠ 0 := div_ne_zero h0 h0'
  have hD := (hB.away_chart (hN.blc_chart hA hSf).1 hf hf0).2
  have hE := (hB.away_chart (hN.blc_chart (s := s) hA hSf).1 (div_mem_normalizedBlowupChart A s hs')
    (div_ne_zero h0' h0)).2
  have heq := away_normalizedBlowupChart_div_comm hB hN hA hSf hs hs' h0 h0'
  have htD : t ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (away (normalizedBlowupChart A S s') (s / s')) T' := by
    refine (hB.span_local).2 fun R hR => ?_
    have h1 : R ∈ spec (normalizedBlowupChart A S s') := by rw [hD] at hR; exact hR.1
    have h2 : R ∈ spec (normalizedBlowupChart A S s) := by rw [heq, hE] at hR; exact hR.1
    rw [← hT' R h1, hT R h2]
    exact subset_span ht
  obtain ⟨n, hn⟩ := (hB.span_away hf hf0).1 htD
  refine ⟨n, fun m hm => ?_⟩
  have := mul_mem_of_mem_subalgebra (N := Submodule.span (normalizedBlowupChart A S s') T') (pow_mem hf (m - n)) hn
  rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm] at this

theorem pow_mul_mem_of_forall_div_pow_mul_mem_span (hB : SpecLocalizationProperties vk) {A : Subalgebra vk.integer K} (hA : IsAffineChart A) {S : Set K} (hSf : S.Finite) (hSA : S ⊆ A)
    {s : K} (hs : s ∈ S) (h0 : s ≠ 0) (T : K → Set K) (hT : ∀ s' ∈ S, s' ≠ 0 → T s' ⊆ normalizedBlowupChart A S s') {t : K} {d : ℕ}
    (h : ∀ s' ∈ S, s' ≠ 0 → (s / s') ^ d * t ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (normalizedBlowupChart A S s') (T s')) : s ^ d * t ∈ A := by
  refine hA.2.2 _ ((hB.normal_val).2 fun O hO hAO => ?_)
  obtain ⟨-, -, hv⟩ := hB.val hO
  obtain ⟨g, hg, hgS⟩ := hv S hSf ⟨s, hs⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    have : s ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O {(0 : K)} := by rw [← hgS]; exact subset_span hs
    obtain ⟨a, ha⟩ := mem_span_singleton.1 this
    exact h0 (by rw [← ha, smul_zero])
  have hle : normalizedBlowupChart A S g ≤ O := normalizedBlowupChart_le_of_isValuationSubalgebra hB hO hAO hg0 (by rw [← hgS]; exact subset_span)
  have h1 : (s / g) ^ d * t ∈ normalizedBlowupChart A S g := mem_of_mem_span_of_subset (hT g hg hg0) _ (h g hg hg0)
  have h2 : s ^ d * t = g ^ d * ((s / g) ^ d * t) := by rw [div_pow]; field_simp
  rw [h2]
  exact hle ((normalizedBlowupChart A S g).mul_mem (pow_mem (le_normalizedBlowupChart A S g (hSA hg)) d) h1)

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupCompEq
