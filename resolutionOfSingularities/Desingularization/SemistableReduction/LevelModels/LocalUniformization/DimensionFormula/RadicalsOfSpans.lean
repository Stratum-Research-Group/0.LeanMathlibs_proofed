import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
open scoped Pointwise
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def spanIdeal (A : Subalgebra vk.integer K) (T : Set K) : Ideal A := Ideal.span (Subtype.val ⁻¹' T)

theorem map_spanIdeal_eq_span (A : Subalgebra vk.integer K) {T : Set K} (hT : T ⊆ A) :
    Submodule.map (Algebra.ofId A K).toLinearMap (spanIdeal A T) = Submodule.span A T := by
  unfold spanIdeal
  rw [Ideal.span, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨⟨x, hT hx⟩, hx, rfl⟩

theorem coe_mem_span_iff_mem_spanIdeal {A : Subalgebra vk.integer K} {T : Set K} (hT : T ⊆ A) {x : A} :
    (x : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T ↔ x ∈ spanIdeal A T := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  rw [← map_spanIdeal_eq_span A hT]
  constructor
  · rintro ⟨y, hy, e⟩
    have : y = x := Subtype.ext e
    exact this ▸ hy
  · intro hx; exact ⟨x, hx, rfl⟩

theorem span_subset_of_subset {A : Subalgebra vk.integer K} {T : Set K} (hT : T ⊆ A) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T ⊆ A :=
  fun x hx => mem_of_mem_span_of_subset hT x hx

theorem span_span (A : Subalgebra vk.integer K) (T : Set K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; rw [Submodule.span_eq]

theorem subset_span (A : Subalgebra vk.integer K) (T : Set K) : T ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T := fun _ h => Submodule.subset_span h

theorem span_subset_span_of_le_of_subset {A B : Subalgebra vk.integer K} (h : A ≤ B) {T T' : Set K} (hT : T ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span B T') :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span B T' := by
  intro x hx
  have : x ∈ Submodule.span B ((Submodule.span A T : Submodule A K) : Set K) := Submodule.subset_span hx
  rw [span_span_of_le h] at this
  have h2 : Submodule.span B T ≤ Submodule.span B T' := by
    rw [span_le]; exact hT
  exact h2 this

theorem span_span_of_le {A B : Subalgebra vk.integer K} (h : A ≤ B) (T : Set K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span B (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span B T := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.span_span_of_le h]

theorem le_of_mem_spec {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h; exact le_localizationAt A p

theorem coe_mem_radical_iff_mem_radical_spanIdeal {A : Subalgebra vk.integer K} {T : Set K} (hT : T ⊆ A) {x : A} :
    (x : K) ∈ radical A T ↔ x ∈ (spanIdeal A T).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    refine ⟨n, (coe_mem_span_iff_mem_spanIdeal hT).1 ?_⟩
    simpa using hn
  · rintro ⟨n, hn⟩
    refine ⟨x.2, n, ?_⟩
    have := (coe_mem_span_iff_mem_spanIdeal hT).2 hn
    simpa using this

theorem radical_subset {A : Subalgebra vk.integer K} {T : Set K} : radical A T ⊆ A := fun _ h => h.1

theorem radical_span (A : Subalgebra vk.integer K) (T : Set K) : radical A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T) = radical A T := by
  unfold radical; rw [span_span]

theorem span_subset_radical {A : Subalgebra vk.integer K} {T : Set K} (hT : T ⊆ A) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T ⊆ radical A T :=
  fun x hx => ⟨span_subset_of_subset hT hx, 1, by simpa using hx⟩

theorem span_radical {A : Subalgebra vk.integer K} {T : Set K} (hT : T ⊆ A) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A (radical A T) = radical A T := by
  apply Set.Subset.antisymm _ (subset_span _ _)
  intro x hx
  have hx' : x ∈ A := span_subset_of_subset (radical_subset (A := A) (T := T)) hx
  have : (⟨x, hx'⟩ : A) ∈ spanIdeal A (radical A T) := (coe_mem_span_iff_mem_spanIdeal (radical_subset (A := A) (T := T))).1 hx
  have h2 : spanIdeal A (radical A T) ≤ (spanIdeal A T).radical := by
    unfold spanIdeal; rw [Ideal.span_le]
    intro y hy; exact (coe_mem_radical_iff_mem_radical_spanIdeal hT).1 hy
  exact (coe_mem_radical_iff_mem_radical_spanIdeal hT).2 (h2 this)

theorem not_mem_of_isUnitIn_localizationAt {A : Subalgebra vk.integer K} {P : Ideal A} (hP : P.IsPrime) {c : A}
    (hc : IsUnitIn (localizationAt A P) c) : c ∉ P := by
  intro hcP
  obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hP).1 hc.2.2
  apply hb
  have ha : (a : K) = (c : K)⁻¹ * b := by rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
  have : (b : K) = c * a := by rw [ha, mul_inv_cancel_left₀ hc.2.1]
  have : b = c * a := Subtype.ext (by simpa using this)
  rw [this]; exact P.mul_mem_right a hcP

theorem radical_span_eq_span_radical_of_isLocalizationOf {A R : Subalgebra vk.integer K} (span_loc : ∀ {S : Set K} {x : K}, (x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S ↔ ∃ b ∈ A, IsUnitIn R b ∧ b * x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A S))
    (hAR : IsLocalizationOf A R) {T : Set K} (hT : T ⊆ A) : radical R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (radical A T) := by
  rw [radical_span]
  apply Set.Subset.antisymm
  · rintro f ⟨hfR, n, hn⟩
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hAR.2 f hfR
    obtain ⟨c, hc, hcU, hcn⟩ := span_loc.1 hn
    have hb0 : (b : K) ≠ 0 := hbU.2.1
    have hc0 : (c : K) ≠ 0 := hcU.2.1
    have h1 : c * a ^ n ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T := by
      have := Submodule.smul_mem (Submodule.span A T) (⟨b ^ n, pow_mem hb n⟩ : A) hcn
      have e : ((⟨b ^ n, pow_mem hb n⟩ : A) • (c * (a / b) ^ n) : K) = c * a ^ n := by
        show b ^ n * (c * (a / b) ^ n) = c * a ^ n
        rw [div_pow]; field_simp
      rw [e] at this; exact this
    have h2 : (c * a) ^ (n + 1) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T := by
      have := Submodule.smul_mem (Submodule.span A T) (⟨c ^ n * a, mul_mem (pow_mem hc n) ha⟩ : A) h1
      have e : ((⟨c ^ n * a, mul_mem (pow_mem hc n) ha⟩ : A) • (c * a ^ n) : K) = (c * a) ^ (n + 1) := by
        show c ^ n * a * (c * a ^ n) = (c * a) ^ (n + 1)
        ring
      rw [e] at this; exact this
    have hca : c * a ∈ radical A T := ⟨mul_mem hc ha, n + 1, h2⟩
    have hinv : (c * b)⁻¹ ∈ R := by rw [mul_inv]; exact mul_mem hcU.2.2 hbU.2.2
    have := Submodule.smul_mem (Submodule.span R (radical A T)) (⟨(c * b)⁻¹, hinv⟩ : R) (Submodule.subset_span hca)
    have e : ((⟨(c * b)⁻¹, hinv⟩ : R) • (c * a) : K) = a / b := by
      show (c * b)⁻¹ * (c * a) = a / b
      field_simp
    rw [e] at this; exact this
  · have hTR : T ⊆ R := fun x hx => hAR.1 (hT hx)
    have : radical A T ⊆ radical R T := fun x ⟨hxA, n, hn⟩ =>
      ⟨hAR.1 hxA, n, span_subset_span_of_le_of_subset hAR.1 (subset_span R T) hn⟩
    calc Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (radical A T) ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (radical R T) := span_subset_span_of_le_of_subset le_rfl (this.trans (subset_span _ _))
      _ = radical R T := span_radical hTR

theorem radical_span_eq_span_radical_of_mem_spec (hB : SpecLocalizationProperties vk) {A R : Subalgebra vk.integer K} (hR : R ∈ spec A) {T : Set K} (hT : T ⊆ A) :
    radical R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (radical A T) :=
  radical_span_eq_span_radical_of_isLocalizationOf (fun {_ _} => hB.span_loc (hB.spec_iff.1 hR).2) (hB.spec_iff.1 hR).2 hT

theorem exists_finite_radical_span_eq_span_of_isAffineChart (hB : SpecLocalizationProperties vk) {A : Subalgebra vk.integer K} (hA : IsAffineChart A) {T : Set K} (hT : T ⊆ A)
    (hne : ∃ f ∈ T, f ≠ 0) (hfg : ∃ T' : Set K, T'.Finite ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A (radical A T)) :
    ∃ S : Set K, S.Finite ∧ S ⊆ A ∧ (∃ f ∈ S, f ≠ 0) ∧
      ∀ R ∈ spec A, radical R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S := by
  obtain ⟨S₀, hS₀, hfin, hspan⟩ := hB.fin_span hfg (radical_subset : radical A T ⊆ A)
  obtain ⟨f, hf, hf0⟩ := hne
  have hfr : f ∈ radical A T := span_subset_radical hT (subset_span _ _ hf)
  have hsub : insert f S₀ ⊆ radical A T := Set.insert_subset hfr hS₀
  have hS : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A (insert f S₀) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A (radical A T) := by
    apply Set.Subset.antisymm (span_subset_span_of_le_of_subset le_rfl (hsub.trans (subset_span _ _)))
    rw [← hspan]; exact span_subset_span_of_le_of_subset le_rfl ((Set.subset_insert _ _).trans (subset_span _ _))
  refine ⟨insert f S₀, hfin.insert f, hsub.trans radical_subset, ⟨f, Set.mem_insert _ _, hf0⟩, fun R hR => ?_⟩
  rw [radical_span_eq_span_radical_of_mem_spec hB hR hT, ← span_span_of_le (le_of_mem_spec hR) (radical A T), ← hS, span_span_of_le (le_of_mem_spec hR)]

theorem coe_submoduleSpan_eq_span (R : Subalgebra vk.integer K) (X : Set K) : (Submodule.span R X : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R X := rfl

theorem idealMul_eq_span_mul {R : Subalgebra vk.integer K} {I J : IdealSheaf vk K} {S₁ S₂ : Set K} (h1 : I R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S₁)
    (h2 : J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S₂) : idealMul I J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (S₁ * S₂) := by
  have e : idealMul I J R = (Submodule.span R (idealMul I J R) : Set K) := by unfold idealMul Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; rw [Submodule.span_eq]
  rw [e, span_idealMul (le_refl R) I J, h1, h2]; unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; rw [Submodule.span_eq, Submodule.span_eq, span_mul_span]

theorem idealAdd_eq_span_union {R : Subalgebra vk.integer K} {I J : IdealSheaf vk K} {S₁ S₂ : Set K} (h1 : I R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S₁)
    (h2 : J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S₂) : idealAdd I J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (S₁ ∪ S₂) := by
  unfold idealAdd; rw [h1, h2]; unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; rw [span_union, span_union, Submodule.span_eq, Submodule.span_eq]

theorem idealPow_eq_span_pow {R : Subalgebra vk.integer K} {I : IdealSheaf vk K} {S₁ : Set K} (h1 : I R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S₁) (n : ℕ) :
    idealPow I n R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (S₁ ^ n) := by
  unfold idealPow; rw [h1]; unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; rw [Submodule.span_eq, span_pow]

theorem isHomogeneous_of_mem_mul {j} (G : TorusGrading vk K j) {S₁ S₂ : Set K} (h1 : ∀ f ∈ S₁, IsHomogeneous G f) (h2 : ∀ f ∈ S₂, IsHomogeneous G f) :
    ∀ f ∈ S₁ * S₂, IsHomogeneous G f := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  obtain ⟨l, hl⟩ := h1 a ha; obtain ⟨l', hl'⟩ := h2 b hb
  exact ⟨l + l', G.mul l l' a b hl hl'⟩

theorem isHomogeneous_of_mem_pow {j} (G : TorusGrading vk K j) {S : Set K} (h : ∀ f ∈ S, IsHomogeneous G f) : ∀ n : ℕ, ∀ f ∈ S ^ n, IsHomogeneous G f := by
  intro n
  induction n with
  | zero => intro f hf; rw [pow_zero, Set.mem_one] at hf; exact ⟨0, hf ▸ G.one⟩
  | succ n ih => rw [pow_succ]; exact isHomogeneous_of_mem_mul G ih h

theorem mul_subset_of_subset {A : Subalgebra vk.integer K} {S₁ S₂ : Set K} (h1 : S₁ ⊆ A) (h2 : S₂ ⊆ A) : S₁ * S₂ ⊆ A := by
  rintro _ ⟨a, ha, b, hb, rfl⟩; exact mul_mem (h1 ha) (h2 hb)

theorem pow_subset_of_subset {A : Subalgebra vk.integer K} {S : Set K} (h : S ⊆ A) : ∀ n : ℕ, S ^ n ⊆ A := by
  intro n
  induction n with
  | zero => intro f hf; rw [pow_zero, Set.mem_one] at hf; exact hf ▸ one_mem _
  | succ n ih => rw [pow_succ]; exact mul_subset_of_subset ih h

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings
