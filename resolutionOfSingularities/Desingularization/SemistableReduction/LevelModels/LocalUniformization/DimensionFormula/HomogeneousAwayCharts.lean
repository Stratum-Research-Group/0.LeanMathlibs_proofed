import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.PowersInRadicals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem le_away (A : Subalgebra vk.integer K) (f : K) : A ≤ away A f := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_away_mul {A : Subalgebra vk.integer K} {a g : K} (ha0 : a ≠ 0) (hg : g ∈ A) (hg0 : g ≠ 0) :
    a⁻¹ ∈ away A (a * g) := by
  have e : a⁻¹ = g * (a * g)⁻¹ := by field_simp
  rw [e]
  exact mul_mem (le_away A _ hg) (Algebra.subset_adjoin (Or.inr rfl))

theorem away_le_away_mul {A : Subalgebra vk.integer K} {f₁ f₂ : K} (h1 : f₁ ≠ 0) (h2 : f₂ ∈ A) (h20 : f₂ ≠ 0) :
    away A f₁ ≤ away A (f₁ * f₂) := by
  unfold away
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | hx)
  · exact le_away A _ hx
  · rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact inv_mem_away_mul h1 h2 h20

theorem mem_span_of_mul_mem_span_of_inv_mem {R : Subalgebra vk.integer K} {X : Set K} {b x : K} (hb0 : b ≠ 0) (hbi : b⁻¹ ∈ R)
    (h : b * x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R X) : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R X := by
  have := Submodule.smul_mem (Submodule.span R X) (⟨b⁻¹, hbi⟩ : R) h
  have e : ((⟨b⁻¹, hbi⟩ : R) • (b * x) : K) = x := by
    show b⁻¹ * (b * x) = x
    rw [inv_mul_cancel_left₀ hb0]
  rw [e] at this
  exact this

theorem isUnitIn_prod {R : Subalgebra vk.integer K} (T : Finset K) (b : K → K) (h : ∀ t ∈ T, IsUnitIn R (b t)) :
    IsUnitIn R (∏ t ∈ T, b t) :=
  Finset.prod_induction b (IsUnitIn R)
    (fun x y hx hy => ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩)
    ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩ h

theorem isHomogeneous_prod {j} (G : TorusGrading vk K j) (T : Finset K) (b : K → K) (h : ∀ t ∈ T, IsHomogeneous G (b t)) :
    IsHomogeneous G (∏ t ∈ T, b t) :=
  Finset.prod_induction b (IsHomogeneous G)
    (fun x y ⟨l, hx⟩ ⟨l', hy⟩ => ⟨l + l', G.mul l l' x y hx hy⟩) ⟨0, G.one⟩ h

theorem isHomogeneous_inv {j} {G : TorusGrading vk K j} {f : K} (h : IsHomogeneous G f) : IsHomogeneous G f⁻¹ := by
  obtain ⟨l, hl⟩ := h
  exact ⟨-l, G.inv l f hl⟩

theorem prod_mem_and_mem_span_of_away_prod_le {A R : Subalgebra vk.integer K} (T : Finset K) (b : K → K) (X : Set K)
    (hb : ∀ t ∈ T, b t ∈ A ∧ IsUnitIn R (b t) ∧ b t * t ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A X) :
    (∏ t ∈ T, b t) ∈ A ∧ IsUnitIn R (∏ t ∈ T, b t) ∧
      ∀ R' : Subalgebra vk.integer K, away A (∏ t ∈ T, b t) ≤ R' → ∀ t ∈ T, t ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' X := by
  classical
  refine ⟨prod_mem fun t ht => (hb t ht).1, isUnitIn_prod T b fun t ht => (hb t ht).2.1, fun R' hR' t ht => ?_⟩
  have e := (Finset.mul_prod_erase T b ht).symm
  have hg : (∏ t' ∈ T.erase t, b t') ∈ A := prod_mem fun t' ht' => (hb t' (Finset.mem_of_mem_erase ht')).1
  have hg0 : (∏ t' ∈ T.erase t, b t') ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun t' ht' => (hb t' (Finset.mem_of_mem_erase ht')).2.1.2.1
  have hb0 : b t ≠ 0 := (hb t ht).2.1.2.1
  have hinv : (b t)⁻¹ ∈ R' := hR' (by rw [e]; exact inv_mem_away_mul hb0 hg hg0)
  refine mem_span_of_mul_mem_span_of_inv_mem hb0 hinv ?_
  exact span_subset_span_of_le_of_subset ((le_away A _).trans hR') (subset_span R' X) (hb t ht).2.2

theorem isAffineChart_away_and_spec_away_subset (hB : SpecLocalizationProperties vk) {W : ModelSpace vk K} {A R : Subalgebra vk.integer K} (hA : IsAffineChart A) (hAW : spec A ⊆ W)
    (hRA : R ∈ spec A) {f : K} (hf : f ∈ A) (hfU : IsUnitIn R f) (P : Subalgebra vk.integer K → Prop)
    (hP : ∀ R' ∈ spec A, away A f ≤ R' → P R') :
    IsAffineChart (away A f) ∧ R ∈ spec (away A f) ∧ spec (away A f) ⊆ {R ∈ W | P R} := by
  obtain ⟨hc, hsp⟩ := hB.away_chart hA hf hfU.2.1
  refine ⟨hc, by rw [hsp]; exact ⟨hRA, hfU⟩, fun R' hR' => ?_⟩
  have hR'A : R' ∈ spec A := by
    rw [hsp] at hR'
    exact hR'.1
  exact ⟨hAW hR'A, hP R' hR'A (le_of_mem_spec hR')⟩

theorem isHomogeneousSubalgebra_away (hG : GradedSubalgebraProperties vk) {j} {G : TorusGrading vk K j} {A : Subalgebra vk.integer K} (hGA : G.IsHomogeneousSubalgebra A) {f : K} (hf : IsHomogeneous G f) :
    G.IsHomogeneousSubalgebra (away A f) :=
  hG.adjoin hGA fun g hg => by
    rw [Set.mem_singleton_iff] at hg
    rw [hg]
    exact isHomogeneous_inv hf

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings
