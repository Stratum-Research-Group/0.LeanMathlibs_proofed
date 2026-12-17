import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.EmptyResidualLocus
import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.InducedPresentations
import Desingularization.WeakFactorization.Principalization.IntrinsicExponents.ExponentBounds
import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.MonomialHullPresentation
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.SemistableReduction.BirationalAlgebra

universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

def presentationExponents {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) : Set (Fin P.coordinates.r → ℕ) :=
  P.initialSize ∪ ⋃ j, P.size j

theorem monomial_add_exponents {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (a b : Fin C.r → ℕ) :
    monomial C (a + b) = monomial C a * monomial C b := by
  simp only [monomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem monomial_ne_zero_of_coords {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (a : Fin C.r → ℕ) : monomial C a ≠ 0 := by
  simp only [monomial]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (C.e i).ne_zero

theorem subset_monomialHull' {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} : II R ⊆ monomialHull π II R := by
  intro x hx
  simp only [monomialHull, Set.mem_iInter]
  intro S hS
  exact hS.2 hx

theorem span_subset_span_of_subset {R : Subalgebra k K} {S T : Set K} (h : S ⊆ _root_.Desingularization.LogRegularModels.spanIn R T) : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.spanIn R T := by
  have hle : Submodule.span R S ≤ Submodule.span R T := Submodule.span_le.mpr h
  exact fun x hx => hle hx

theorem mem_span_singleton_iff {R : Subalgebra k K} {g x : K} : x ∈ _root_.Desingularization.LogRegularModels.spanIn R {g} ↔ ∃ c ∈ R, x = c * g := by
  show x ∈ Submodule.span R {g} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩

theorem exists_generator_of_span_eq_singleton {R : Subalgebra k K} {T : Set K} (hN : _root_.Desingularization.LogRegularModels.nonUnits R = _root_.Desingularization.LogRegularModels.spanIn R T) {S : Set K} {g : K}
    (hg0 : g ≠ 0) (h : _root_.Desingularization.LogRegularModels.spanIn R S = _root_.Desingularization.LogRegularModels.spanIn R {g}) : ∃ s ∈ S, _root_.Desingularization.LogRegularModels.spanIn R {s} = _root_.Desingularization.LogRegularModels.spanIn R {g} := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hN' : ∀ x, x ∈ _root_.Desingularization.LogRegularModels.nonUnits R ↔ x ∈ Submodule.span R T := by
    intro x; rw [hN]; rfl
  
  have hS : ∀ s ∈ S, ∃ c ∈ _root_.Desingularization.LogRegularModels.nonUnits R, s = c * g := by
    intro s hs
    have hs' : s ∈ _root_.Desingularization.LogRegularModels.spanIn R {g} := by
      rw [← h]; exact Submodule.subset_span hs
    obtain ⟨c, hc, rfl⟩ := InvariantRounds.mem_span_singleton_iff.mp hs'
    refine ⟨c, ⟨hc, ?_⟩, rfl⟩
    rintro ⟨-, hc0, hcinv⟩
    apply hcon _ hs
    apply Set.Subset.antisymm
    · apply InvariantRounds.span_subset_span_of_subset
      rintro x rfl
      exact InvariantRounds.mem_span_singleton_iff.mpr ⟨c, hc, rfl⟩
    · apply InvariantRounds.span_subset_span_of_subset
      rintro x rfl
      exact InvariantRounds.mem_span_singleton_iff.mpr ⟨c⁻¹, hcinv, by field_simp⟩
  
  let M : Submodule R K :=
    { carrier := {x | ∃ c ∈ _root_.Desingularization.LogRegularModels.nonUnits R, x = c * g}
      add_mem' := by
        rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
        refine ⟨c + d, ?_, by ring⟩
        rw [hN'] at hc hd ⊢
        exact add_mem hc hd
      zero_mem' := ⟨0, (hN' 0).mpr (zero_mem _), by ring⟩
      smul_mem' := by
        rintro r _ ⟨c, hc, rfl⟩
        refine ⟨(r : K) * c, ?_, ?_⟩
        · rw [hN'] at hc ⊢
          exact Submodule.smul_mem _ r hc
        · show (r : K) * (c * g) = (r : K) * c * g
          ring }
  have hSM : Submodule.span R S ≤ M := Submodule.span_le.mpr fun s hs => hS s hs
  have hg : g ∈ Submodule.span R S := by
    show g ∈ _root_.Desingularization.LogRegularModels.spanIn R S
    rw [h]; exact Submodule.subset_span (Set.mem_singleton g)
  obtain ⟨c, hc, hcg⟩ := hSM hg
  have hc1 : c = 1 := by
    have : 1 * g = c * g := by rw [one_mul]; exact hcg
    exact (mul_right_cancel₀ hg0 this).symm
  subst hc1
  exact hc.2 ⟨one_mem R, one_ne_zero, by simp⟩

variable {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}

theorem monomial_mem_of_snc (hX : SncSpace X π) (hR : R ∈ X) (C : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)) (hC : SncCoordinates C) (a : Fin C.r → ℕ) :
    monomial C a ∈ R := by
  have hQ : (fun i => (a i : ℤ)) ∈ C.Q := (hC _).mpr fun i => Int.natCast_nonneg _
  have hval : monomial C a = ((∏ i, C.e i ^ (fun i => (a i : ℤ)) i : Kˣ) : K) := by
    simp only [monomial, Units.coe_prod, Units.val_zpow_eq_zpow_val, zpow_natCast, Units.val_pow_eq_pow_val]
  by_cases ha : (fun i => (a i : ℤ)) = 0
  · have ha0 : a = 0 := by
      funext i
      have := congrFun ha i
      simpa using this
    subst ha0
    simp [monomial]
  · have hmem : ((∏ i, C.e i ^ (fun i => (a i : ℤ)) i : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      rw [C.maxl]
      exact Submodule.subset_span (Or.inl ⟨_, hQ, ha, rfl⟩)
    rw [hval]
    exact hmem.1

theorem exists_least_presentationExponent (hX : SncSpace X π) (hR : R ∈ X) (P : LogMonomialPresentation π II R) (hM : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull π II) R) :
    ∃ μ ∈ presentationExponents P, ∀ a ∈ presentationExponents P, μ ≤ a := by
  have hpt := (Principalization.IntrinsicExponents.isPoint_of_mem_snc_model hX hR).1
  have hH : monomialHull π II R = _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' presentationExponents P) :=
    TowerComposition.monomialHull_eq_span_presentation K X π II R P hX hR
  obtain ⟨g, hg⟩ := hM
  obtain ⟨a₀, ha₀⟩ := P.nondegenerate
  have hg0 : g ≠ 0 := by
    rintro rfl
    have h1 : monomial P.coordinates a₀ ∈ monomialHull π II R := by
      rw [hH]; exact Submodule.subset_span ⟨a₀, ha₀, rfl⟩
    rw [hg] at h1
    obtain ⟨c, -, hc⟩ := InvariantRounds.mem_span_singleton_iff.mp h1
    exact monomial_ne_zero_of_coords _ _ (by simpa using hc)
  obtain ⟨s, ⟨μ, hμ, rfl⟩, hs⟩ :=
    exists_generator_of_span_eq_singleton P.coordinates.maxl hg0 (hH.symm.trans hg)
  refine ⟨μ, hμ, fun a ha => ?_⟩
  have hmem : monomial P.coordinates a ∈ _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' {μ}) := by
    rw [Set.image_singleton, hs, ← hg, hH]
    exact Submodule.subset_span ⟨a, ha, rfl⟩
  obtain ⟨b, hb, hba⟩ :=
    Principalization.IntrinsicExponents.exists_exponent_le_of_mem_spanIn_monomials hpt P.coordinates P.snc {μ} a hmem
  rw [Set.mem_singleton_iff] at hb
  exact hb ▸ hba

private theorem monomial_mem_span_of_le (hX : SncSpace X π) (hR : R ∈ X) (C : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)) (hC : SncCoordinates C)
    {μ a : Fin C.r → ℕ} (h : μ ≤ a) : monomial C a ∈ _root_.Desingularization.LogRegularModels.spanIn R {monomial C μ} := by
  have ha : a = (a - μ) + μ := by
    funext i
    have hi : μ i ≤ a i := h i
    simp only [Pi.add_apply, Pi.sub_apply]
    omega
  rw [InvariantRounds.mem_span_singleton_iff]
  refine ⟨monomial C (a - μ), monomial_mem_of_snc hX hR C hC _, ?_⟩
  rw [← monomial_add_exponents, ← ha]

theorem monomialHull_eq_span_least (hX : SncSpace X π) (hR : R ∈ X) (P : LogMonomialPresentation π II R) {μ : Fin P.coordinates.r → ℕ}
    (hμ : μ ∈ presentationExponents P) (hle : ∀ a ∈ presentationExponents P, μ ≤ a) : monomialHull π II R = _root_.Desingularization.LogRegularModels.spanIn R {monomial P.coordinates μ} := by
  rw [TowerComposition.monomialHull_eq_span_presentation K X π II R P hX hR]
  apply Set.Subset.antisymm
  · apply InvariantRounds.span_subset_span_of_subset
    rintro x ⟨a, ha, rfl⟩
    exact monomial_mem_span_of_le hX hR P.coordinates P.snc (hle a ha)
  · apply InvariantRounds.span_subset_span_of_subset
    rintro x rfl
    exact Submodule.subset_span ⟨μ, hμ, rfl⟩

theorem mem_hullIndices_iff (hX : SncSpace X π) (hR : R ∈ X) (P : LogMonomialPresentation π II R) {μ : Fin P.coordinates.r → ℕ}
    (hμ : μ ∈ presentationExponents P) (hle : ∀ a ∈ presentationExponents P, μ ≤ a) (j : Fin P.coefficient') : j ∈ hullIndices P ↔ μ ∈ P.size j := by
  have hpt := (Principalization.IntrinsicExponents.isPoint_of_mem_snc_model hX hR).1
  have hsub : P.size j ⊆ presentationExponents P := fun a ha => Or.inr (Set.mem_iUnion.mpr ⟨j, ha⟩)
  have heq := monomialHull_eq_span_least hX hR P hμ hle
  simp only [hullIndices, Set.mem_ofPred_eq]
  rw [heq]
  constructor
  · intro h
    have hm : monomial P.coordinates μ ∈ _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.size j) := by
      rw [h]; exact Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨b, hb, hbμ⟩ :=
      Principalization.IntrinsicExponents.exists_exponent_le_of_mem_spanIn_monomials hpt P.coordinates P.snc _ μ hm
    have hbe : b = μ := le_antisymm hbμ (hle b (hsub hb))
    exact hbe ▸ hb
  · intro h
    apply Set.Subset.antisymm
    · apply InvariantRounds.span_subset_span_of_subset
      rintro x ⟨a, ha, rfl⟩
      exact monomial_mem_span_of_le hX hR P.coordinates P.snc (hle a (hsub ha))
    · apply InvariantRounds.span_subset_span_of_subset
      rintro x rfl
      exact Submodule.subset_span ⟨μ, h, rfl⟩

theorem eq_monomialHull_iff_least_mem (hX : SncSpace X π) (hR : R ∈ X) (P : LogMonomialPresentation π II R) {μ : Fin P.coordinates.r → ℕ}
    (hμ : μ ∈ presentationExponents P) (hle : ∀ a ∈ presentationExponents P, μ ≤ a) : II R = monomialHull π II R ↔ μ ∈ P.initialSize := by
  have hpe := P.presentation_eq
  have heq := monomialHull_eq_span_least hX hR P hμ hle
  constructor
  · intro h
    have h1 : monomial P.coordinates μ ∈ II R := by
      rw [h, heq]; exact Submodule.subset_span (Set.mem_singleton _)
    rw [hpe] at h1
    have hm : monomial P.coordinates μ ∈ _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.initialSize ∪ Set.range P.coordinates.y) := by
      refine InvariantRounds.span_subset_span_of_subset ?_ h1
      rintro x (⟨a, ha, rfl⟩ | hx)
      · exact Submodule.subset_span (Or.inl ⟨a, ha, rfl⟩)
      · simp only [Set.mem_iUnion, Set.mem_image] at hx
        obtain ⟨j, a, ha, rfl⟩ := hx
        have hy : P.coordinates.y (P.unit j) ∈ _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.initialSize ∪ Set.range P.coordinates.y) :=
          Submodule.subset_span (Or.inr ⟨_, rfl⟩)
        exact InvariantRounds.span_subset_span_of_subset (Set.singleton_subset_iff.mpr hy)
          (InvariantRounds.mem_span_singleton_iff.mpr ⟨_, monomial_mem_of_snc hX hR _ P.snc a, rfl⟩)
    obtain ⟨b, hb, hbμ⟩ :=
      Principalization.IntrinsicExponents.exists_exponent_le_of_mem_model hX hR P.coordinates P.snc P.initialSize μ hm
    have hbe : b = μ := le_antisymm hbμ (hle b (Or.inl hb))
    exact hbe ▸ hb
  · intro h
    apply Set.Subset.antisymm subset_monomialHull'
    rw [heq, hpe]
    apply InvariantRounds.span_subset_span_of_subset
    rintro x rfl
    exact Submodule.subset_span (Or.inl ⟨μ, h, rfl⟩)

end

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
