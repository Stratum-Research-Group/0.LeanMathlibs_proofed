import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.GenericPointExistence
import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.FiniteWitnesses
import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualRound.LeastExponents
import Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.PointsAndSubspaces
import Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.BirationalAlgebraFacts.BirationalAlgebraFacts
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
namespace Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.GenericPoints
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.InvariantRounds Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualRound (span_subset_span_of_subset_span exists_least_exponent_of_principal exponent_le_of_monomial_div_mem)

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem subset_monomialHull (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) : II R ⊆ monomialHull π II R := by
  intro x hx
  unfold monomialHull
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, and_imp]
  intro S _ hS
  exact hS hx

theorem monomialHull_subset_of_monomial {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {g : K} (hg : g ∈ _root_.Desingularization.LogRegularModels.monomials π R) (h : II R ⊆ _root_.Desingularization.LogRegularModels.spanIn R {g}) :
    monomialHull π II R ⊆ _root_.Desingularization.LogRegularModels.spanIn R {g} := by
  intro x hx
  unfold monomialHull at hx
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, and_imp] at hx
  exact hx {g} (Set.singleton_subset_iff.2 hg) h

theorem spanIn_subset_of_le {z R' : Subalgebra k K} (hle : z ≤ R') (S : Set K) : _root_.Desingularization.LogRegularModels.spanIn z S ⊆ _root_.Desingularization.LogRegularModels.spanIn R' S := by
  intro x hx
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y w _ _ hy hw => exact Submodule.add_mem _ hy hw
  | smul c y _ hy =>
    have h := Submodule.smul_mem (Submodule.span R' S) (⟨(c : K), hle c.2⟩ : R') hy
    rw [Subalgebra.smul_def] at h ⊢
    exact h

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {c x : K} (hc : c ∈ R) (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R S) :
    c * x ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hx ⊢
  have h := Submodule.smul_mem (Submodule.span R S) (⟨c, hc⟩ : R) hx
  rwa [Subalgebra.smul_def, smul_eq_mul] at h

theorem monomial_mem_of_le {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {z R' : Subalgebra k K} {g : K} (hle : z ≤ R')
    (hπ : π R' = _root_.Desingularization.LogRegularModels.spanIn R' (π z)) (hp : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt π z) (hg : g ∈ _root_.Desingularization.LogRegularModels.monomials π z) : g ∈ _root_.Desingularization.LogRegularModels.monomials π R' := by
  obtain ⟨hgz, hg0, hrad⟩ := hg
  obtain ⟨h, hh⟩ := hp
  have hhz : h ∈ π z := by
    rw [hh]
    exact Submodule.subset_span (Set.mem_singleton h)
  obtain ⟨hzh, n, hn⟩ := hrad hhz
  simp only [_root_.Desingularization.LogRegularModels.monomials, Set.mem_ofPred_eq]
  refine ⟨hle hgz, hg0, ?_⟩
  intro x hx
  rw [hπ, hh] at hx
  have hx' : x ∈ _root_.Desingularization.LogRegularModels.spanIn R' {h} :=
    span_subset_span_of_subset_span (spanIn_subset_of_le hle {h}) hx
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hx'
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx'
  rw [Subalgebra.smul_def, smul_eq_mul]
  simp only [_root_.Desingularization.LogRegularModels.radical, Set.mem_ofPred_eq]
  refine ⟨R'.mul_mem r.2 (hle hzh), n, ?_⟩
  rw [mul_pow]
  exact mul_mem_spanIn (R'.pow_mem r.2 n) (spanIn_subset_of_le hle {g} hn)

theorem eq_monomialHull_of_unit_multiple {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {z R' : Subalgebra k K} {g f : K} (hle : z ≤ R')
    (hII : II R' = _root_.Desingularization.LogRegularModels.spanIn R' (II z)) (hπ : π R' = _root_.Desingularization.LogRegularModels.spanIn R' (π z)) (hp : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt π z) (hg : g ∈ _root_.Desingularization.LogRegularModels.monomials π z)
    (hM : monomialHull π II z = _root_.Desingularization.LogRegularModels.spanIn z {g}) (hf : _root_.Desingularization.LogRegularModels.IsUnitIn R' f) (hgf : g * f ∈ II z) : II R' = monomialHull π II R' := by
  have hgR' : g ∈ _root_.Desingularization.LogRegularModels.monomials π R' := monomial_mem_of_le hle hπ hp hg
  apply Set.Subset.antisymm (subset_monomialHull π II R')
  have hIIg : II R' ⊆ _root_.Desingularization.LogRegularModels.spanIn R' {g} := by
    rw [hII]
    apply span_subset_span_of_subset_span
    intro x hx
    have hx' := subset_monomialHull π II z hx
    rw [hM] at hx'
    exact spanIn_subset_of_le hle {g} hx'
  refine (monomialHull_subset_of_monomial hgR' hIIg).trans ?_
  obtain ⟨-, hf0, hfi⟩ := hf
  rw [hII]
  apply span_subset_span_of_subset_span
  intro y hy
  rw [Set.mem_singleton_iff.1 hy]
  have hgf' : g * f ∈ _root_.Desingularization.LogRegularModels.spanIn R' (II z) := Submodule.subset_span hgf
  have hm := mul_mem_spanIn hfi hgf'
  rwa [mul_comm g f, ← mul_assoc, inv_mul_cancel₀ hf0, one_mul] at hm

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K]

theorem stalk_eq_spanIn_of_le {X : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J) {z R' : Subalgebra k K}
    (hz : z ∈ X) (hR' : R' ∈ X) (hle : z ≤ R') : J R' = _root_.Desingularization.LogRegularModels.spanIn R' (J z) := by
  have ssp := subalgebraSpectrumProperties k
  obtain ⟨⟨s, -, -, hchart, hXs⟩, hsep⟩ := hX
  have hzA' : z ∈ ⋃ A ∈ s, _root_.Desingularization.LogRegularModels.spec A := hXs ▸ hz
  obtain ⟨A, hAs, hzA⟩ := Set.mem_iUnion₂.1 hzA'
  have hAX : _root_.Desingularization.LogRegularModels.spec A ⊆ X := by
    rw [hXs]
    exact Set.subset_biUnion_of_mem (u := fun A => _root_.Desingularization.LogRegularModels.spec A) hAs
  obtain ⟨-, hAz, -⟩ := ssp.spec_iff.1 hzA
  have hR'B : R' ∈ ⋃ A ∈ s, _root_.Desingularization.LogRegularModels.spec A := hXs ▸ hR'
  obtain ⟨B, -, hR'B⟩ := Set.mem_iUnion₂.1 hR'B
  have hR'loc := (ssp.spec_iff.1 hR'B).1
  obtain ⟨R0, ⟨hR0A, hdom⟩, -⟩ := ssp.centre hR'loc (hAz.trans hle)
  obtain ⟨O, hOval, hOdom⟩ := ssp.val_ex hR'loc
  obtain ⟨d1, d2⟩ := hdom
  obtain ⟨o1, o2⟩ := hOdom
  have hOR0 : _root_.Desingularization.LogRegularModels.Dominates O R0 := by
    unfold _root_.Desingularization.LogRegularModels.Dominates
    exact ⟨d1.trans o1, d2.trans o2⟩
  have hOR' : _root_.Desingularization.LogRegularModels.Dominates O R' := by
    unfold _root_.Desingularization.LogRegularModels.Dominates
    exact ⟨o1, o2⟩
  have heq : R0 = R' := hsep R0 (hAX hR0A) R' hR' O hOval hOR0 hOR'
  rw [heq] at hR0A
  obtain ⟨S, -, -, -, hS⟩ := hJ A (hchart A hAs) hAX
  rw [hS R' hR0A, hS z hzA]
  apply Set.Subset.antisymm
  · apply span_subset_span_of_subset_span
    intro x hx
    exact Submodule.subset_span (Submodule.subset_span hx)
  · exact span_subset_span_of_subset_span (spanIn_subset_of_le hle S)

end

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.GenericPoints
