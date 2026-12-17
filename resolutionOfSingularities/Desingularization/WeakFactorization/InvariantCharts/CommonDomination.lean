import Desingularization.WeakFactorization.InvariantCharts.SlicesCoveredByCharts
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.InvariantCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem le_of_common_dominating {V R R' R₀ : Subalgebra k K} (hRV : R ∈ _root_.Desingularization.LogRegularModels.spec V) (hVR₀ : V ≤ R₀) (hdom : _root_.Desingularization.LogRegularModels.Dominates R' R)
    (hdom₀ : _root_.Desingularization.LogRegularModels.Dominates R' R₀) : R ≤ R₀ := by
  obtain ⟨p, hp, rfl⟩ := hRV
  refine Algebra.adjoin_le (Set.union_subset (fun x hx => hVR₀ hx) ?_)
  rintro _ ⟨b, hb, rfl⟩
  have hb0 : (b : K) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact p.zero_mem)
  have hbR : (b : K) ∈ _root_.Desingularization.LogRegularModels.localizationAt V p :=
    Algebra.subset_adjoin (Or.inl b.2)
  have hbinv : (b : K)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt V p :=
    Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  have hu : _root_.Desingularization.LogRegularModels.IsUnitIn R' (b : K) := ⟨hdom.1 hbR, hb0, hdom.1 hbinv⟩
  exact (isUnitIn_of_dominates hdom₀ (hVR₀ b.2) hu).2.2

theorem pow_mem_weightedPower {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n d e : ℕ} {R : Subalgebra k K} {x : K} (hx : x ∈ coefficientPower E n d e R)
    (m : ℕ) : x ^ m ∈ coefficientPower E n (m * d) (m * e) R := by
  induction m with
  | zero => simpa using (one_mem_coeffPower (E := E) (n := n) (R := R))
  | succ m ih =>
    have h := mul_mem_coeffPower ih hx
    rwa [pow_succ, add_mul, add_mul, one_mul, one_mul]

section
variable (k)
variable (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L)

theorem spec_quotient_chartAlgebra_properties (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D) (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D)
    {V : Subalgebra k K} (hV : Desingularization.LogRegularModels.IsAffineChart V) (hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y) {S : ℕ → Set K}
    (hSs : ∀ c ≤ a₀ + b₀ + 1, S c ⊆ BirationalCobordism.sections V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c))
    (hS0 : ∀ c ≤ a₀ + b₀ + 1, ∀ x ∈ S c, x ≠ 0)
    (hES : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec V, ∀ c ≤ a₀ + b₀ + 1, interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R = _root_.Desingularization.LogRegularModels.spanIn R (S c))
    {d e : ℕ} (hd : 0 < d) {p} (hp : p ∈ weightedTuples S (a₀ + b₀ + 1) d e)
    (hver : ∀ (R : Subalgebra k K) (r : ℕ) (x : K), x ∈ coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) (r * d) (r * e) R →
      x ∈ _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ y : Fin r → K, (∀ i, y i ∈ coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e R) ∧
        f = ∏ i, y i})
    {R'' : Subalgebra k K} (hR'' : R'' ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero (chartAlgebra F.embedding F.gradingElement V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d (tupleMonomial F p)))) :
    Desingularization.LogRegularModels.IsAffineChart (F.degreeZero (chartAlgebra F.embedding F.gradingElement V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d (tupleMonomial F p))) ∧
    (∀ x : K, IsIntegral R'' x → x ∈ R'') ∧ ∃ R ∈ _root_.Desingularization.LogRegularModels.spec V, _root_.Desingularization.LogRegularModels.Dominates R'' R ∧
      F.degreeZero (chartAlgebra F.embedding F.gradingElement V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d (tupleMonomial F p)) ≤
        Desingularization.LogRegularModels.normalization (adjoinQuotients R (coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e R) (∏ l, p.2 l)) ∧
      adjoinQuotients R (coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e R) (∏ l, p.2 l) ≤ R'' := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hG := Desingularization.SemistableReduction.BirationalAlgebra.gradingProperties_of_subalgebraSpectrumProperties k hB
  have hPS := isProductOfSections_tupleMonomial F hSs hS0 hp
  obtain ⟨hAc, hAi, -⟩ := hD hH V hV hVY d e hd _ hPS
  have hVB := le_quotient_normalizedDegreeChart F V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d (tupleMonomial F p)
  have hBc := isChart_quotient F hG hAc hAi hV hVB
  have hBR := le_of_mem_spec hR''
  refine ⟨hBc, integrallyClosed_of_mem_spec_chart hBc hR'', ?_⟩
  have hl := (hB.spec_iff.1 hR'').1
  obtain ⟨R, ⟨hR, hdomR⟩, -⟩ := hB.centre hl (hVB.trans hBR)
  refine ⟨R, hR, hdomR, quotient_chartAlgebra_le_normalize_adjoinQuotients F hG hR (tupleMonomial_eq_of_mem F hp)
    (fun r x hx => hver R r x hx), ?_⟩
  show Algebra.adjoin k _ ≤ R''
  refine Algebra.adjoin_le (Set.union_subset (fun x hx => hdomR.1 hx) ?_)
  rintro _ ⟨f, hf, rfl⟩
  rw [weightedPower_eq_span_tupleProducts (hES R hR)] at hf
  refine div_mem_of_mem_span hdomR.1 ?_ hf
  rintro _ ⟨p', hp', rfl⟩
  exact hBR (prod_div_prod_mem_quotient_chartAlgebra F hSs hp hp')

private theorem isIntegral_of_isIntegral_of_le {A B : Subalgebra k K} (hAB : A ≤ B) (hB : ∀ y ∈ B, IsIntegral A y) {x : K}
    (hx : IsIntegral B x) : IsIntegral A x := by
  letI : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  haveI : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsIntegral A B := ⟨fun b => by
    have hb := hB b b.2
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom A B K) Subtype.val_injective).mp hb⟩
  exact isIntegral_trans x hx

theorem quotient_subset_quotient_mul (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D) (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D)
    {s : Set (Subalgebra k K)} {S : Subalgebra k K → ℕ → Set K}
    (hs : ∀ V ∈ s, Desingularization.LogRegularModels.IsAffineChart V ∧ _root_.Desingularization.LogRegularModels.spec V ⊆ Y) (hY : Y = ⋃ V ∈ s, _root_.Desingularization.LogRegularModels.spec V)
    (hSd : ∀ V ∈ s, ∀ c ≤ a₀ + b₀ + 1, (S V c).Finite ∧ S V c ⊆ BirationalCobordism.sections V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c) ∧
      (∀ x ∈ S V c, x ≠ 0) ∧ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec V, interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R = _root_.Desingularization.LogRegularModels.spanIn R (S V c))
    {d e m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hver : ∀ (R : Subalgebra k K) (r : ℕ) (x : K), x ∈ coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) (r * d) (r * e) R →
      x ∈ _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ y : Fin r → K, (∀ i, y i ∈ coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e R) ∧
        f = ∏ i, y i}) :
    weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e ⊆ weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) (m * d) (m * e) := by
  intro R'' hR''
  obtain ⟨R₁, hR₁, j, hj, hj0, A, rfl, hspec, hdom⟩ := hR''
  refine ⟨R₁, hR₁, j ^ m, pow_mem_weightedPower hj m, pow_ne_zero _ hj0, _, rfl, ?_, hdom⟩
  have hle : adjoinQuotients R₁ (coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) (m * d) (m * e) R₁) (j ^ m) ≤
      adjoinQuotients R₁ (coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e R₁) j := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Or.inl hx)) ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact div_pow_mem_adjoinQuotients m (hver R₁ m x hx)
  have hint : adjoinQuotients R₁ (coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e R₁) j ≤
      Desingularization.LogRegularModels.normalization (adjoinQuotients R₁ (coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) (m * d) (m * e) R₁) (j ^ m)) := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => le_normalize _ (Algebra.subset_adjoin (Or.inl hx))) ?_)
    rintro _ ⟨y, hy, rfl⟩
    refine Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.mpr (IsIntegral.of_pow hm ?_)
    rw [div_pow]
    exact Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.mp
      (le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨y ^ m, pow_mem_weightedPower hy m, rfl⟩)))
  have heq : Desingularization.LogRegularModels.normalization (adjoinQuotients R₁ (coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) (m * d) (m * e) R₁) (j ^ m)) =
      Desingularization.LogRegularModels.normalization (adjoinQuotients R₁ (coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e R₁) j) := by
    refine le_antisymm (Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.normalize_mono hle) ?_
    intro x hx
    refine Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.mpr ?_
    exact isIntegral_of_isIntegral_of_le k hle
      (fun y hy => Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.mp (hint hy)) (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.mp hx)
  exact heq ▸ hspec

end

end Desingularization.WeakFactorization.InvariantCharts
