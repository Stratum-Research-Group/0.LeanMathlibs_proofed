import Desingularization.WeakFactorization.ToricBasisUpdate.BoundaryMonomial
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricBasisUpdate
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u

private theorem frac_of_mem_localizationAt {k K : Type u} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
    {p : Ideal A} (hp : p.IsPrime) {x : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) :
    ∃ a b : A, b ∉ p ∧ x = (a : K) / (b : K) := by
  have hne : ∀ b : A, b ∉ p → (b : K) ≠ 0 := fun b hb h =>
    hb (by rw [show b = 0 from Subtype.ext (by simpa using h)]; exact p.zero_mem)
  have one_nmem : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one p).2 h)
  unfold _root_.Desingularization.LogRegularModels.localizationAt at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, one_nmem, by simp⟩
    · exact ⟨1, b, hb, by simp [one_div]⟩
  | algebraMap r => exact ⟨algebraMap k A r, 1, one_nmem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, hb, rfl⟩ := hx
    obtain ⟨c, d, hd, rfl⟩ := hy
    refine ⟨a * d + c * b, b * d, fun h => (hp.mem_or_mem h).elim hb hd, ?_⟩
    have hb0 := hne b hb
    have hd0 := hne d hd
    push_cast
    field_simp
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, hb, rfl⟩ := hx
    obtain ⟨c, d, hd, rfl⟩ := hy
    refine ⟨a * c, b * d, fun h => (hp.mem_or_mem h).elim hb hd, ?_⟩
    push_cast
    rw [div_mul_div_comm]

private theorem isLocalSubalgebra_of_mem_spec_aux {k K : Type u} [Field k] [Field K] [Algebra k K] {A R' : Subalgebra k K}
    (h : R' ∈ _root_.Desingularization.LogRegularModels.spec A) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' := by
  unfold _root_.Desingularization.LogRegularModels.spec at h
  obtain ⟨p, hp, rfl⟩ := h
  have hne : ∀ b : A, b ∉ p → (b : K) ≠ 0 := fun b hb h =>
    hb (by rw [show b = 0 from Subtype.ext (by simpa using h)]; exact p.zero_mem)
  have memA : ∀ c : A, (c : K) ∈ _root_.Desingularization.LogRegularModels.localizationAt A p := fun c => by
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Algebra.subset_adjoin (Or.inl c.2)
  have memInv : ∀ c : A, c ∉ p → ((c : K))⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A p := fun c hc => by
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Algebra.subset_adjoin (Or.inr ⟨c, hc, rfl⟩)
  unfold Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := frac_of_mem_localizationAt hp hx
  have hb0 := hne b hb
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  by_cases ha : a ∈ p
  · right
    have hba : b - a ∉ p := fun h => hb (by simpa using p.add_mem h ha)
    have hba0 := hne (b - a) hba
    have heq : 1 - (a : K) / (b : K) = ((b - a : A) : K) * ((b : K))⁻¹ := by
      push_cast
      field_simp
    rw [heq]
    refine ⟨Subalgebra.mul_mem _ (memA _) (memInv b hb), mul_ne_zero hba0 (inv_ne_zero hb0), ?_⟩
    rw [mul_inv, inv_inv, mul_comm]
    exact Subalgebra.mul_mem _ (memA b) (memInv _ hba)
  · left
    have ha0 := hne a ha
    rw [div_eq_mul_inv]
    refine ⟨Subalgebra.mul_mem _ (memA a) (memInv b hb), mul_ne_zero ha0 (inv_ne_zero hb0), ?_⟩
    rw [mul_inv, inv_inv, mul_comm]
    exact Subalgebra.mul_mem _ (memA b) (memInv a ha)

theorem blowup_step_properties {k K : Type u} [Field k] [Field K] [Algebra k K] {X : ToricChart k K} {N : ℕ} {sg : ℤ}
    {R : Subalgebra k K} {D C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D) (Tc : Finset (BasisIndex T.toToricBasis))
    (hOK : GoodChart X) (hC : CoordinatesWithCenter T.toToricBasis Tc C R) (hK : KeyCondition T.toToricBasis Tc) {R' : Subalgebra k K}
    (hR' : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup {R} C) :
    _root_.Desingularization.LogRegularModels.Dominates R' R ∧ ∃ t0 ∈ Tc, (∀ x ∈ C R, x / generator T t0 ∈ R') ∧ ∀ (ht0 : t0 ∈ Tc),
      R' ∈ _root_.Desingularization.LogRegularModels.spec (X.adjoinMonomials (updatedBasis T.toToricBasis Tc t0 (RefinedMonomialIsUnit T.toToricBasis Tc t0 R') ht0).toricBasis.exponentSet) := by
  unfold _root_.Desingularization.LogRegularModels.normalizedBlowup at hR'
  obtain ⟨R0, hR0, j, hj, hj0, A, hAeq, hA, hdom⟩ := hR'
  have hR0' : R0 = R := hR0
  subst R0
  subst hAeq
  have hl := isLocalSubalgebra_of_mem_spec_aux hA
  have hAR' : Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' C R)) ≤ R' := by
    have h := hA
    unfold _root_.Desingularization.LogRegularModels.spec at h
    obtain ⟨p, _, hp⟩ := h
    rw [hp]
    intro y hy
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Algebra.subset_adjoin (Or.inl hy)
  have hdivj : ∀ x ∈ C R, x / j ∈ R' := fun x hx =>
    hAR' (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)))
  obtain ⟨t0, ht0, hu0⟩ := exists_center_index_isUnitIn_div T Tc R' hC hdom hl hj hj0 hdivj
  exact ⟨hdom, t0, ht0, div_generator_mem_of_isUnitIn T R' hj0 hdivj hu0,
    fun ht0' => mem_refinedChart_of_mem_blowup T Tc R' hOK hC hK hdom hj hj0 hA ht0' hu0 hdivj⟩

noncomputable def toricAfterBlowup {k K : Type u} [Field k] [Field K] [Algebra k K] {X : ToricChart k K} {N : ℕ} {sg : ℤ}
    {R : Subalgebra k K} {D C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D) (Tc : Finset (BasisIndex T.toToricBasis))
    (hOK : GoodChart X) (hD : D R ⊆ R) (hC : CoordinatesWithCenter T.toToricBasis Tc C R) (hK : KeyCondition T.toToricBasis Tc)
    (R' : Subalgebra k K) (hdom : _root_.Desingularization.LogRegularModels.Dominates R' R) (t0 : BasisIndex T.toToricBasis) (ht0 : t0 ∈ Tc)
    (hdg : ∀ x ∈ C R, x / generator T t0 ∈ R')
    (hloc : R' ∈ _root_.Desingularization.LogRegularModels.spec (X.adjoinMonomials (updatedBasis T.toToricBasis Tc t0 (RefinedMonomialIsUnit T.toToricBasis Tc t0 R') ht0).toricBasis.exponentSet)) :
    ToricChartData X N sg R' (_root_.Desingularization.LogRegularModels.pullback {R} (Desingularization.SemistableReduction.BallPresentations.mulIdeal D C)) :=
  refinedToricChart T Tc t0 (RefinedMonomialIsUnit T.toToricBasis Tc t0 R') ht0 (kind_ne_two_of_coordinates T Tc hC) hK R' _ hdom.1 hloc
    (fun t ht => (newMonomial_classification T Tc R' hOK hC hdom ht0 hdg t).1 ht) (radical_pullback_eq_radical_boundaryMonomial T Tc R' hOK hD hC hdom ht0 hdg)

theorem toricAfterBlowup_unitIndices {k K : Type u} [Field k] [Field K] [Algebra k K] {X : ToricChart k K} {N : ℕ} {sg : ℤ}
    {R : Subalgebra k K} {D C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D) (Tc : Finset (BasisIndex T.toToricBasis))
    (hOK : GoodChart X) (hD : D R ⊆ R) (hC : CoordinatesWithCenter T.toToricBasis Tc C R) (hK : KeyCondition T.toToricBasis Tc)
    (R' : Subalgebra k K) (hdom : _root_.Desingularization.LogRegularModels.Dominates R' R) (t0 : BasisIndex T.toToricBasis) (ht0 : t0 ∈ Tc)
    (hdg : ∀ x ∈ C R, x / generator T t0 ∈ R')
    (hloc : R' ∈ _root_.Desingularization.LogRegularModels.spec (X.adjoinMonomials (updatedBasis T.toToricBasis Tc t0 (RefinedMonomialIsUnit T.toToricBasis Tc t0 R') ht0).toricBasis.exponentSet)) :
    (toricAfterBlowup T Tc hOK hD hC hK R' hdom t0 ht0 hdg hloc).UnitIndex ⊆ T.UnitIndex := by
  exact KindedBasis.toricBasis_unitIndices_subset _

theorem toricAfterBlowup_kappa {k K : Type u} [Field k] [Field K] [Algebra k K] {X : ToricChart k K} {N : ℕ} {sg : ℤ}
    {R : Subalgebra k K} {D C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D) (Tc : Finset (BasisIndex T.toToricBasis))
    (hOK : GoodChart X) (hD : D R ⊆ R) (hC : CoordinatesWithCenter T.toToricBasis Tc C R) (hK : KeyCondition T.toToricBasis Tc)
    (R' : Subalgebra k K) (hdom : _root_.Desingularization.LogRegularModels.Dominates R' R) (t0 : BasisIndex T.toToricBasis) (ht0 : t0 ∈ Tc)
    (hdg : ∀ x ∈ C R, x / generator T t0 ∈ R')
    (hloc : R' ∈ _root_.Desingularization.LogRegularModels.spec (X.adjoinMonomials (updatedBasis T.toToricBasis Tc t0 (RefinedMonomialIsUnit T.toToricBasis Tc t0 R') ht0).toricBasis.exponentSet)) :
    (toricAfterBlowup T Tc hOK hD hC hK R' hdom t0 ht0 hdg hloc).weightMap = T.weightMap := rfl

end Desingularization.WeakFactorization.ToricBasisUpdate

namespace Desingularization.WeakFactorization.TorusChart

universe u

theorem invariant_step (k : Type u) [Field k] [PerfectField k] : Desingularization.WeakFactorization.ToricTowers.InvariantStep' k := by
  intro K _ _ X N sg R D C T Tc hOK hD hC hK R' hR'
  obtain ⟨hdom, t0, ht0, hdg, hloc⟩ := Desingularization.WeakFactorization.ToricBasisUpdate.blowup_step_properties T Tc hOK hC hK hR'
  exact ⟨Desingularization.WeakFactorization.ToricBasisUpdate.toricAfterBlowup T Tc hOK hD hC hK R' hdom t0 ht0 hdg (hloc ht0),
    Desingularization.WeakFactorization.ToricBasisUpdate.toricAfterBlowup_unitIndices T Tc hOK hD hC hK R' hdom t0 ht0 hdg (hloc ht0)⟩

end Desingularization.WeakFactorization.TorusChart
