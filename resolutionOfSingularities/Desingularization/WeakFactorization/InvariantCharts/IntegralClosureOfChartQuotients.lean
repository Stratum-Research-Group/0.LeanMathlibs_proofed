import Desingularization.WeakFactorization.InvariantCharts.ChartFamilies
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.InvariantCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem isUnitIn_of_dominates {R' R₀ : Subalgebra k K} (hd : _root_.Desingularization.LogRegularModels.Dominates R' R₀) {x : K} (hx : x ∈ R₀) (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R' x) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R₀ x := by
  by_contra h
  have hn : x ∈ _root_.Desingularization.LogRegularModels.nonUnits R₀ := ⟨hx, h⟩
  exact (hd.2 hn).2 hu

theorem div_mem_of_mem_span {R X : Subalgebra k K} (hRX : R ≤ X) {T : Set K} {t : K} (hT : ∀ t' ∈ T, t' / t ∈ X)
    {f : K} (hf : f ∈ _root_.Desingularization.LogRegularModels.spanIn R T) : f / t ∈ X := by
  have hf' : f ∈ Submodule.span R T := hf
  clear hf
  induction hf' using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_div]; exact X.add_mem hx hy
  | smul r x _ hx =>
    rw [Algebra.smul_def, mul_div_assoc]
    exact X.mul_mem (hRX r.2) hx

theorem normalize_le_of_integrallyClosed {A X : Subalgebra k K} (hX : ∀ x : K, IsIntegral X x → x ∈ X) (h : A ≤ X) :
    Desingularization.LogRegularModels.normalization A ≤ X := by
  intro x hx
  rw [SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff] at hx
  apply hX
  obtain ⟨q, hq, hev⟩ := hx
  refine ⟨q.map (Subalgebra.inclusion h).toRingHom, hq.map _, ?_⟩
  have hcomp : (algebraMap X K).comp (Subalgebra.inclusion h).toRingHom = algebraMap A K := by
    ext; rfl
  rw [Polynomial.eval₂_map, hcomp]
  exact hev

theorem integrallyClosed_of_mem_spec_chart {B R : Subalgebra k K} (hB : Desingularization.LogRegularModels.IsAffineChart B) (hR : R ∈ _root_.Desingularization.LogRegularModels.spec B) :
    ∀ x : K, IsIntegral R x → x ∈ R := by
  obtain ⟨p, hp, rfl⟩ := hR
  exact SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_of_isIntegral hp hB.2.2

section
variable (F : GradedExtension k K L)

theorem prod_mem_sections_weightedPower {V : Subalgebra k K} {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {S : ℕ → Set K} {n d e : ℕ}
    (hSs : ∀ c ≤ n, S c ⊆ BirationalCobordism.sections V (E c)) {p} (hp : p ∈ weightedTuples S n d e) :
    ∏ l, p.2 l ∈ BirationalCobordism.sections V (coefficientPower E n d e) := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨V.prod_mem (fun l _ => (hSs _ (h1 l) (h3 l)).1), fun R hR => ?_⟩
  exact Submodule.subset_span ⟨p.1, h1, h2, p.2, fun l => (hSs _ (h1 l) (h3 l)).2 R hR, rfl⟩

theorem prod_ne_zero_of_mem_weightedTuples {S : ℕ → Set K} {n d e : ℕ} (hS0 : ∀ c ≤ n, ∀ x ∈ S c, x ≠ 0) {p} (hp : p ∈ weightedTuples S n d e) :
    ∏ l, p.2 l ≠ 0 := by
  obtain ⟨h1, -, h3⟩ := hp
  exact Finset.prod_ne_zero_iff.mpr (fun l _ => hS0 _ (h1 l) _ (h3 l))

theorem tupleMonomial_eq_of_mem {S : ℕ → Set K} {n d e : ℕ} {p} (hp : p ∈ weightedTuples S n d e) :
    tupleMonomial F p = F.embedding (∏ l, p.2 l) * F.gradingElement ^ e := by
  obtain ⟨-, h2, -⟩ := hp
  rw [tupleMonomial_eq, h2]

theorem prod_div_prod_mem_quotient_chartAlgebra {V : Subalgebra k K} {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {S : ℕ → Set K} {n d e : ℕ}
    (hSs : ∀ c ≤ n, S c ⊆ BirationalCobordism.sections V (E c)) {p p'} (hp : p ∈ weightedTuples S n d e) (hp' : p' ∈ weightedTuples S n d e) :
    (∏ l, p'.2 l) / (∏ l, p.2 l) ∈ F.degreeZero (chartAlgebra F.embedding F.gradingElement V E n d (tupleMonomial F p)) := by
  have hle : e ≤ n * d := by
    obtain ⟨h1, h2, -⟩ := hp'
    rw [← h2]
    calc ∑ l, p'.1 l ≤ ∑ _l : Fin d, n := Finset.sum_le_sum (fun l _ => h1 l)
      _ = n * d := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hz : F.gradingElement ^ e ≠ 0 := pow_ne_zero _ (parameter_ne_zero F)
  have key : F.embedding ((∏ l, p'.2 l) / (∏ l, p.2 l)) = tupleMonomial F p' / tupleMonomial F p := by
    rw [tupleMonomial_eq_of_mem F hp, tupleMonomial_eq_of_mem F hp', map_div₀, mul_div_mul_right _ _ hz]
  change F.embedding ((∏ l, p'.2 l) / (∏ l, p.2 l)) ∈ chartAlgebra F.embedding F.gradingElement V E n d (tupleMonomial F p)
  rw [key]
  unfold chartAlgebra
  have hmem : tupleMonomial F p' ∈ homogeneousSections F.embedding F.gradingElement V E n d :=
    ⟨e, hle, ∏ l, p'.2 l, prod_mem_sections_weightedPower hSs hp', tupleMonomial_eq_of_mem F hp'⟩
  exact le_normalize _ (Algebra.subset_adjoin (Set.mem_union_right _ ⟨_, hmem, rfl⟩))

end

section
variable (k)
variable (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L)

theorem spec_quotient_chartAlgebra_subset_quotient (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D) (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D)
    {V : Subalgebra k K} (hV : Desingularization.LogRegularModels.IsAffineChart V) (hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y) {S : ℕ → Set K}
    (hSs : ∀ c ≤ a₀ + b₀ + 1, S c ⊆ BirationalCobordism.sections V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c))
    (hS0 : ∀ c ≤ a₀ + b₀ + 1, ∀ x ∈ S c, x ≠ 0)
    (hES : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec V, ∀ c ≤ a₀ + b₀ + 1, interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R = _root_.Desingularization.LogRegularModels.spanIn R (S c))
    {d e : ℕ} (hd : 0 < d) {p} (hp : p ∈ weightedTuples S (a₀ + b₀ + 1) d e)
    (hver : ∀ (R : Subalgebra k K) (r : ℕ) (x : K), x ∈ coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) (r * d) (r * e) R →
      x ∈ _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ y : Fin r → K, (∀ i, y i ∈ coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e R) ∧
        f = ∏ i, y i}) :
    _root_.Desingularization.LogRegularModels.spec (F.degreeZero (chartAlgebra F.embedding F.gradingElement V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d (tupleMonomial F p))) ⊆
      weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e := by
  intro R' hR'
  have SSP := SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have GP := SemistableReduction.BirationalAlgebra.gradingProperties_of_subalgebraSpectrumProperties k SSP
  obtain ⟨hAff, hInv, -⟩ := hD hH V hV hVY d e hd (tupleMonomial F p) (isProductOfSections_tupleMonomial F hSs hS0 hp)
  have hVQ : V ≤ F.degreeZero (chartAlgebra F.embedding F.gradingElement V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d (tupleMonomial F p)) := by
    intro v hv
    change F.embedding v ∈ chartAlgebra F.embedding F.gradingElement V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d (tupleMonomial F p)
    unfold chartAlgebra
    exact le_normalize _ (Algebra.subset_adjoin (Set.mem_union_left _ ⟨v, hv, rfl⟩))
  have hQaff := isChart_quotient F GP hAff hInv hV hVQ
  have hR'loc := (SSP.spec_iff.mp hR').1
  have hQR' := le_of_mem_spec hR'
  obtain ⟨R, ⟨hRV, hdom⟩, -⟩ := SSP.centre hR'loc (hVQ.trans hQR')
  have ht : (∏ l, p.2 l) ∈ coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e R :=
    (prod_mem_sections_weightedPower hSs hp).2 R hRV
  have ht0 := prod_ne_zero_of_mem_weightedTuples hS0 hp
  unfold weightedQuotient _root_.Desingularization.LogRegularModels.normalizedBlowup
  refine ⟨R, hVY hRV, ∏ l, p.2 l, ht, ht0, _, rfl, ?_, hdom⟩
  refine SSP.mid hR' (quotient_chartAlgebra_le_normalize_adjoinQuotients F GP hRV (tupleMonomial_eq_of_mem F hp)
    (fun r x hx => hver R r x hx)) ?_
  apply normalize_le_of_integrallyClosed (integrallyClosed_of_mem_spec_chart hQaff hR')
  apply Algebra.adjoin_le
  rintro x (hx | ⟨f, hf, rfl⟩)
  · exact hdom.1 hx
  · rw [weightedPower_eq_span_tupleProducts (hES R hRV)] at hf
    refine div_mem_of_mem_span hdom.1 ?_ hf
    rintro _ ⟨p', hp', rfl⟩
    exact hQR' (prod_div_prod_mem_quotient_chartAlgebra F hSs hp hp')

end

end Desingularization.WeakFactorization.InvariantCharts
