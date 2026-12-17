import Desingularization.WeakFactorization.InvariantCharts.IntegralClosureOfChartQuotients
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

theorem mem_span_of_le {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} {x : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R S) :
    x ∈ _root_.Desingularization.LogRegularModels.spanIn R' S := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx ⊢
  rw [SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    have hr : r • y = (⟨(r : K), h r.2⟩ : R') • y := rfl
    rw [hr]
    exact Submodule.smul_mem _ _ hy

theorem mem_span_singleton_iff_div_mem {R : Subalgebra k K} {t x : K} (ht : t ≠ 0) : x ∈ _root_.Desingularization.LogRegularModels.spanIn R {t} ↔ x / t ∈ R := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    have ha : a • t = (a : K) * t := rfl
    rw [ha, mul_div_assoc, div_self ht, mul_one]
    exact a.2
  · intro hx
    refine ⟨⟨x / t, hx⟩, ?_⟩
    show x / t * t = x
    rw [div_mul_cancel₀ x ht]

section
variable (k)
variable (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L)

theorem quotient_subset_iUnion_spec_chartFamily (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D) (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D)
    {s : Set (Subalgebra k K)} {S : Subalgebra k K → ℕ → Set K}
    (hs : ∀ V ∈ s, Desingularization.LogRegularModels.IsAffineChart V ∧ _root_.Desingularization.LogRegularModels.spec V ⊆ Y) (hY : Y = ⋃ V ∈ s, _root_.Desingularization.LogRegularModels.spec V)
    (hSd : ∀ V ∈ s, ∀ c ≤ a₀ + b₀ + 1, (S V c).Finite ∧ S V c ⊆ BirationalCobordism.sections V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c) ∧
      (∀ x ∈ S V c, x ≠ 0) ∧ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec V, interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R = _root_.Desingularization.LogRegularModels.spanIn R (S V c))
    {d e : ℕ} (hd : 0 < d)
    (hver : ∀ (R : Subalgebra k K) (r : ℕ) (x : K), x ∈ coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) (r * d) (r * e) R →
      x ∈ _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ y : Fin r → K, (∀ i, y i ∈ coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e R) ∧
        f = ∏ i, y i}) :
    weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e ⊆ ⋃ A ∈ chartFamilyOfCover k F a₀ b₀ J0 Jinf s S d e, _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) := by
  classical
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hG := Desingularization.SemistableReduction.BirationalAlgebra.gradingProperties_of_subalgebraSpectrumProperties k hB
  intro R hR
  have hRint : ∀ x : K, IsIntegral R x → x ∈ R :=
    Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.normalizedBlowupIntegrallyClosed (k := k) K Y _ R hR
  have hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := isLocal_of_mem_normalizedBlowup hR
  unfold weightedQuotient _root_.Desingularization.LogRegularModels.normalizedBlowup at hR
  obtain ⟨R₀, hR₀Y, j, hjJ, hj0, A', hA', hRA', hdom⟩ := hR
  subst hA'
  have hR₀ : R₀ ∈ ⋃ V ∈ s, _root_.Desingularization.LogRegularModels.spec V := hY ▸ hR₀Y
  simp only [Set.mem_iUnion] at hR₀
  obtain ⟨V, hVs, hR₀V⟩ := hR₀
  obtain ⟨hVc, hVY⟩ := hs V hVs
  have hSs : ∀ c ≤ a₀ + b₀ + 1, S V c ⊆ BirationalCobordism.sections V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c) :=
    fun c hc => (hSd V hVs c hc).2.1
  have hS0 : ∀ c ≤ a₀ + b₀ + 1, ∀ x ∈ S V c, x ≠ 0 := fun c hc => (hSd V hVs c hc).2.2.1
  have hES : ∀ c ≤ a₀ + b₀ + 1, interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R₀ = _root_.Desingularization.LogRegularModels.spanIn R₀ (S V c) :=
    fun c hc => (hSd V hVs c hc).2.2.2 R₀ hR₀V
  have hJspan := weightedPower_eq_span_tupleProducts (d := d) (e := e) hES
  have hR₀R : R₀ ≤ R := hdom.1
  have hA'R : _root_.Desingularization.LogRegularModels.normalization
      (Algebra.adjoin k ((R₀ : Set K) ∪ (fun f => f / j) '' coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e R₀)) ≤ R :=
    le_of_mem_spec hRA'
  have hdivj : ∀ f ∈ coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e R₀, f / j ∈ R :=
    fun f hf => hA'R (le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hTJ : ∀ t' ∈ (fun p : (Fin d → ℕ) × (Fin d → K) => ∏ l, p.2 l) '' weightedTuples (S V) (a₀ + b₀ + 1) d e,
      t' ∈ coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e R₀ := by
    rintro _ ⟨p, hp, rfl⟩
    exact (prod_mem_sections_weightedPower hSs hp).2 R₀ hR₀V
  have hspan : _root_.Desingularization.LogRegularModels.spanIn R ((fun p : (Fin d → ℕ) × (Fin d → K) => ∏ l, p.2 l) '' weightedTuples (S V) (a₀ + b₀ + 1) d e) =
      _root_.Desingularization.LogRegularModels.spanIn R {j} := by
    unfold _root_.Desingularization.LogRegularModels.spanIn
    congr 1
    apply le_antisymm
    · exact Submodule.span_le.2 fun t' ht' => (mem_span_singleton_iff_div_mem hj0).2 (hdivj _ (hTJ t' ht'))
    · refine Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_)
      have hj' := hjJ
      rw [hJspan] at hj'
      exact mem_span_of_le hR₀R hj'
  obtain ⟨_, ⟨p, hp, rfl⟩, ht0, hspan'⟩ := hB.gen_of_princ hloc hj0 hspan
  have hjt := hspan.symm.trans hspan'
  have hj_t : j / ∏ l, p.2 l ∈ R := by
    refine (mem_span_singleton_iff_div_mem ht0).1 ?_
    rw [← hjt]
    exact Submodule.subset_span rfl
  have ht_j : (∏ l, p.2 l) / j ∈ R := by
    refine (mem_span_singleton_iff_div_mem hj0).1 ?_
    rw [hjt]
    exact Submodule.subset_span rfl
  have hkey : ∀ a b c : K, b ≠ 0 → c ≠ 0 → a / b * (b / c) = a / c := fun a b c hb hc => by
    field_simp
  have hP := isProductOfSections_tupleMonomial F hSs hS0 hp
  obtain ⟨hAc, hAinv, -⟩ := hD hH V hVc hVY d e hd _ hP
  have hVB := le_quotient_normalizedDegreeChart F V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d (tupleMonomial F p)
  have hBc := isChart_quotient F hG hAc hAinv hVc hVB
  have hBR : F.degreeZero (chartAlgebra F.embedding F.gradingElement V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d (tupleMonomial F p)) ≤ R := by
    refine (quotient_chartAlgebra_le_normalize_adjoinQuotients F hG hR₀V (tupleMonomial_eq_of_mem F hp) (fun r x hx => hver R₀ r x hx)).trans
      (normalize_le_of_integrallyClosed hRint ?_)
    unfold adjoinQuotients
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hR₀R hx) ?_)
    rintro _ ⟨f, hf, rfl⟩
    show f / ∏ l, p.2 l ∈ R
    rw [← hkey f j _ hj0 ht0]
    exact R.mul_mem (hdivj f hf) hj_t
  obtain ⟨R₁, ⟨hR₁B, hdom₁⟩, -⟩ := hB.centre hloc hBR
  have hBR₁ := le_of_mem_spec hR₁B
  have hR₁int := integrallyClosed_of_mem_spec_chart hBc hR₁B
  have hunit : ∀ b ∈ R₁, _root_.Desingularization.LogRegularModels.IsUnitIn R b → b⁻¹ ∈ R₁ := by
    intro b hb hu
    by_contra hn
    have hnu : b ∈ _root_.Desingularization.LogRegularModels.nonUnits R₁ := ⟨hb, fun h => hn h.2.2⟩
    exact (hdom₁.2 hnu).2 hu
  have hR₀R₁ : R₀ ≤ R₁ := by
    intro x hx
    obtain ⟨-, hloc₀⟩ := hB.spec_iff.1 hR₀V
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc₀.2 x hx
    have hbR : _root_.Desingularization.LogRegularModels.IsUnitIn R b := ⟨hR₀R hbu.1, hbu.2.1, hR₀R hbu.2.2⟩
    rw [div_eq_mul_inv]
    exact R₁.mul_mem (hBR₁ (hVB ha)) (hunit b (hBR₁ (hVB hb)) hbR)
  have hft : ∀ f ∈ coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e R₀, f / ∏ l, p.2 l ∈ R₁ := by
    intro f hf
    rw [hJspan] at hf
    refine div_mem_of_mem_span hR₀R₁ ?_ hf
    rintro _ ⟨p', hp', rfl⟩
    exact hBR₁ (prod_div_prod_mem_quotient_chartAlgebra F hSs hp hp')
  have htj : (∏ l, p.2 l) / j ∈ R₁ := by
    have h2 := hunit _ (hft j hjJ) ⟨hj_t, div_ne_zero hj0 ht0, by rw [inv_div]; exact ht_j⟩
    rwa [inv_div] at h2
  have hA'R₁ : _root_.Desingularization.LogRegularModels.normalization
      (Algebra.adjoin k ((R₀ : Set K) ∪ (fun f => f / j) '' coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e R₀)) ≤ R₁ := by
    refine normalize_le_of_integrallyClosed hR₁int (Algebra.adjoin_le (Set.union_subset (fun x hx => hR₀R₁ hx) ?_))
    rintro _ ⟨f, hf, rfl⟩
    show f / j ∈ R₁
    rw [← hkey f _ j ht0 hj0]
    exact R₁.mul_mem (hft f hf) htj
  have hRR₁ := hB.mid hRA' hA'R₁ hdom₁.1
  have hRB := hB.trans hR₁B hRR₁
  simp only [Set.mem_iUnion]
  exact ⟨_, ⟨V, hVs, p, hp, rfl⟩, hRB⟩

theorem chartFamilyOfCover_finite {s : Set (Subalgebra k K)} {S : Subalgebra k K → ℕ → Set K} (hsf : s.Finite)
    (hSf : ∀ V ∈ s, ∀ c ≤ a₀ + b₀ + 1, (S V c).Finite) (d e : ℕ) : (chartFamilyOfCover k F a₀ b₀ J0 Jinf s S d e).Finite := by
  refine (hsf.biUnion fun V hV => ((weightedTuples_finite (d := d) (e := e) (hSf V hV)).image
    fun p => chartAlgebra F.embedding F.gradingElement V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d (tupleMonomial F p))).subset ?_
  rintro A ⟨V, hV, p, hp, rfl⟩
  exact Set.mem_biUnion hV ⟨p, hp, rfl⟩

theorem slicesCoveredByCharts_of_basicOpenChart (hE : BlowupWeightsNonempty k F Y I a₀ b₀ J0 Jinf D) (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D) :
    SlicesCoveredByCharts k F Y I a₀ b₀ J0 Jinf D := by
  intro hH a ha0 ha
  obtain ⟨s, S, hsf, hs, hY, hSd⟩ := exists_finite_chart_cover_with_generators hH
  obtain ⟨d₁, hd₁, hv⟩ := mem_spanIn_products_of_coeffPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) a
  refine ⟨(a₀ + b₀ + 1).factorial * a.den * d₁, by positivity, fun d e hdd hd hea => ?_⟩
  have hver : ∀ (R : Subalgebra k K) (r : ℕ) (x : K), x ∈ coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) (r * d) (r * e) R →
      x ∈ _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ y : Fin r → K, (∀ i, y i ∈ coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e R) ∧
        f = ∏ i, y i} :=
    fun R r x hx => hv d e ((Dvd.intro_left _ rfl).trans hdd) hea r R x hx
  have hdiv : (a₀ + b₀ + 1).factorial * a.den ∣ d := (Dvd.intro d₁ rfl).trans hdd
  refine ⟨chartFamilyOfCover k F a₀ b₀ J0 Jinf s S d e,
    chartFamilyOfCover_finite k F a₀ b₀ J0 Jinf hsf (fun V hV c hc => (hSd V hV c hc).1) d e, ?_, ?_, ?_⟩
  · rintro A ⟨V, hV, p, hp, rfl⟩
    exact ⟨V, (hs V hV).1, (hs V hV).2, _,
      isProductOfSections_tupleMonomial F (fun c hc => (hSd V hV c hc).2.1) (fun c hc => (hSd V hV c hc).2.2.1) hp, rfl⟩
  · refine Set.Subset.antisymm (slice_subset_iUnion_chartFamily k F Y I a₀ b₀ J0 Jinf D hD hH hs hY hSd hd hdiv hea) ?_
    intro R hR
    simp only [Set.mem_iUnion] at hR
    obtain ⟨A, ⟨V, hV, p, hp, rfl⟩, hRA⟩ := hR
    exact spec_chartAlgebra_subset_slice k F Y I a₀ b₀ J0 Jinf D hE hD hH (hs V hV).1 (hs V hV).2 hd
      (isProductOfSections_tupleMonomial F (fun c hc => (hSd V hV c hc).2.1) (fun c hc => (hSd V hV c hc).2.2.1) hp) hea hRA
  · refine Set.Subset.antisymm (quotient_subset_iUnion_spec_chartFamily k F Y I a₀ b₀ J0 Jinf D hD hH hs hY hSd hd hver) ?_
    intro R hR
    simp only [Set.mem_iUnion] at hR
    obtain ⟨A, ⟨V, hV, p, hp, rfl⟩, hRA⟩ := hR
    exact spec_quotient_chartAlgebra_subset_quotient k F Y I a₀ b₀ J0 Jinf D hD hH (hs V hV).1 (hs V hV).2
      (fun c hc => (hSd V hV c hc).2.1) (fun c hc => (hSd V hV c hc).2.2.1) (fun R' hR' c hc => (hSd V hV c hc).2.2.2 R' hR') hd hp hver hRA

end

end Desingularization.WeakFactorization.InvariantCharts
