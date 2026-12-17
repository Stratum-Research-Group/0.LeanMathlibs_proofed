import Desingularization.WeakFactorization.ToricBasisUpdate.MonomialClassification
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricBasisUpdate
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D)
  (Tc : Finset (BasisIndex T.toToricBasis)) (R' : Subalgebra k K) {t0 : BasisIndex T.toToricBasis}

noncomputable abbrev boundaryMonomial (ht0 : t0 ∈ Tc) : K :=
  ∏ t ∈ Finset.univ.filter (fun t => updatedKind T.toToricBasis Tc t0 (RefinedMonomialIsUnit T.toToricBasis Tc t0 R') t = 0),
    X.monomial (updatedVector T.toToricBasis Tc t0 t)

private theorem bm_le_of_mem_spec {A S : Subalgebra k K} (hS : S ∈ _root_.Desingularization.LogRegularModels.spec A) : A ≤ S := by
  obtain ⟨p, -, rfl⟩ := hS
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

private theorem bm_spec_le {A R S : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec A) (hAS : A ≤ S)
    (hu : ∀ a ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn R a → _root_.Desingularization.LogRegularModels.IsUnitIn S a) : R ≤ S := by
  obtain ⟨p, hp, rfl⟩ := hR
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  refine Algebra.adjoin_le (Set.union_subset (fun x hx => hAS hx) ?_)
  rintro _ ⟨b, hb, rfl⟩
  have hb0 : (b : K) ≠ 0 := by
    intro h
    exact hb (by rw [show b = 0 from Subtype.ext h]; exact p.zero_mem)
  have hunit : _root_.Desingularization.LogRegularModels.IsUnitIn
      (Algebra.adjoin k (↑A ∪ {x | ∃ b ∉ p, x = (↑b)⁻¹})) (b : K) :=
    ⟨Algebra.subset_adjoin (Or.inl b.2), hb0, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩
  exact (hu b b.2 hunit).2.2

set_option maxHeartbeats 1000000 in
theorem mem_refinedChart_of_mem_blowup (hOK : GoodChart X) (hC : CoordinatesWithCenter T.toToricBasis Tc C R) (hK : KeyCondition T.toToricBasis Tc) (hdom : _root_.Desingularization.LogRegularModels.Dominates R' R)
    {j : K} (hj : j ∈ C R) (hj0 : j ≠ 0)
    (hA : R' ∈ _root_.Desingularization.LogRegularModels.spec (_root_.Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' C R))))
    (ht0 : t0 ∈ Tc) (hu0 : _root_.Desingularization.LogRegularModels.IsUnitIn R' (generator T t0 / j)) (hdivj : ∀ x ∈ C R, x / j ∈ R') :
    R' ∈ _root_.Desingularization.LogRegularModels.spec (X.adjoinMonomials (updatedBasis T.toToricBasis Tc t0 (RefinedMonomialIsUnit T.toToricBasis Tc t0 R') ht0).toricBasis.exponentSet) := by
  have hsp := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hdg := div_generator_mem_of_isUnitIn T R' hj0 hdivj hu0
  have hAR' := toricAlgebra_le_of_dominates T Tc R' hOK hC hdom ht0 hdg
  have hlocR' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' := (hsp.spec_iff.1 hA).1
  obtain ⟨R'', ⟨hR''spec, hdom''⟩, -⟩ := hsp.centre hlocR' hAR'
  have hAR'' := bm_le_of_mem_spec hR''spec
  
  have hunit : ∀ x ∈ R'', _root_.Desingularization.LogRegularModels.IsUnitIn R' x →
      _root_.Desingularization.LogRegularModels.IsUnitIn R'' x := by
    intro x hx hu
    by_contra hn
    exact (hdom''.2 ⟨hx, hn⟩).2 hu
  have hunitR' : ∀ x ∈ R', x ≠ 0 → x⁻¹ ∈ R' → _root_.Desingularization.LogRegularModels.IsUnitIn R' x :=
    fun x h1 h2 h3 => ⟨h1, h2, h3⟩
  have hmA : ∀ t, X.monomial (updatedVector T.toToricBasis Tc t0 t) ∈ R'' := fun t =>
    hAR'' (monomial_newVector_mem_toricAlgebra T Tc ht0 _ t)
  
  have hold : X.adjoinMonomials T.exponentSet ≤
      X.adjoinMonomials (updatedBasis T.toToricBasis Tc t0 (RefinedMonomialIsUnit T.toToricBasis Tc t0 R') ht0).toricBasis.exponentSet := by
    unfold ToricChart.adjoinMonomials
    exact Algebra.adjoin_mono (Set.union_subset_union_right _
      (Set.image_mono (cone_subset_refinedCone T Tc hC ht0 _)))
  have hRR'' : R ≤ R'' := by
    refine bm_spec_le T.localized (hold.trans hAR'') fun a ha hu => ?_
    exact hunit a (hAR'' (hold ha)) (hunitR' a (hdom.1 hu.1) hu.2.1 (hdom.1 hu.2.2))
  
  have hg0ne : generator T t0 ≠ 0 := monomial_ne_zero X _
  have hQ : ∀ x ∈ C R, x / generator T t0 ∈ R'' := by
    refine center_induction T Tc hC (Q := fun x => x / generator T t0 ∈ R'') ?_ ?_ ?_ ?_
    · intro t ht
      by_cases h : t = t0
      · subst h
        rw [div_self hg0ne]
        exact one_mem _
      · show generator T t / generator T t0 ∈ R''
        have : generator T t / generator T t0 = X.monomial (updatedVector T.toToricBasis Tc t0 t) := by
          rw [updatedVector_of_mem T.toToricBasis Tc t0 ht h, monomial_sub]
        rw [this]
        exact hmA t
    · show (0 : K) / generator T t0 ∈ R''
      rw [zero_div]
      exact zero_mem _
    · intro x y hx hy
      show (x + y) / generator T t0 ∈ R''
      rw [add_div]
      exact add_mem hx hy
    · intro r hr x hx
      show r * x / generator T t0 ∈ R''
      rw [mul_div_assoc]
      exact mul_mem (hRR'' hr) hx
  have hg0j : generator T t0 / j ∈ R'' := by
    have hjg : j / generator T t0 ∈ R'' := hQ j hj
    have hu : _root_.Desingularization.LogRegularModels.IsUnitIn R' (j / generator T t0) := by
      refine ⟨?_, div_ne_zero hj0 hg0ne, ?_⟩
      · rw [← inv_div]
        exact hu0.2.2
      · rw [inv_div]
        exact hu0.1
    have := (hunit _ hjg hu).2.2
    rwa [inv_div] at this
  have hBR'' : Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' C R) ≤ R'' := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hRR'' hx) ?_)
    rintro _ ⟨f, hf, rfl⟩
    have : f / j = f / generator T t0 * (generator T t0 / j) := by
      field_simp
    show f / j ∈ R''
    rw [this]
    exact mul_mem (hQ f hf) hg0j
  
  have hTc := kind_ne_two_of_coordinates T Tc hC
  have hxn : ∀ t, updatedKind T.toToricBasis Tc t0 (RefinedMonomialIsUnit T.toToricBasis Tc t0 R') t ≠ 2 →
      X.monomial (updatedVector T.toToricBasis Tc t0 t) ∈ _root_.Desingularization.LogRegularModels.nonUnits R'' := by
    intro t ht
    have h := (newMonomial_classification T Tc R' hOK hC hdom ht0 hdg t).1 ht
    exact ⟨hmA t, fun hu => h.2 (isUnitIn_mono hdom''.1 hu)⟩
  let DS : _root_.Desingularization.LogRegularModels.IdealSheaf k K := fun _ =>
    {∏ t ∈ Finset.univ.filter (fun t => updatedKind T.toToricBasis Tc t0 (RefinedMonomialIsUnit T.toToricBasis Tc t0 R') t = 0),
      X.monomial (updatedVector T.toToricBasis Tc t0 t)}
  let T'' := refinedToricChart T Tc t0 (RefinedMonomialIsUnit T.toToricBasis Tc t0 R') ht0 hTc hK R'' DS hRR'' hR''spec hxn rfl
  have hreg := (hOK.2.2 N sg R'' DS T'').1
  have hic := Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing R''
  have hF : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField R'' := by
    intro f
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hOK.2.1 f
    have hcen : ∀ x ∈ X.center, x ∈ R'' := fun x hx =>
      hAR'' (Algebra.subset_adjoin (Or.inl hx))
    exact ⟨a, hcen a ha, b, hcen b hb, hb0, rfl⟩
  have hNR'' : _root_.Desingularization.LogRegularModels.normalization
      (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' C R)) ≤ R'' :=
    normalization_le hBR'' fun x hx =>
      Desingularization.SemistableReduction.SchemeModels.Normalization.mem_of_isIntegral_of_isIntegrallyClosed hF hic x hx
  have hR'R'' : R' ≤ R'' := bm_spec_le hA hNR'' fun a ha hu => hunit a (hNR'' ha) hu
  have hEq : R'' = R' := le_antisymm hdom''.1 hR'R''
  rw [hEq] at hR''spec
  exact hR''spec

theorem parameterProduct_eq : ∏ i, T.coordinate i = ∏ t : BasisIndex T.toToricBasis, generator T t ^ (if originalKind t = 0 then 1 else 0) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp [originalKind, generator, ToricBasis.coordinate]

theorem generator_eq (t : BasisIndex T.toToricBasis) :
    generator T t = X.monomial (updatedVector T.toToricBasis Tc t0 t) * (if t ∈ Tc ∧ t ≠ t0 then generator T t0 else 1) := by
  show X.monomial (T.toToricBasis.exponentVectors t) = _
  unfold updatedVector
  split_ifs with h
  · rw [monomial_sub, div_mul_cancel₀ _ (monomial_ne_zero X _)]
  · rw [mul_one]

theorem parameterProduct_mul_generator_eq : (∏ i, T.coordinate i) * generator T t0 = ∏ t, X.monomial (updatedVector T.toToricBasis Tc t0 t) ^
    ((if originalKind t = 0 then 1 else 0) + if t = t0 then
      (∑ s, (if s ∈ Tc ∧ s ≠ t0 then 1 else 0) * (if originalKind s = 0 then 1 else 0)) + 1 else 0) := by
  have hg : ∀ t, generator T t ^ (if originalKind t = 0 then 1 else 0) =
      X.monomial (updatedVector T.toToricBasis Tc t0 t) ^ (if originalKind t = 0 then 1 else 0) *
      generator T t0 ^ ((if t ∈ Tc ∧ t ≠ t0 then 1 else 0) * (if originalKind t = 0 then 1 else 0)) := by
    intro t
    rw [generator_eq T Tc (t0 := t0) t, mul_pow]
    congr 1
    split_ifs <;> simp
  have h0 : X.monomial (updatedVector T.toToricBasis Tc t0 t0) = generator T t0 := by
    simpa using (generator_eq T Tc (t0 := t0) t0).symm
  rw [parameterProduct_eq T, Finset.prod_congr rfl (fun t _ => hg t), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  simp_rw [pow_add, Finset.prod_mul_distrib]
  rw [mul_assoc]
  congr 1
  rw [Finset.prod_eq_single t0 (fun t _ ht => by simp [ht]) (by simp), if_pos rfl, h0, pow_succ]

theorem boundaryMonomial_eq (ht0 : t0 ∈ Tc) : boundaryMonomial T Tc R' ht0 = ∏ t, X.monomial (updatedVector T.toToricBasis Tc t0 t) ^
    (if updatedKind T.toToricBasis Tc t0 (RefinedMonomialIsUnit T.toToricBasis Tc t0 R') t = 0 then 1 else 0) := by
  show ∏ t ∈ Finset.univ.filter _, _ = _
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs <;> simp

private theorem bm_radical_spanIn (S : Subalgebra k K) (G : Set K) :
    _root_.Desingularization.LogRegularModels.radical S (_root_.Desingularization.LogRegularModels.spanIn S G) =
      _root_.Desingularization.LogRegularModels.radical S G := by
  unfold _root_.Desingularization.LogRegularModels.radical _root_.Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq]

private theorem bm_span_subset_span {R S : Subalgebra k K} (h : R ≤ S) (G : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R G ⊆ _root_.Desingularization.LogRegularModels.spanIn S G := by
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx ⊢
  rw [SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add _ _ _ _ h1 h2 => exact add_mem h1 h2
  | smul r y _ hy =>
    have : r • y = (⟨r, h r.2⟩ : S) • y := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hy

private theorem bm_spanIn_spanIn {R S : Subalgebra k K} (h : R ≤ S) (G : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn S (_root_.Desingularization.LogRegularModels.spanIn R G) =
      _root_.Desingularization.LogRegularModels.spanIn S G := by
  apply Set.Subset.antisymm
  · have h1 := bm_span_subset_span h G
    unfold _root_.Desingularization.LogRegularModels.spanIn at h1 ⊢
    intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    exact (Submodule.span_le.mpr h1) hx
  · unfold _root_.Desingularization.LogRegularModels.spanIn
    intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    exact Submodule.span_mono Submodule.subset_span hx

theorem radical_pullback_eq_radical_boundaryMonomial (hOK : GoodChart X) (hD : D R ⊆ R) (hC : CoordinatesWithCenter T.toToricBasis Tc C R) (hdom : _root_.Desingularization.LogRegularModels.Dominates R' R)
    (ht0 : t0 ∈ Tc) (hdg : ∀ x ∈ C R, x / generator T t0 ∈ R') :
    _root_.Desingularization.LogRegularModels.radical R' (_root_.Desingularization.LogRegularModels.pullback {R} (Desingularization.SemistableReduction.BallPresentations.mulIdeal D C) R') = _root_.Desingularization.LogRegularModels.radical R' {boundaryMonomial T Tc R' ht0} := by
  have hdg' := hdg
  have hle := toricAlgebra_le_of_dominates T Tc R' hOK hC hdom ht0 hdg
  have hm : ∀ t, X.monomial (updatedVector T.toToricBasis Tc t0 t) ∈ R' := fun t =>
    hle (monomial_newVector_mem_toricAlgebra T Tc ht0 _ t)
  have hg0 : generator T t0 ∈ R' := by
    have := hm t0
    rwa [updatedVector_pivot] at this
  have hg0ne : generator T t0 ≠ 0 := monomial_ne_zero X _
  have hcR : ∀ i, T.coordinate i ∈ R := fun i => (T.coordinate_nonunit i).1
  have hc : (∏ i, T.coordinate i) ∈ R := prod_mem fun i _ => hcR i
  
  have hA : _root_.Desingularization.LogRegularModels.radical R' {(∏ i, T.coordinate i) * generator T t0} =
      _root_.Desingularization.LogRegularModels.radical R' {boundaryMonomial T Tc R' ht0} := by
    rw [parameterProduct_mul_generator_eq T Tc, boundaryMonomial_eq T Tc R' ht0]
    refine radical_prod_pow_eq_of_support R' (fun t => X.monomial (updatedVector T.toToricBasis Tc t0 t)) hm _ _ ?_
    intro t
    by_cases h : t = t0
    · left
      subst h
      simp [updatedKind_pivot]
    · by_cases h1 : t ∈ Tc ∧ RefinedMonomialIsUnit T.toToricBasis Tc t0 R' t
      · right
        exact h1.2
      · left
        rw [updatedKind_of_ne T.toToricBasis Tc t0 h h1]
        simp [h]
  have hpb : _root_.Desingularization.LogRegularModels.pullback {R} (Desingularization.SemistableReduction.BallPresentations.mulIdeal D C) R' =
      _root_.Desingularization.LogRegularModels.spanIn R' (Desingularization.SemistableReduction.BallPresentations.mulIdeal D C R) := by
    unfold _root_.Desingularization.LogRegularModels.pullback
    congr 1
    ext f
    simp only [Set.mem_singleton_iff, exists_eq_left]
    exact ⟨fun h => h.2, fun h => ⟨hdom, h⟩⟩
  rw [hpb]
  show _root_.Desingularization.LogRegularModels.radical R' (_root_.Desingularization.LogRegularModels.spanIn R'
      (_root_.Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ D R, ∃ b ∈ C R, f = a * b})) = _
  rw [bm_spanIn_spanIn hdom.1, bm_radical_spanIn, ← hA]
  apply Set.Subset.antisymm
  · apply radical_subset_radical_of_subset
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have haR : a ∈ R := hD ha
    have har : a ∈ _root_.Desingularization.LogRegularModels.radical R {∏ i, T.coordinate i} := by
      rw [← T.boundary]
      refine ⟨haR, 1, ?_⟩
      rw [pow_one]
      exact Submodule.subset_span ha
    obtain ⟨-, n, hn⟩ := har
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (SetLike.mem_coe.1 hn)
    have hr' : a ^ n = (r : K) * ∏ i, T.coordinate i := hr.symm
    have hq : b / generator T t0 ∈ R' := hdg b hb
    have hb' : b = b / generator T t0 * generator T t0 := (div_mul_cancel₀ b hg0ne).symm
    have hbR' : b ∈ R' := by rw [hb']; exact mul_mem hq hg0
    refine mem_radical_singleton_of_pow_eq (mul_mem (hdom.1 haR) hbR') (n + 1)
      (r := a * (r : K) * (b / generator T t0) ^ (n + 1) * generator T t0 ^ n)
      (mul_mem (mul_mem (mul_mem (hdom.1 haR) (hdom.1 r.2)) (pow_mem hq _)) (pow_mem hg0 _)) ?_
    conv_lhs => rw [hb']
    linear_combination (a * (b / generator T t0) ^ (n + 1) * generator T t0 ^ (n + 1)) * hr'
  · apply radical_subset_radical_of_subset
    rintro _ rfl
    have hcr : (∏ i, T.coordinate i) ∈ _root_.Desingularization.LogRegularModels.radical R (D R) := by
      rw [T.boundary]
      refine ⟨hc, 1, ?_⟩
      rw [pow_one]
      exact Submodule.subset_span rfl
    obtain ⟨-, n, hn⟩ := hcr
    have hgC : generator T t0 ∈ C R := generator_mem_center T Tc hC ht0
    have key : ∀ y ∈ Submodule.span R (D R), y * generator T t0 ∈
        Submodule.span R {f | ∃ a ∈ D R, ∃ b ∈ C R, f = a * b} := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span ⟨y, hy, generator T t0, hgC, rfl⟩
      | zero => rw [zero_mul]; exact zero_mem _
      | add x y _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
      | smul r y _ hy =>
        have : r • y * generator T t0 = r • (y * generator T t0) := by
          exact smul_mul_assoc _ _ _
        rw [this]
        exact Submodule.smul_mem _ _ hy
    have hmulR : (∏ i, T.coordinate i) ^ n * generator T t0 ∈
        _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ D R, ∃ b ∈ C R, f = a * b} :=
      key _ (SetLike.mem_coe.1 hn)
    have hmulR' := bm_span_subset_span hdom.1 _ hmulR
    refine ⟨mul_mem (hdom.1 hc) hg0, n + 1, ?_⟩
    have heq : ((∏ i, T.coordinate i) * generator T t0) ^ (n + 1) =
        ((∏ i, T.coordinate i) * generator T t0 ^ n) * ((∏ i, T.coordinate i) ^ n * generator T t0) := by ring
    rw [heq]
    have hmem : (∏ i, T.coordinate i) * generator T t0 ^ n ∈ R' := mul_mem (hdom.1 hc) (pow_mem hg0 _)
    unfold _root_.Desingularization.LogRegularModels.spanIn at hmulR' ⊢
    rw [SetLike.mem_coe] at hmulR' ⊢
    exact Submodule.smul_mem _ (⟨_, hmem⟩ : R') hmulR'

end

end Desingularization.WeakFactorization.ToricBasisUpdate
