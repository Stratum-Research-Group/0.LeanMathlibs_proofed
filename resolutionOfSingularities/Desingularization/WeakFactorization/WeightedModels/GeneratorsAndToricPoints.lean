import Desingularization.WeakFactorization.WeightedModels.WeightRange
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WeightedModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def toricPointOfRadicalEq {C : ToricChart k K} {R : Subalgebra k K} {D D' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricPoint C R D)
    (h : _root_.Desingularization.LogRegularModels.radical R (D R) = _root_.Desingularization.LogRegularModels.radical R (D' R)) : ToricPoint C R D' :=
  { T with boundary_radical := by obtain ⟨a, ha, h1, h2⟩ := T.boundary_radical; exact ⟨a, ha, h1, h.symm.trans h2⟩ }

private theorem isUnit_of_isUnitIn_aux {R : Subalgebra k K} {a : R}
    (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (a : K)) : IsUnit a :=
  isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹, h.2.2⟩, Subtype.ext (mul_inv_cancel₀ h.2.1)⟩

private theorem isLocalRing_of_isLocalSubalgebra_aux {R : Subalgebra k K}
    (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) : IsLocalRing R :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rcases hloc a a.2 with h | h
    · exact Or.inl (isUnit_of_isUnitIn_aux h)
    · exact Or.inr (isUnit_of_isUnitIn_aux (a := 1 - a) h)

private theorem le_of_mem_spec_aux {A R : Subalgebra k K} (h : R ∈ _root_.Desingularization.LogRegularModels.spec A) :
    A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

private theorem le_normalization_aux (B : Subalgebra k K) : B ≤ _root_.Desingularization.LogRegularModels.normalization B := by
  intro x hx
  apply Algebra.subset_adjoin
  exact isIntegral_algebraMap (R := B) (A := K) (x := ⟨x, hx⟩)

private theorem mem_spec_self_aux {R : Subalgebra k K}
    (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) :
    R ∈ _root_.Desingularization.LogRegularModels.spec R := by
  have := isLocalRing_of_isLocalSubalgebra_aux hloc
  refine ⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime, le_antisymm ?_ ?_⟩
  · intro x hx
    exact Algebra.subset_adjoin (Or.inl hx)
  · show Algebra.adjoin k _ ≤ R
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hx
    · obtain ⟨u, rfl⟩ : IsUnit b := by
        by_contra hu
        exact hb ((IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 hu))
      have hmul : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
        rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
      rw [inv_eq_of_mul_eq_one_right hmul]
      exact ((u⁻¹ : Rˣ) : R).2

private theorem exists_generator_of_spanIn_eq_singleton_aux {R : Subalgebra k K}
    (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {X : Set K} {y : K} (hy : y ≠ 0)
    (h : _root_.Desingularization.LogRegularModels.spanIn R X = _root_.Desingularization.LogRegularModels.spanIn R {y}) :
    ∃ x ∈ X, _root_.Desingularization.LogRegularModels.spanIn R X = _root_.Desingularization.LogRegularModels.spanIn R {x} := by
  have := isLocalRing_of_isLocalSubalgebra_aux hloc
  have hspan : Submodule.span R X = Submodule.span R {y} := SetLike.coe_injective h
  have hyX : y ∈ Submodule.span R X := hspan ▸ Submodule.mem_span_singleton_self y
  obtain ⟨n, c, v, hv⟩ := Submodule.mem_span_set'.1 hyX
  have hxy : ∀ i, ∃ s : R, s • y = (v i : K) := fun i =>
    Submodule.mem_span_singleton.1 (hspan ▸ Submodule.subset_span (v i).2)
  choose s hs using hxy
  have h1 : (∑ i, c i * s i) • y = y := by
    rw [Finset.sum_smul]
    conv_rhs => rw [← hv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul, hs i]
  have h2 : ((∑ i, c i * s i : R) : K) * y = 1 * y := by
    rw [one_mul]
    rw [Subalgebra.smul_def, smul_eq_mul] at h1
    exact h1
  have hsum : ∑ i, c i * s i = 1 := Subtype.ext (by rw [mul_right_cancel₀ hy h2]; rfl)
  have hunit : ∃ i, IsUnit (s i) := by
    by_contra hne
    simp only [not_exists] at hne
    have hmem : (∑ i, c i * s i) ∈ IsLocalRing.maximalIdeal R :=
      Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 (hne i)))
    rw [hsum] at hmem
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 hmem)
  obtain ⟨i, hi⟩ := hunit
  refine ⟨v i, (v i).2, ?_⟩
  rw [h]
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [← hs i, Submodule.span_singleton_smul_eq hi]

theorem good_of_radical_eq {R : Subalgebra k K} {D D' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hg : _root_.Desingularization.LogRegularModels.IsLogRegular D R) (h : _root_.Desingularization.LogRegularModels.radical R (D R) = _root_.Desingularization.LogRegularModels.radical R (D' R)) :
    _root_.Desingularization.LogRegularModels.IsLogRegular D' R := by
  obtain ⟨L⟩ := hg
  obtain ⟨a₀, ha₀, hcof, hrad⟩ := L.bdry
  exact ⟨⟨L.r, L.c, L.d, L.e, L.Q, L.y, L.W, L.fg, L.sat, L.gen, L.maxl, L.res, L.sep, L.dim,
    ⟨a₀, ha₀, hcof, h.symm.trans hrad⟩⟩⟩

theorem exists_nonzero_mem_of_mem_normalized_blowup [Desingularization.PerfectBaseField k] {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R0 : Subalgebra k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W)
    (hR : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J) (hR0 : R0 ∈ W) (hd : _root_.Desingularization.LogRegularModels.Dominates R R0) : ∃ j ∈ J R0, j ≠ 0 := by
  have h := mem_normalized_blowup_of_dominates (J' := J) hW hR hR0 hd rfl
  obtain ⟨R1, hR1, j, hj, hj0, -⟩ := h
  rw [Set.mem_singleton_iff] at hR1
  rw [hR1] at hj
  exact ⟨j, hj, hj0⟩

end

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem idealProduct_chart {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {Wd : Wall F Y I} {R0 : Subalgebra k K}
    {C : ToricChart k K} (hC : C.IsChartAt F Wd R0) (S : Finset ℤ) :
    idealProduct (fun l R' => _root_.Desingularization.LogRegularModels.spanIn R' (C.monomial '' {m | m ∈ C.invertedCone ∅ ∧ C.weight m = l})) S R0 =
      idealProduct (weightIdeal F Wd.charts) S R0 := by
  have hl : ∀ l, _root_.Desingularization.LogRegularModels.spanIn R0
      (C.monomial '' {m | m ∈ C.invertedCone ∅ ∧ C.weight m = l}) = weightIdeal F Wd.charts l R0 := by
    intro l
    rw [invertedCone_empty, hC.2.1 l]
  unfold idealProduct
  simp only [hl]

theorem weighted_model_generators [Desingularization.PerfectBaseField k] {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {Wd : Wall F Y I} {N' : ℕ}
    (hIdl : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Wd.space (idealProduct (weightIdeal F Wd.charts) (weightRange N'))) {R R0 : Subalgebra k K} (hR : R ∈ weightedModel F Wd N')
    (hR0 : R0 ∈ Wd.space) (hd : _root_.Desingularization.LogRegularModels.Dominates R R0) {C : ToricChart k K} (hC : C.IsChartAt F Wd R0) :
    ∃ g : ℤ → (Fin C.dim → ℤ), ∀ l ∈ weightRange N', g l ∈ C.exponentCone ∧ C.weight (g l) = l ∧
      _root_.Desingularization.LogRegularModels.spanIn R (C.monomial '' {m | m ∈ C.exponentCone ∧ C.weight m = l}) = _root_.Desingularization.LogRegularModels.spanIn R {C.monomial (g l)} := by
  have hloc := (isLocal_and_dominates_of_mem_normalized_blowup hR).1
  have hR0R : R0 ≤ R := hd.1
  obtain ⟨R1, hR1, j, hj, hj0, A, hA, hRA, -⟩ :=
    mem_normalized_blowup_of_dominates (J' := idealProduct (weightIdeal F Wd.charts) (weightRange N'))
      Wd.isVariety_space hR hR0 hd rfl
  rw [Set.mem_singleton_iff] at hR1
  rw [hR1] at hj hA
  have hnorm := le_of_mem_spec_aux hRA
  rw [hA] at hnorm
  have hprin : _root_.Desingularization.LogRegularModels.spanIn R
      (idealProduct (weightIdeal F Wd.charts) (weightRange N') R0) = _root_.Desingularization.LogRegularModels.spanIn R {j} := by
    unfold _root_.Desingularization.LogRegularModels.spanIn
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      intro f hf
      have hq : f / j ∈ R := hnorm (le_normalization_aux _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
      have hfj : f = (⟨f / j, hq⟩ : R) • j := by
        change f = f / j * j
        rw [div_mul_cancel₀ f hj0]
      rw [hfj]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self j)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span hj
  have hfac : ∀ l ∈ weightRange N', ∃ m, m ∈ C.exponentCone ∧ C.weight m = l ∧
      _root_.Desingularization.LogRegularModels.spanIn R (C.monomial '' {m | m ∈ C.exponentCone ∧ C.weight m = l}) =
        _root_.Desingularization.LogRegularModels.spanIn R {C.monomial m} := by
    intro l hl
    obtain ⟨y, hy0, hy⟩ :=
      factor_principal_of_product_principal hR0R hloc (weightIdeal F Wd.charts) (weightRange N') hj0 hprin hl
    rw [hC.2.1 l, spanIn_spanIn_of_le hR0R] at hy
    obtain ⟨x, ⟨m, hm, rfl⟩, hx⟩ := exists_generator_of_spanIn_eq_singleton_aux hloc hy0 hy
    exact ⟨m, hm.1, hm.2, hx⟩
  choose! g hg using hfac
  exact ⟨g, hg⟩

theorem exists_toric_point_at [Desingularization.PerfectBaseField k] (hT : ExistsToricPointOnBlowup.{u}) {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    {Wd : Wall F Y I} {N' : ℕ} {R R0 : Subalgebra k K} (hR : R ∈ weightedModel F Wd N')
    (hR0 : R0 ∈ Wd.space) (hd : _root_.Desingularization.LogRegularModels.Dominates R R0) {C : ToricChart k K} (hC : C.IsChartAt F Wd R0) (hN : C.IsNormalized N')
    (g : ℤ → (Fin C.dim → ℤ)) (κ : Fin C.dim → (Fin C.dim → ℤ)) (lj : Fin C.dim → ℤ)
    (hg : ∀ l ∈ weightRange N', g l ∈ C.exponentCone ∧ C.weight (g l) = l ∧
      _root_.Desingularization.LogRegularModels.spanIn R (C.monomial '' {m | m ∈ C.exponentCone ∧ C.weight m = l}) = _root_.Desingularization.LogRegularModels.spanIn R {C.monomial (g l)})
    (hκ : ∀ j : Fin C.dim, C.numBoundaryCoords ≤ (j : ℕ) → (j : ℕ) < C.numPolynomialCoords → lj j ∈ weightRange N' ∧
        (∀ i : Fin C.dim, (i : ℕ) < C.numPolynomialCoords → κ j i = 0) ∧ C.coordWeight j = lj j + C.weight (κ j)) :
    ∃ T : ToricPoint C R (fun R' => _root_.Desingularization.LogRegularModels.spanIn R' (C.monomial '' C.boundaryWeightProductExponents C.exponentCone (weightRange N'))),
      (∀ j, j ∈ T.freeCoords ↔ C.numBoundaryCoords ≤ (j : ℕ) ∧ (j : ℕ) < C.numPolynomialCoords ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (C.monomial (Pi.single j 1 - κ j - g (lj j)))) ∧
      ∀ j ∈ T.freeCoords, T.freeGenerator j = Pi.single j 1 - κ j - g (lj j) := by
  have hsm : C.IsSmoothAt R0 := hC.2.2.2.2
  have hcone : ∀ j : Fin C.dim, C.numBoundaryCoords ≤ (j : ℕ) → (j : ℕ) < C.numPolynomialCoords →
      κ j ∈ C.invertedCone ∅ ∧ -κ j ∈ C.invertedCone ∅ := by
    intro j h1 h2
    have hz := (hκ j h1 h2).2.1
    constructor
    · intro i hi _
      rw [hz i hi]
    · intro i hi _
      rw [Pi.neg_apply, hz i hi, neg_zero]
  have hS : ∀ l ∈ weightRange N', g l ∈ C.invertedCone ∅ ∧ C.weight (g l) = l ∧
      _root_.Desingularization.LogRegularModels.spanIn R (C.monomial '' {m | m ∈ C.invertedCone ∅ ∧ C.weight m = l}) =
        _root_.Desingularization.LogRegularModels.spanIn R {C.monomial (g l)} := by
    rw [invertedCone_empty]
    exact hg
  have hspec : R0 ∈ _root_.Desingularization.LogRegularModels.spec
      (C.adjoinMonomials {m | m ∈ C.invertedCone ∅ ∧ C.weight m = 0}) := by
    rw [adjoinMonomials_zeroWeight_eq hC.1 hsm]
    exact mem_spec_self_aux (isLocal_of_mem_variety Wd.isVariety_space hR0)
  have hbl := mem_normalized_blowup_of_dominates
    (J' := idealProduct (fun l R' => _root_.Desingularization.LogRegularModels.spanIn R'
      (C.monomial '' {m | m ∈ C.invertedCone ∅ ∧ C.weight m = l})) (weightRange N'))
    Wd.isVariety_space hR hR0 hd (idealProduct_chart hC (weightRange N'))
  obtain ⟨T, hT1, hT2⟩ := hT C ∅ (weightRange N') R0 R (fun j hj => absurd hj (Finset.notMem_empty j))
    (fun j h1 h2 => ⟨lj j, (hκ j h1 h2).1, κ j, (hcone j h1 h2).1, (hcone j h1 h2).2, (hκ j h1 h2).2.2⟩)
    (by rw [hC.1]; exact hsm)
    (fun l => by rw [invertedCone_empty]; exact exists_mem_cone_weight_eq hR0 hC l)
    (sum_weightRange_eq_zero N') hspec hbl g κ lj hS
    (fun j h1 h2 => ⟨(hκ j h1 h2).1, (hcone j h1 h2).1, (hcone j h1 h2).2, (hκ j h1 h2).2.2⟩)
  refine ⟨toricPointOfRadicalEq T ?_, hT1, hT2⟩
  simp only [invertedCone_empty, boundaryWeightProductExponentsOff_empty]

end

end Desingularization.WeakFactorization.WeightedModels
