import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IntegralClosedness
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.HomogeneousChartCovers
universe u

section

open AddMonoidAlgebra

section

variable {A L : Type*} [CommRing A] [Field L] [Algebra A L] (B : Subalgebra A L)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsBoundedBy (N : Submodule A L) (e : L) : Prop := ∀ z ∈ N, z * e⁻¹ ∈ B

def _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator (N : Submodule A L) (e : L) : Prop := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsBoundedBy B N e ∧ e ∈ Submodule.span B (N : Set L)

variable {B}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isBoundedBy_mul {N₁ N₂ : Submodule A L} {e₁ e₂ : L} (h₁ : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsBoundedBy B N₁ e₁) (h₂ : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsBoundedBy B N₂ e₂) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsBoundedBy B (N₁ * N₂) (e₁ * e₂) := by
  intro z hz
  refine Submodule.mul_induction_on hz (fun m hm n hn => ?_) (fun x y hx hy => ?_)
  · rw [mul_inv, show m * n * (e₁⁻¹ * e₂⁻¹) = (m * e₁⁻¹) * (n * e₂⁻¹) by ring]
    exact B.mul_mem (h₁ m hm) (h₂ n hn)
  · rw [add_mul]; exact B.add_mem hx hy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.mul_mem_span_mul {N₁ N₂ : Submodule A L} {e₁ e₂ : L} (h₁ : e₁ ∈ Submodule.span B (N₁ : Set L))
    (h₂ : e₂ ∈ Submodule.span B (N₂ : Set L)) : e₁ * e₂ ∈ Submodule.span B ((N₁ * N₂ : Submodule A L) : Set L) := by
  have h := Submodule.mul_mem_mul h₁ h₂
  rw [Submodule.span_mul_span] at h
  exact Submodule.span_mono (Set.mul_subset_iff.2 fun a ha b hb => Submodule.mul_mem_mul ha hb) h

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_mul {N₁ N₂ : Submodule A L} {e₁ e₂ : L} (h₁ : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator B N₁ e₁) (h₂ : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator B N₂ e₂) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator B (N₁ * N₂) (e₁ * e₂) :=
  ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isBoundedBy_mul h₁.1 h₂.1, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.mul_mem_span_mul h₁.2 h₂.2⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isBoundedBy_add {N₁ N₂ : Submodule A L} {e : L} (h₁ : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsBoundedBy B N₁ e) (h₂ : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsBoundedBy B N₂ e) : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsBoundedBy B (N₁ + N₂) e := by
  intro z hz
  have hz' : z ∈ N₁ ⊔ N₂ := hz
  rcases Submodule.mem_sup.1 hz' with ⟨y, hy, w, hw, rfl⟩
  rw [add_mul]; exact B.add_mem (h₁ y hy) (h₂ w hw)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_add_left {N₁ N₂ : Submodule A L} {e : L} (h₁ : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator B N₁ e) (h₂ : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsBoundedBy B N₂ e) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator B (N₁ + N₂) e :=
  ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isBoundedBy_add h₁.1 h₂, Submodule.span_mono (fun x hx => (le_sup_left : N₁ ≤ N₁ ⊔ N₂) hx) h₁.2⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_add_right {N₁ N₂ : Submodule A L} {e : L} (h₁ : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsBoundedBy B N₁ e) (h₂ : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator B N₂ e) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator B (N₁ + N₂) e :=
  ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isBoundedBy_add h₁ h₂.1, Submodule.span_mono (fun x hx => (le_sup_right : N₂ ≤ N₁ ⊔ N₂) hx) h₂.2⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_one (hB : ∀ a : A, algebraMap A L a ∈ B) : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator B (1 : Submodule A L) 1 := by
  refine ⟨fun z hz => ?_, Submodule.subset_span (Submodule.one_le.1 le_rfl)⟩
  rcases Submodule.mem_one.1 hz with ⟨a, rfl⟩
  rw [inv_one, mul_one]; exact hB a

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_pow (hB : ∀ a : A, algebraMap A L a ∈ B) {N : Submodule A L} {e : L} (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator B N e) (n : ℕ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator B (N ^ n) (e ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_one hB
  | succ n ih => rw [pow_succ, pow_succ]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_mul ih h

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_prod (hB : ∀ a : A, algebraMap A L a ∈ B) {ι : Type*} (s : Finset ι) (N : ι → Submodule A L) (e : ι → L)
    (h : ∀ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator B (N i) (e i)) : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator B (∏ i ∈ s, N i) (∏ i ∈ s, e i) := by
  have := Finset.prod_induction (s := s) (fun i => (N i, e i)) (fun x => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator B x.1 x.2)
    (fun a b ha hb => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_mul ha hb) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_one hB) (fun i _ => h i)
  rw [Prod.fst_prod, Prod.snd_prod] at this
  exact this

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isBoundedBy_of_eq_mul {N : Submodule A L} {e e' c : L} (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsBoundedBy B N e) (hc : c ∈ B) (hc0 : c ≠ 0) (he : e = e' * c) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsBoundedBy B N e' := by
  intro z hz
  have e1 : z * e'⁻¹ = z * e⁻¹ * c := by rw [he, mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
  rw [e1]; exact B.mul_mem (h z hz) hc

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_span_singleton (hB : ∀ a : A, algebraMap A L a ∈ B) {x : L} (hx : x ≠ 0) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator B (Submodule.span A {x}) x := by
  refine ⟨fun z hz => ?_, Submodule.subset_span (Submodule.mem_span_singleton_self x)⟩
  rcases Submodule.mem_span_singleton.1 hz with ⟨a, rfl⟩
  rw [Algebra.smul_def, mul_assoc, mul_inv_cancel₀ hx, mul_one]; exact hB a

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.mem_span_of_mem_span_base (hB : ∀ a : A, algebraMap A L a ∈ B) (S : Set L) {x : L} (hx : x ∈ Submodule.span A S) :
    x ∈ Submodule.span B S := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y w _ _ hy hw => exact Submodule.add_mem _ hy hw
  | smul a y _ hy =>
    have : a • y = (⟨algebraMap A L a, hB a⟩ : B) • y := by rw [Algebra.smul_def]; rfl
    rw [this]; exact Submodule.smul_mem _ _ hy

end

section

variable {A : Type u} [CommRing A] [IsDomain A] {k : Type u} [Field k] [Algebra k (FractionRing A)] {r : ℕ}

private theorem adjoinLaurentChart_le (O : Subalgebra k (FractionRing A)) (l : Fin r → FractionRing A) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l := by
  intro x hx
  show x ∈ (integralClosure (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)).restrictScalars k
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact isIntegral_algebraMap (x := (⟨x, hx⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l))

private theorem single_zero_mem_normalizedLaurentChart {O : Subalgebra k (FractionRing A)} (l : Fin r → FractionRing A) {x : FractionRing A}
    (hx : x ∈ O) : (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l :=
  adjoinLaurentChart_le O l (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩))))

private theorem laurentToMonomialFractionField_single_zero (c : FractionRing A) : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single 0 c) = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r c := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_single, ofAdd_zero, map_one, mul_one]

private theorem constantEmbedding_algebraMap (a : A) : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r (algebraMap A (FractionRing A) a) = algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a := by
  rw [← laurentToMonomialFractionField_single_zero, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant, IsScalarTower.algebraMap_apply A (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r),
    MvPolynomial.algebraMap_eq]

private noncomputable def embeddedNormalizedLaurentChart (O : Subalgebra k (FractionRing A)) (l : Fin r → FractionRing A)
    (hA : ∀ a : A, algebraMap A _ a ∈ O) : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) :=
  { (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l).toSubring.map (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) with
    algebraMap_mem' := fun a => ⟨single 0 (algebraMap A _ a), single_zero_mem_normalizedLaurentChart l (hA a), by
      rw [laurentToMonomialFractionField_single_zero, constantEmbedding_algebraMap]⟩ }

private theorem mem_embeddedNormalizedLaurentChart {O : Subalgebra k (FractionRing A)} {l : Fin r → FractionRing A}
    {hA : ∀ a : A, algebraMap A _ a ∈ O} {y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} :
    y ∈ embeddedNormalizedLaurentChart O l hA ↔ ∃ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x = y :=
  Subring.mem_map (f := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) (s := (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l).toSubring)

private theorem laurentToMonomialFractionField_mem_embeddedNormalizedLaurentChart {O : Subalgebra k (FractionRing A)} {l : Fin r → FractionRing A} {hA : ∀ a : A, algebraMap A _ a ∈ O} {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r}
    (hx : x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x ∈ embeddedNormalizedLaurentChart O l hA :=
  mem_embeddedNormalizedLaurentChart.2 ⟨x, hx, rfl⟩

private theorem constantEmbedding_mem_embeddedNormalizedLaurentChart {O : Subalgebra k (FractionRing A)} (l : Fin r → FractionRing A) {hA : ∀ a : A, algebraMap A _ a ∈ O} {x : FractionRing A}
    (hx : x ∈ O) : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r x ∈ embeddedNormalizedLaurentChart O l hA := by
  rw [← laurentToMonomialFractionField_single_zero]; exact laurentToMonomialFractionField_mem_embeddedNormalizedLaurentChart (single_zero_mem_normalizedLaurentChart l hx)

private theorem laurentToMonomialFractionField_single_neg (D : Fin r) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(Pi.single D 1 : Fin r → ℤ)) (1 : FractionRing A)) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D := by
  have h1 : (single (-(Pi.single D 1 : Fin r → ℤ)) 1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D = 1 := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, single_mul_single, neg_add_cancel, mul_one, AddMonoidAlgebra.one_def]
  calc _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(Pi.single D 1 : Fin r → ℤ)) 1)
      = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(Pi.single D 1 : Fin r → ℤ)) 1) * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D) := by rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_laurentVariable_mul D, mul_one]
    _ = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(Pi.single D 1 : Fin r → ℤ)) 1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D := by rw [map_mul, mul_assoc]
    _ = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D := by rw [h1, map_one, one_mul]

private theorem inv_monomialVariable_mem_embeddedNormalizedLaurentChart (O : Subalgebra k (FractionRing A)) (l : Fin r → FractionRing A) {hA : ∀ a : A, algebraMap A _ a ∈ O} (D : Fin r) :
    (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)⁻¹ ∈ embeddedNormalizedLaurentChart O l hA := by
  have h : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D) = (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)⁻¹ := eq_inv_of_mul_eq_one_left (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_laurentVariable_mul D)
  rw [← h]
  exact laurentToMonomialFractionField_mem_embeddedNormalizedLaurentChart (adjoinLaurentChart_le O l (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨D, rfl⟩)))))

private theorem inverseSquareMonomial_eq_mul (D : Fin r) (c : FractionRing A) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D c = (single 0 c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * single (-(Pi.single D 1 : Fin r → ℤ)) 1 *
      single (-(Pi.single D 1 : Fin r → ℤ)) 1 := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial, single_mul_single, single_mul_single, mul_one, mul_one, zero_add, two_smul, neg_add]

private theorem scaled_monomialVariable_sq_mem_embeddedNormalizedLaurentChart (O : Subalgebra k (FractionRing A)) (l : Fin r → FractionRing A) {hA : ∀ a : A, algebraMap A _ a ∈ O} (D : Fin r) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r (l D) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ∈ embeddedNormalizedLaurentChart O l hA := by
  have h : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (l D)) = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r (l D) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D := by
    rw [inverseSquareMonomial_eq_mul, map_mul, map_mul, laurentToMonomialFractionField_single_zero, laurentToMonomialFractionField_single_neg]
  rw [← h]
  exact laurentToMonomialFractionField_mem_embeddedNormalizedLaurentChart (adjoinLaurentChart_le O l (Algebra.subset_adjoin (Or.inr ⟨D, rfl⟩)))

private theorem scaled_monomialVariable_mem_embeddedNormalizedLaurentChart (O : Subalgebra k (FractionRing A)) (l : Fin r → FractionRing A) {hA : ∀ a : A, algebraMap A _ a ∈ O} (hlO : ∀ D, l D ∈ O)
    (D : Fin r) : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r (l D) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ∈ embeddedNormalizedLaurentChart O l hA := by
  let x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r := single 0 (l D) * single (-(Pi.single D 1 : Fin r → ℤ)) 1
  have hx2 : x ^ 2 = single 0 (l D) * _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (l D) := by
    rw [inverseSquareMonomial_eq_mul, pow_two]
    simp only [x]
    ring
  have hmem2 : x ^ 2 ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l := by
    rw [hx2]
    exact Subalgebra.mul_mem _ (single_zero_mem_normalizedLaurentChart l (hlO D))
      (adjoinLaurentChart_le O l (Algebra.subset_adjoin (Or.inr ⟨D, rfl⟩)))
  have hint : IsIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) x :=
    IsIntegral.of_pow two_pos (isIntegral_algebraMap (R := _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (x := (⟨x ^ 2, hmem2⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)))
  have hx : x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedLaurentChart_integrallyClosedIn O l x hint
  have h : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r (l D) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D := by
    simp only [x]; rw [map_mul, laurentToMonomialFractionField_single_zero, laurentToMonomialFractionField_single_neg]
  rw [← h]; exact laurentToMonomialFractionField_mem_embeddedNormalizedLaurentChart hx

private theorem ofIdeal_mul (I J : Ideal A) :
    (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (I * J) : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal I * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal J :=
  Submodule.map_mul _ _ (Algebra.ofId A _)

private theorem ofIdeal_pow (I : Ideal A) (n : ℕ) :
    (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (I ^ n) : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal I ^ n :=
  Submodule.map_pow _ (Algebra.ofId A _) _

private theorem isGoodGenerator_ofIdeal {O : Subalgebra k (FractionRing A)} (l : Fin r → FractionRing A) {hA : ∀ a : A, algebraMap A _ a ∈ O} (I : Ideal A)
    (c : FractionRing A) (h1 : ∀ x ∈ I, algebraMap A _ x * c⁻¹ ∈ O)
    (h2 : c ∈ Submodule.span O (algebraMap A _ '' (I : Set A))) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator (embeddedNormalizedLaurentChart O l hA) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal I : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r c) := by
  refine ⟨fun z hz => ?_, ?_⟩
  · rcases Submodule.mem_map.1 hz with ⟨x, hx, rfl⟩
    rw [Algebra.linearMap_apply, ← constantEmbedding_algebraMap, ← map_inv₀, ← map_mul]
    exact constantEmbedding_mem_embeddedNormalizedLaurentChart l (h1 x hx)
  · clear h1
    induction h2 using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨x, hx, rfl⟩
      rw [constantEmbedding_algebraMap]
      exact Submodule.subset_span (Submodule.mem_map_of_mem (f := Algebra.linearMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) hx)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y w _ _ hy hw => rw [map_add]; exact Submodule.add_mem _ hy hw
    | smul o y _ hy =>
      have : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r (o • y) = (⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r o, constantEmbedding_mem_embeddedNormalizedLaurentChart l o.2⟩ : embeddedNormalizedLaurentChart O l hA) • _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r y :=
        map_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r) (o : FractionRing A) y
      rw [this]; exact Submodule.smul_mem _ _ hy

private theorem bounded_and_mem_span_of_span_eq {O : Subalgebra k (FractionRing A)} (I : Ideal A) {c : FractionRing A} (hc : c ≠ 0)
    (h : Submodule.span O (algebraMap A _ '' (I : Set A)) = Submodule.span O {c}) :
    (∀ x ∈ I, algebraMap A _ x * c⁻¹ ∈ O) ∧ c ∈ Submodule.span O (algebraMap A _ '' (I : Set A)) := by
  refine ⟨fun x hx => ?_, by rw [h]; exact Submodule.mem_span_singleton_self c⟩
  have hm : algebraMap A (FractionRing A) x ∈ Submodule.span O {c} := by
    rw [← h]; exact Submodule.subset_span ⟨x, hx, rfl⟩
  rcases Submodule.mem_span_singleton.1 hm with ⟨o, ho⟩
  rw [← ho, show o • c = (o : FractionRing A) * c from rfl, mul_assoc, mul_inv_cancel₀ hc, mul_one]
  exact o.2

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_homogeneous_chart_cover {A : Type u} [CommRing A] [IsDomain A] {k : Type u} [Field k] [Algebra k (FractionRing A)] {r : ℕ}
    (𝔞 𝔟 Sj : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) {mc : ℕ} (cc : Fin mc → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)
    (hcc : Submodule.span A (Set.range cc) =
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ 1 * Sj ^ 1) 𝔞 𝔡 d * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ 1 * Sj ^ 1) 𝔞 𝔡 d * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal Sj))
    (O : Subalgebra k (FractionRing A)) (l : Fin r → FractionRing A) (t f s : FractionRing A)
    (hA : ∀ a : A, algebraMap A _ a ∈ O) (hl0 : ∀ D, l D ≠ 0) (hlO : ∀ D, l D ∈ O)
    (ht0 : t ≠ 0) (htO : t ∈ O)
    (ht : Submodule.span O (algebraMap A _ '' (𝔞 : Set A)) = Submodule.span O {t})
    (hd : ∀ D, Submodule.span O (algebraMap A _ '' (𝔡 D : Set A)) = Submodule.span O {t ^ d * l D})
    (hf0 : f ≠ 0) (hf𝔟 : ∃ f₀ ∈ 𝔟, algebraMap A _ f₀ = f) (hf : ∀ g ∈ 𝔟, algebraMap A _ g * f⁻¹ ∈ O)
    (hs0 : s ≠ 0) (hsS : ∃ s₀ ∈ Sj, algebraMap A _ s₀ = s) (hs : ∀ x ∈ Sj, algebraMap A _ x * s⁻¹ ∈ O) :
    ∃ (G : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (a : Fin mc → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r), _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G ≠ 0 ∧
      (∃ m : Fin r → ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree G m) ∧
      (∀ i, a i ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) ∧ (∀ i, ∃ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r y = cc i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G)⁻¹) ∧
      ∑ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (a i) * (cc i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G)⁻¹) = 1 := by
  classical
  have hAB : ∀ a : A, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a ∈ embeddedNormalizedLaurentChart O l hA := (embeddedNormalizedLaurentChart O l hA).algebraMap_mem
  have hμ0 : ∀ D : Fin r, (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) ≠ 0 := fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.monomialVariable_ne_zero D
  have hK0 : ∀ {x : FractionRing A}, x ≠ 0 → _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r x ≠ 0 := fun h => (map_ne_zero _).2 h
  have gA : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator (embeddedNormalizedLaurentChart O l hA) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal 𝔞 : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r t) := by
    have h := bounded_and_mem_span_of_span_eq (O := O) 𝔞 ht0 ht
    exact isGoodGenerator_ofIdeal l 𝔞 t h.1 h.2
  have gD : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator (embeddedNormalizedLaurentChart O l hA) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (𝔡 D) : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r (t ^ d * l D)) := fun D => by
    have h := bounded_and_mem_span_of_span_eq (O := O) (𝔡 D) (mul_ne_zero (pow_ne_zero _ ht0) (hl0 D)) (hd D)
    exact isGoodGenerator_ofIdeal l _ _ h.1 h.2
  have gB : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator (embeddedNormalizedLaurentChart O l hA) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal 𝔟 : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r f) :=
    isGoodGenerator_ofIdeal l 𝔟 f hf (hf𝔟.elim fun f₀ h => Submodule.subset_span ⟨f₀, h.1, h.2⟩)
  have gS : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator (embeddedNormalizedLaurentChart O l hA) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal Sj : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r s) :=
    isGoodGenerator_ofIdeal l Sj s hs (hsS.elim fun s₀ h => Submodule.subset_span ⟨s₀, h.1, h.2⟩)
  let eD : Fin r → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r := fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r t ^ (2 * d) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D
  have gPD : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator (embeddedNormalizedLaurentChart O l hA) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor 𝔞 (𝔡 D) d D) (eD D) := by
    intro D
    have g2 : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator (embeddedNormalizedLaurentChart O l hA) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (𝔞 ^ (2 * d)) : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r t ^ (2 * d)) := by
      rw [ofIdeal_pow]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_pow hAB gA _
    have gT2 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_mul g2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_span_singleton hAB (hμ0 D))
    have bT1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsBoundedBy (embeddedNormalizedLaurentChart O l hA) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (𝔞 ^ (2 * d)) : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (eD D) :=
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isBoundedBy_of_eq_mul g2.1 (inv_monomialVariable_mem_embeddedNormalizedLaurentChart O l D) (inv_ne_zero (hμ0 D))
        (by simp only [eD]; rw [mul_assoc, mul_inv_cancel₀ (hμ0 D), mul_one])
    have g3 : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator (embeddedNormalizedLaurentChart O l hA) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (𝔞 ^ d * 𝔡 D) : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r t ^ d * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r (t ^ d * l D)) := by
      rw [ofIdeal_mul, ofIdeal_pow]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_pow hAB gA _) (gD D)
    have bT3 : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsBoundedBy (embeddedNormalizedLaurentChart O l hA) ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (𝔞 ^ d * 𝔡 D) : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) * Submodule.span A {_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ 3}) (eD D) :=
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isBoundedBy_of_eq_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_mul g3 (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_span_singleton hAB (pow_ne_zero 3 (hμ0 D)))).1 (scaled_monomialVariable_sq_mem_embeddedNormalizedLaurentChart O l D)
        (mul_ne_zero (mul_ne_zero (hK0 (hl0 D)) (hμ0 D)) (hμ0 D))
        (by simp only [eD]; rw [map_mul, map_pow]; ring)
    have g4 : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator (embeddedNormalizedLaurentChart O l hA) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (𝔡 D ^ 2) : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r (t ^ d * l D) ^ 2) := by
      rw [ofIdeal_pow]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_pow hAB (gD D) 2
    have bT4 : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsBoundedBy (embeddedNormalizedLaurentChart O l hA) ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (𝔡 D ^ 2) : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) * Submodule.span A {_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ 4}) (eD D) :=
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isBoundedBy_of_eq_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_mul g4 (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_span_singleton hAB (pow_ne_zero 4 (hμ0 D)))).1
        (Subalgebra.mul_mem _ (scaled_monomialVariable_sq_mem_embeddedNormalizedLaurentChart O l D) (scaled_monomialVariable_mem_embeddedNormalizedLaurentChart O l hlO D))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (hK0 (hl0 D)) (hμ0 D)) (hμ0 D))
          (mul_ne_zero (hK0 (hl0 D)) (hμ0 D)))
        (by simp only [eD]; rw [map_mul, map_pow]; ring)
    unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_add_left (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_add_left (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_add_right bT1 gT2) bT3) bT4
  let eE : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r := (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r f ^ 1 * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r s ^ 1) * ∏ D, eD D
  have gE : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator (embeddedNormalizedLaurentChart O l hA) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ 1 * Sj ^ 1) 𝔞 𝔡 d) eE := by
    unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule
    rw [ofIdeal_mul, ofIdeal_pow, ofIdeal_pow]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_pow hAB gB 1) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_pow hAB gS 1)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_prod hAB _ _ _ gPD)
  have gAll : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.IsGoodGenerator (embeddedNormalizedLaurentChart O l hA) (Submodule.span A (Set.range cc)) (eE * (eE * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r s)) := by
    rw [hcc]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_mul gE (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.isGoodGenerator_mul gE gS)
  let GE : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r := ((single 0 f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ 1 * (single 0 s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ 1) *
    ∏ D, ((single 0 t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ (2 * d) * single (-(Pi.single D 1 : Fin r → ℤ)) 1)
  let G : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r := GE * (GE * single 0 s)
  have hG : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G = eE * (eE * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r s) := by
    simp only [G, GE, eE, eD, map_mul, map_pow, map_prod, laurentToMonomialFractionField_single_zero, laurentToMonomialFractionField_single_neg]
  have hE0 : eE ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hK0 hf0)) (pow_ne_zero _ (hK0 hs0)))
      (Finset.prod_ne_zero_iff.2 fun D _ => mul_ne_zero (pow_ne_zero _ (hK0 ht0)) (hμ0 D))
  have hG0 : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G ≠ 0 := by
    rw [hG]; exact mul_ne_zero hE0 (mul_ne_zero hE0 (hK0 hs0))
  rw [← hG] at gAll
  have hspan : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G ∈ Submodule.span (embeddedNormalizedLaurentChart O l hA) (Set.range cc) :=
    Submodule.span_le.2 (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.mem_span_of_mem_span_base hAB _ hx) gAll.2
  rcases (Submodule.mem_span_range_iff_exists_fun _).1 hspan with ⟨cB, hcB⟩
  have hex : ∀ i, ∃ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r y = (cB i : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) := fun i => mem_embeddedNormalizedLaurentChart.1 (cB i).2
  choose a ha hae using hex
  have hmul : ∀ x y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r, (∃ m, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree x m) → (∃ m, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree y m) →
      ∃ m, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (x * y) m := fun x y ⟨m, hm⟩ ⟨m', hm'⟩ => ⟨m + m', _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_mul hm hm'⟩
  have hsg : ∀ (n : Fin r → ℤ) (c : FractionRing A), ∃ m, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) m :=
    fun n c => ⟨n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single n c⟩
  have hpow : ∀ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (n : ℕ), (∃ m, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree x m) → ∃ m, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (x ^ n) m := by
    intro x n hx
    induction n with
    | zero => rw [pow_zero]; exact ⟨0, by rw [show (1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single 0 1 from rfl]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single 0 1⟩
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih hx
  have hprod : ∃ m, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (∏ D, ((single 0 t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ (2 * d) *
      single (-(Pi.single D 1 : Fin r → ℤ)) 1)) m := by
    refine Finset.prod_induction _ (fun x => ∃ m, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree x m) hmul ?_ fun D _ =>
      hmul _ _ (hpow _ _ (hsg 0 t)) (hsg _ 1)
    exact ⟨0, by rw [show (1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single 0 1 from rfl]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single 0 1⟩
  have hGE : ∃ m, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree GE m :=
    hmul _ _ (hmul _ _ (hpow _ _ (hsg 0 f)) (hpow _ _ (hsg 0 s))) hprod
  have hGh : ∃ m, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree G m := hmul _ _ hGE (hmul _ _ hGE (hsg 0 s))
  refine ⟨G, a, hG0, hGh, ha, fun i => mem_embeddedNormalizedLaurentChart.1 (gAll.1 (cc i) (Submodule.subset_span ⟨i, rfl⟩)), ?_⟩
  calc ∑ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (a i) * (cc i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G)⁻¹) = (∑ i, cB i • cc i) * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G)⁻¹ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show cB i • cc i = (cB i : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) * cc i from rfl, ← hae, mul_assoc]
    _ = 1 := by rw [hcB, mul_inv_cancel₀ hG0]

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.HomogeneousChartCovers
