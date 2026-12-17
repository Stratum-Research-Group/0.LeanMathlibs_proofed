import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.RatioSetsAndVertexMonomials
universe u

section

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial (α : A) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r := ∏ D, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (α * α) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D

def _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet (𝔠 𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) (h c s α : A) (δ : Fin r → A) :
    Set (FractionRing A) :=
  {z | z = (algebraMap A (FractionRing A) h)⁻¹} ∪
  {z | ∃ y ∈ 𝔠, z = algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) c} ∪
  {z | ∃ y ∈ IS, z = algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) s} ∪
  {z | ∃ (_ : Fin r), ∃ y ∈ 𝔞 ^ d, z = algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) α} ∪
  {z | ∃ D, ∃ y ∈ 𝔡 D, z = algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) (δ D)}

end

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.isIntegral_trans_of_forall {R₁ R₂ L : Type*} [CommRing R₁] [CommRing R₂] [CommRing L] [Algebra R₁ L] [Algebra R₂ L]
    (S : Subalgebra R₁ L) (T : Subalgebra R₂ L) (hST : ∀ x ∈ S, IsIntegral T x) {y : L} (hy : IsIntegral S y) :
    IsIntegral T y := by
  let ψ : S →+* integralClosure T L := (algebraMap S L).codRestrict (integralClosure T L) fun x => hST x x.2
  have h1 : IsIntegral (integralClosure T L) y :=
    IsIntegral.map_of_comp_eq ψ (RingHom.id L) (RingHom.ext fun _ => rfl) hy
  let C := integralClosure T L
  letI aRC : Algebra T C := C.algebra
  letI aCL : Algebra C L := C.toAlgebra
  let aRL : Algebra T L := T.toAlgebra
  letI : @IsScalarTower T C L aRC.toSMul aCL.toSMul aRL.toSMul :=
    @IsScalarTower.of_algebraMap_eq T C L T.toCommSemiring C.toCommSemiring inferInstance
      aRC aCL aRL (fun _ => rfl)
  letI : Algebra.IsIntegral T C := integralClosure.algebraIsIntegral
  exact isIntegral_trans (R := T) (A := C) y h1

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.fieldAlgebraMap_algebraMap (a : A) : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r (algebraMap A (FractionRing A) a) = algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField, IsFractionRing.lift_algebraMap, IsScalarTower.algebraMap_apply A (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)]
  rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.fieldAlgebraMap_div (y c : A) : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r (algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) c) =
    algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) y * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c)⁻¹ := by
  rw [map_div₀, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.fieldAlgebraMap_algebraMap, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.fieldAlgebraMap_algebraMap, div_eq_mul_inv]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_ne_zero {a : A} (ha : a ≠ 0) : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a ≠ 0 := fun h0 =>
  ha (IsFractionRing.injective A (FractionRing A)
    ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r).injective (by rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.fieldAlgebraMap_algebraMap, h0, map_zero, map_zero])))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.laurentToMonomialFractionField_single_zero (x : FractionRing A) : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (AddMonoidAlgebra.single 0 x) = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r x := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_single, ofAdd_zero, map_one, mul_one]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.inverseMonomialHom_single_support (D : Fin r) (n : Fin r → ℤ) (hn : ∀ D', D' ≠ D → n D' = 0) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inverseMonomialHom A r (Multiplicative.ofAdd n) = (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)⁻¹ ^ (n D) := by
  show ∏ D', (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D')⁻¹ ^ (n D') = _
  exact Finset.prod_eq_single D (fun D' _ h => by rw [hn D' h, zpow_zero]) (fun h => absurd (Finset.mem_univ D) h)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.laurentToMonomialFractionField_coordinate (D : Fin r) : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate (K := FractionRing A) D) = (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)⁻¹ := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_single, map_one, one_mul, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.inverseMonomialHom_single_support D _ (fun D' h => Pi.single_eq_of_ne h _), Pi.single_eq_same, zpow_one]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.laurentToMonomialFractionField_inverseSquareMonomial (D : Fin r) (c : FractionRing A) : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D c) = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r c * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ 2 := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_single, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.inverseMonomialHom_single_support D _ (fun D' h => by simp [Pi.single_eq_of_ne h])]
  simp

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.laurentToMonomialFractionField_weightTwoMonomial (D : Fin r) (c : FractionRing A) : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D c) = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r c * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)⁻¹ ^ 2 := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_single, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.inverseMonomialHom_single_support D _ (fun D' h => by simp [Pi.single_eq_of_ne h])]
  simp

end

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule (T : Subring (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hT : ∀ a : A, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a ∈ T) (g : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) where
  carrier := {x | x * g⁻¹ ∈ T}
  add_mem' {x y} hx hy := by
    show (x + y) * g⁻¹ ∈ T
    rw [add_mul]; exact T.add_mem hx hy
  zero_mem' := by
    show (0 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) * g⁻¹ ∈ T
    rw [zero_mul]; exact T.zero_mem
  smul_mem' a x hx := by
    show (a • x) * g⁻¹ ∈ T
    rw [Algebra.smul_def, mul_assoc]; exact T.mul_mem (hT a) hx

section
variable (T : Subring (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hT : ∀ a : A, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a ∈ T)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule_mul_le (g g' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule T hT g * _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule T hT g' ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule T hT (g * g') :=
  Submodule.mul_le.2 fun x hx y hy => by
    show x * y * (g * g')⁻¹ ∈ T
    rw [mul_inv, show x * y * (g⁻¹ * g'⁻¹) = x * g⁻¹ * (y * g'⁻¹) by ring]
    exact T.mul_mem hx hy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule_mono {g g' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hg : g ≠ 0) (hgg : g * g'⁻¹ ∈ T) : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule T hT g ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule T hT g' := fun x hx => by
  show x * g'⁻¹ ∈ T
  have e : x * g⁻¹ * (g * g'⁻¹) = x * g'⁻¹ := by
    rw [mul_assoc x, ← mul_assoc g⁻¹, inv_mul_cancel₀ hg, one_mul]
  rw [← e]
  exact T.mul_mem hx hgg

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.coeIdeal_le_ratioSubmodule (I : Ideal A) (g : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (h : ∀ y ∈ I, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) y * g⁻¹ ∈ T) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal I ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule T hT g := by
  rintro _ ⟨y, hy, rfl⟩
  exact h y hy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.coeIdeal_mul (I J : Ideal A) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (I * J) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal I * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal J :=
  Submodule.map_mul I J (Algebra.ofId A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.coeIdeal_mul_le_ratioSubmodule (I J : Ideal A) (g g' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (hI : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal I ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule T hT g) (hJ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal J ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule T hT g') :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (I * J) ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule T hT (g * g') := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.coeIdeal_mul]
  exact (mul_le_mul' hI hJ).trans (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule_mul_le T hT g g')

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.span_singleton_le_ratioSubmodule (x g : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (h : x * g⁻¹ ∈ T) : Submodule.span A {x} ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule T hT g :=
  (Submodule.span_singleton_le_iff_mem _ _).2 h

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.prod_le_ratioSubmodule_prod (N : Fin r → Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (g : Fin r → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (h : ∀ D, N D ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule T hT (g D))
    (s : Finset (Fin r)) : ∏ D ∈ s, N D ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule T hT (∏ D ∈ s, g D) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Submodule.one_eq_span]
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.span_singleton_le_ratioSubmodule T hT _ _ ?_
    rw [inv_one, mul_one]; exact T.one_mem
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (mul_le_mul' (h a) ih).trans (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule_mul_le T hT _ _)

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.prod_mem_prod_submodule (N : Fin r → Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (f : Fin r → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (h : ∀ D, f D ∈ N D)
    (s : Finset (Fin r)) : ∏ D ∈ s, f D ∈ ∏ D ∈ s, N D := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Submodule.one_eq_span]
    exact Submodule.subset_span rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Submodule.mul_mem_mul (h a) ih

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_mem_coeIdeal {I : Ideal A} {y : A} (hy : y ∈ I) : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) y ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) I :=
  Submodule.mem_map_of_mem hy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.prod_update_eq (g : Fin r → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (hg : ∀ D, g D ≠ 0) (D0 : Fin r) (z : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) :
    ∏ D, Function.update g D0 z D = z * (g D0)⁻¹ * ∏ D, g D := by
  rw [Finset.prod_update_of_mem (Finset.mem_univ D0), ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ D0),
    Finset.sdiff_singleton_eq_erase]
  field_simp [hg D0]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.mul_mem_pow_two_mul {𝔞 : Ideal A} {d : ℕ} {α y : A} (hα : α ∈ 𝔞 ^ d) (hy : y ∈ 𝔞 ^ d) : α * y ∈ 𝔞 ^ (2 * d) := by
  rw [two_mul, pow_add]; exact Ideal.mul_mem_mul hα hy

end

end

end Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.RatioSetsAndVertexMonomials
