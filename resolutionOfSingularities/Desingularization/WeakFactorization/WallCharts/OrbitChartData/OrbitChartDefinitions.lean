import Desingularization.WeakFactorization.WallCharts.OrbitPoint.LocalAlgebras
import Desingularization.WeakFactorization.WallCharts.ProofOfSmoothnessCriterion
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates Desingularization.WeakFactorization
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

section
variable (F : GradedExtension k K L) {n : ℕ} (ω : Fin n → ℤ) (g : Fin n → Lˣ)

noncomputable def generatorMonomial (m : Fin n → ℤ) : Lˣ := ∏ j, g j ^ m j

theorem generatorMonomial_add (m m' : Fin n → ℤ) : generatorMonomial g (m + m') = generatorMonomial g m * generatorMonomial g m' := by
  simp [generatorMonomial, zpow_add, Finset.prod_mul_distrib]

theorem generatorMonomial_zero : generatorMonomial g 0 = 1 := by simp [generatorMonomial]

variable {F ω g} in
theorem hasWeight_generatorMonomial (hg : ∀ j, Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement (ω j) (g j : L)) (m : Fin n → ℤ) :
    Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement (∑ j, ω j * m j) (generatorMonomial g m : L) := by
  have hμ := Desingularization.SemistableReduction.BallFamilies.WeightGrading.ne_zero_of_transcendental F.embedding F.gradingElement F.transcendental
  unfold generatorMonomial; push_cast
  have := Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.hasMuWeight_prod F.embedding hμ Finset.univ (fun j => m j * ω j) (fun j => (g j : L) ^ m j)
    (fun j _ => Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.hasMuWeight_zpow F.embedding hμ (hg j) (m j))
  simpa [mul_comm] using this

variable (hg : ∀ j, Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement (ω j) (g j : L))

noncomputable def baseMonomial (m : Fin n → ℤ) : K := Classical.choose (hasWeight_generatorMonomial hg m)

theorem embedding_baseMonomial_mul (m : Fin n → ℤ) : F.embedding (baseMonomial F ω g hg m) * F.gradingElement ^ (∑ j, ω j * m j) = generatorMonomial g m :=
  (Classical.choose_spec (hasWeight_generatorMonomial hg m)).symm

theorem baseMonomial_ne_zero (m : Fin n → ℤ) : baseMonomial F ω g hg m ≠ 0 := by
  intro h
  have := embedding_baseMonomial_mul F ω g hg m
  rw [h, map_zero, zero_mul] at this
  exact (generatorMonomial g m).ne_zero this.symm

theorem baseMonomial_add (m m' : Fin n → ℤ) : baseMonomial F ω g hg (m + m') = baseMonomial F ω g hg m * baseMonomial F ω g hg m' := by
  have hμ := Desingularization.SemistableReduction.BallFamilies.WeightGrading.ne_zero_of_transcendental F.embedding F.gradingElement F.transcendental
  apply F.embedding.toRingHom.injective
  have h1 := embedding_baseMonomial_mul F ω g hg (m + m')
  have h2 := embedding_baseMonomial_mul F ω g hg m
  have h3 := embedding_baseMonomial_mul F ω g hg m'
  rw [generatorMonomial_add, Units.val_mul, ← h2, ← h3] at h1
  have hs : (∑ j, ω j * (m + m') j) = (∑ j, ω j * m j) + ∑ j, ω j * m' j := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by simp [mul_add]
  rw [hs, zpow_add₀ hμ] at h1
  have hp : F.gradingElement ^ (∑ j, ω j * m j) * F.gradingElement ^ (∑ j, ω j * m' j) ≠ 0 := by
    apply mul_ne_zero <;> exact zpow_ne_zero _ hμ
  show F.embedding (baseMonomial F ω g hg (m + m')) = F.embedding (baseMonomial F ω g hg m * baseMonomial F ω g hg m')
  rw [map_mul]
  apply mul_right_cancel₀ hp
  rw [h1]; ring

theorem baseMonomial_zero : baseMonomial F ω g hg 0 = 1 := by
  apply F.embedding.toRingHom.injective
  have := embedding_baseMonomial_mul F ω g hg 0
  simp only [generatorMonomial_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zpow_zero, mul_one, Units.val_one] at this
  show F.embedding _ = F.embedding 1
  rw [this, map_one]

noncomputable def monomialHom : Multiplicative (Fin n → ℤ) →* Kˣ where
  toFun m := Units.mk0 (baseMonomial F ω g hg (Multiplicative.toAdd m)) (baseMonomial_ne_zero F ω g hg _)
  map_one' := Units.ext (baseMonomial_zero F ω g hg)
  map_mul' m m' := Units.ext (by simp [baseMonomial_add])

noncomputable def chartOfWeights (R0 : Subalgebra k K) (ns nv : ℕ) (hs : ns ≤ nv) (hv : nv ≤ n) : ToricChart k K where
  center := R0
  dim := n
  numBoundaryCoords := ns
  numPolynomialCoords := nv
  numBoundaryCoords_le := hs
  hv := hv
  coordWeight := ω
  monomialHom := monomialHom F ω g hg

theorem chartOfWeights_monomial (R0 : Subalgebra k K) (ns nv : ℕ) (hs : ns ≤ nv) (hv : nv ≤ n) (m : Fin n → ℤ) :
    F.embedding ((chartOfWeights F ω g hg R0 ns nv hs hv).monomial m) * F.gradingElement ^ (chartOfWeights F ω g hg R0 ns nv hs hv).weight m = generatorMonomial g m :=
  embedding_baseMonomial_mul F ω g hg m

end

structure OrbitChartData {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (F : GradedExtension k K L) (Wd : Wall F Y I) (R0 : Subalgebra k K)
    (o : OrbitPoint F Wd R0) where
  numCoords : ℕ
  numBoundaryCoords : ℕ
  numNonunitCoords : ℕ
  numBoundaryCoords_le : numBoundaryCoords ≤ numNonunitCoords
  numNonunitCoords_le : numNonunitCoords ≤ numCoords
  numCoords_le_succ : numCoords ≤ numNonunitCoords + 1
  weights : Fin numCoords → ℤ
  coordGenerators : Fin numCoords → Lˣ
  hasWeight_coordGenerators : ∀ j, Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement (weights j) (coordGenerators j : L)
  coordGenerators_mem : ∀ j, (coordGenerators j : L) ∈ o.localAlgebra
  isUnitIn_coordGenerators : ∀ j : Fin numCoords, numNonunitCoords ≤ (j : ℕ) → _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (coordGenerators j : L)
  not_isUnitIn_coordGenerators : ∀ j : Fin numCoords, (j : ℕ) < numNonunitCoords → ¬ _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (coordGenerators j : L)
  weights_ne_zero_of_le : ∀ j : Fin numCoords, numNonunitCoords ≤ (j : ℕ) → weights j ≠ 0
  exists_weight_combination_of_isUnitIn : ∀ (x : L) (w : ℤ), _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra x → Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement w x →
    ∃ m : Fin numCoords → ℤ, (∀ j : Fin numCoords, (j : ℕ) < numNonunitCoords → m j = 0) ∧ ∑ j, weights j * m j = w
  numResidueCoords : ℕ
  residueCoords : Fin numResidueCoords → K
  residueCoords_mem_nonunits : ∀ j, residueCoords j ∈ _root_.Desingularization.LogRegularModels.nonUnits R0
  nonunits_eq_span : _root_.Desingularization.LogRegularModels.nonUnits o.localAlgebra = _root_.Desingularization.LogRegularModels.spanIn o.localAlgebra ({f | ∃ j : Fin numCoords, (j : ℕ) < numNonunitCoords ∧ f = (coordGenerators j : L)} ∪ Set.range (fun j => F.embedding (residueCoords j)))
  radical_divisor_eq : _root_.Desingularization.LogRegularModels.radical o.localAlgebra (Wd.boundary o.localAlgebra) = _root_.Desingularization.LogRegularModels.radical o.localAlgebra {∏ j ∈ Finset.univ.filter (fun j : Fin numCoords => (j : ℕ) < numBoundaryCoords), (coordGenerators j : L)}
  weight_not_mem_unitWeights : ∀ j : Fin numCoords, numBoundaryCoords ≤ (j : ℕ) → (j : ℕ) < numNonunitCoords → weights j ≠ 0 ∧
    ∀ m : Fin numCoords → ℤ, (∀ i : Fin numCoords, (i : ℕ) < numNonunitCoords → m i = 0) → ∑ i, weights i * m i ≠ weights j
  trdeg_add_one_eq : ∀ (d : ℕ) (W : Fin d → K), _root_.Desingularization.LogRegularModels.IsResidueTranscendenceBasis R0 W → Desingularization.SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate.IsResidueSeparating R0 W →
    Algebra.trdeg k K + 1 = ((numCoords + numResidueCoords + d : ℕ) : Cardinal)

noncomputable def OrbitChartData.chart {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {F : GradedExtension k K L} {Wd : Wall F Y I}
    {R0 : Subalgebra k K} {o : OrbitPoint F Wd R0} (cd : OrbitChartData F Wd R0 o) : ToricChart k K :=
  chartOfWeights F cd.weights cd.coordGenerators cd.hasWeight_coordGenerators R0 cd.numBoundaryCoords cd.numNonunitCoords cd.numBoundaryCoords_le cd.numNonunitCoords_le

def OrbitChartDataIsChart (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Prop :=
  ∀ {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L) {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (Wd : Wall F Y I) (R0 : Subalgebra k K) (o : OrbitPoint F Wd R0) (cd : OrbitChartData F Wd R0 o),
    cd.chart.IsChartAt F Wd R0

end Desingularization.WeakFactorization.WallCharts
