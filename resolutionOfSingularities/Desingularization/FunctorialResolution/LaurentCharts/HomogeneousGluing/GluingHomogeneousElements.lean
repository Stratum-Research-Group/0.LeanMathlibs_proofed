import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.IntegralClosureOfSets
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.RatioSetMembership
import Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.RatioSetsAndVertexMonomials
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.PolynomialEmbedding
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingChainCharts
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingIntegralClosures
import Desingularization.FunctorialResolution.LaurentCharts.PolynomialityOfCharts
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingHomogeneousElements
universe u

section

open AlgebraicGeometry AddMonoidAlgebra

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_one : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) := ⟨0, 1, one_ne_zero, by rw [← AddMonoidAlgebra.one_def, map_one]⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_mul {x y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction x) (hy : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction y) : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (x * y) := by
  refine hx.elim fun n hn => hn.elim fun c hc => ?_
  refine hy.elim fun m hm => hm.elim fun c' hc' => ?_
  refine ⟨n + m, c * c', mul_ne_zero hc.1 hc'.1, ?_⟩
  rw [hc.2, hc'.2, ← map_mul, AddMonoidAlgebra.single_mul_single]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_inv {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction x) : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction x⁻¹ := by
  refine hx.elim fun n hn => hn.elim fun c hc => ⟨-n, c⁻¹, inv_ne_zero hc.1, ?_⟩
  have h := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.laurentToMonomialFractionField_monomialInverse (A := A) (r := r) c n hc.1
  rw [Ring.inverse_eq_inv'] at h
  rw [hc.2, ← h]
  rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_pow {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction x) (n : ℕ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_one
  | succ n ih => rw [pow_succ]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_mul ih hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.laurentToMonomialFractionField_injective : Function.Injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentEmbedding_injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_laurentVariable_mul

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.laurentToMonomialFractionField_single_ne_zero (n : Fin r → ℤ) {c : FractionRing A} (hc : c ≠ 0) : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single n c) ≠ 0 := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_single]
  refine mul_ne_zero ((map_ne_zero _).2 hc) fun h => ?_
  have h1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inverseMonomialHom A r (Multiplicative.ofAdd n) * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inverseMonomialHom A r (Multiplicative.ofAdd (-n)) = 1 := by
    rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_algebraMap {a : A} (ha : a ≠ 0) : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a) :=
  ⟨0, algebraMap A _ a, (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 ha,
    ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.laurentToMonomialFractionField_single_zero _).trans (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.fieldAlgebraMap_algebraMap a)).symm⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_monomialVariable (D : Fin r) : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable (A := A) (r := r) D) := by
  have h : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable (A := A) (r := r) D = (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate (K := FractionRing A) D))⁻¹ := by rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.laurentToMonomialFractionField_coordinate, inv_inv]
  rw [h]
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_inv ⟨_, 1, one_ne_zero, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_vertex {α : A} (hα : α ≠ 0) : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (_root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial (r := r) α) :=
  Finset.prod_induction _ _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (fun _ _ => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_mul) _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_one fun D _ =>
    _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_algebraMap (mul_ne_zero hα hα)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_monomialVariable D)

end

section

variable {k A : Type u} [Field k] [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.adjoinLaurentChart_subset_normalizedLaurentChart (O : Subalgebra k (FractionRing A)) (l : Fin r → FractionRing A) :
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l := fun x hx =>
  isIntegral_algebraMap (x := (⟨x, hx⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.image_normalizedLaurentChart_eq_integralClosure (O : Subalgebra k (FractionRing A)) (l : Fin r → FractionRing A) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l : Set _)) := by
  have e1 : (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) ∅ 1 0 := by
    ext x
    simp only [_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart, _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup, SetLike.mem_coe, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
    constructor
    · refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.isIntegral_trans_of_forall _ _ fun z hz => ?_
      have hz' : z ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪
          (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse 1 0) '' ∅) :=
        Algebra.subset_adjoin (Set.mem_union_left _ hz)
      exact isIntegral_algebraMap (x := (⟨z, hz'⟩ : Algebra.adjoin k _))
    · refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.isIntegral_trans_of_forall _ _ fun z hz => ?_
      have hz' := Algebra.adjoin_le (Set.union_subset (le_refl _)
        (by rw [Set.image_empty]; exact Set.empty_subset _)) hz
      exact isIntegral_algebraMap (x := (⟨z, hz'⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l))
  rw [e1, _root_.Desingularization.FunctorialResolution.LaurentCharts.image_normalizedGradedBlowup_eq k A r (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentEmbedding_injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_laurentVariable_mul) _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_laurentVariable_mul _ _ _ _ one_ne_zero,
    Set.image_empty, Set.union_empty]
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.setOf_isIntegral_adjoin_int_eq _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.image_normalizedLaurentChart_mono {O O' : Subalgebra k (FractionRing A)} (h : O ≤ O') (l : Fin r → FractionRing A) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l : Set _) := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.image_normalizedLaurentChart_eq_integralClosure, _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.image_normalizedLaurentChart_eq_integralClosure]
  have hg : _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O' l :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.union_subset_union_left _
      (Set.union_subset_union_left _ (Set.image_mono h))))
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSet_mono (Set.image_mono hg)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.image_adjoin_mem_integralClosure {S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {T : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)}
    (hk : ∀ a : k, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (algebraMap k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) a) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet T) (hS : ∀ x ∈ S, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet T) :
    ∀ x ∈ Algebra.adjoin k S, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet T := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap a => exact hk a
  | add x y _ _ hx hy => rw [map_add]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.add_mem_integralClosureSet hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet hx hy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.constant_mem_integralClosure_adjoin_inv {Of : Subalgebra k (FractionRing A)} {φ : FractionRing A} {T : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)}
    (hOf : ∀ x ∈ Of, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single 0 x) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet T) (hφ : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single 0 φ⁻¹) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet T) :
    ∀ x ∈ Algebra.adjoin k ((Of : Set (FractionRing A)) ∪ {φ⁻¹}), _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single 0 x) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet T := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact hOf x hx
    · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hφ
  | algebraMap a => exact hOf _ (Of.algebraMap_mem a)
  | add x y _ _ hx hy => rw [single_add, map_add]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.add_mem_integralClosureSet hx hy
  | mul x y _ _ hx hy =>
    have e : single (0 : Fin r → ℤ) (x * y) = single 0 x * single 0 y := by rw [single_mul_single, add_zero]
    rw [e, map_mul]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet hx hy

def _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.IsGluedChartGenerators (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (IS : Ideal A) (O : Subalgebra k (FractionRing A))
    (l : Fin r → FractionRing A) (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) : Prop :=
  Gn.Finite ∧ Gn.Nonempty ∧ (∀ g ∈ Gn, ∃ (n : Fin r → ℤ) (c : FractionRing A), c ≠ 0 ∧ g = single n c) ∧
  Gn ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l ∧
  (Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) ∧
  (∃ e : ℕ, ∀ a ∈ IS ^ e, single 0 (algebraMap A (FractionRing A) a) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn) ∧
  ∀ (n : Fin r → ℤ) (c : FractionRing A), single n c ∈ Gn → c ≠ 0 →
    _root_.Desingularization.FunctorialResolution.LaurentCharts.IsLinkedToSecondChart C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn c n) (fun D => (l D)⁻¹)

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_glued_chart_generators (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (𝔠 𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ)
    (hok : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsCompatibleChain (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d) IS C) (hhom : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousChain C)
    (c s α : A) (δ : Fin r → A) (Of : Subalgebra k (FractionRing A)) (φ : FractionRing A)
    (hc : c ≠ 0) (hs : s ≠ 0) (hα : α ≠ 0) (hδ : ∀ D, δ D ≠ 0) (hcm : c ∈ 𝔠) (hsm : s ∈ IS) (hαm : α ∈ 𝔞 ^ d)
    (hδm : ∀ D, δ D ∈ 𝔡 D) (hup : _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c s α δ ⊆ Of)
    (hlow : ∀ x ∈ Of, IsIntegral (Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c s α δ)) x) (hφ : φ ∈ Of)
    (hφ0 : φ ≠ 0) (O : Subalgebra k (FractionRing A)) (hO : O = Algebra.adjoin k ((Of : Set _) ∪ {φ⁻¹}))
    (l : Fin r → FractionRing A) (hl : ∀ D, l D = algebraMap A _ (δ D) / algebraMap A _ α) :
    ∃ Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r), _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.IsGluedChartGenerators C IS O l Gn := by
  classical
  have hKinj := IsFractionRing.injective A (FractionRing A)
  obtain ⟨V, hV⟩ : ∃ V, V = algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α := ⟨_, rfl⟩
  have hV0 : V ≠ 0 := hV ▸ mul_ne_zero (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_ne_zero hc) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.vertexMonomial_ne_zero hα)
  have hVH : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction V := hV ▸ _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_algebraMap hc) (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_vertex hα)
  obtain ⟨W0, hW0⟩ : ∃ W0, W0 = V * (V * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s) := ⟨_, rfl⟩
  have hW0ne : W0 ≠ 0 := hW0 ▸ mul_ne_zero hV0 (mul_ne_zero hV0 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_ne_zero hs))
  have hW0H : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction W0 := hW0 ▸ _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_mul hVH (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_mul hVH (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_algebraMap hs))
  have hsp := hok.1
  have hW0sp : W0 ∈ Submodule.span A (Set.range C.chartGenerator) := by
    rw [hsp, hW0, hV]
    exact Submodule.mul_mem_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_mul_vertexMonomial_mem_weightedMonomialSubmodule 𝔠 𝔞 𝔡 d hcm hαm)
      (Submodule.mul_mem_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_mul_vertexMonomial_mem_weightedMonomialSubmodule 𝔠 𝔞 𝔡 d hcm hαm) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_mem_coeIdeal hsm))
  let C' : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) := ⟨C.chartCount + 1, Fin.cons W0 C.chartGenerator, fun _ => 0, fun _ => Fin.elim0,
    fun _ => Fin.elim0, fun _ l => Fin.elim0 l⟩
  have hsp' : Submodule.span A (Set.range C'.chartGenerator) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) := by
    show Submodule.span A (Set.range (Fin.cons W0 C.chartGenerator : Fin (C.chartCount + 1) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) = _
    rw [Fin.range_cons, Submodule.span_insert_eq_span hW0sp, hsp]
  have hcc0 : C'.chartGenerator (0 : Fin (C.chartCount + 1)) = algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) 1 * ((algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α) *
      ((algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α) * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s)) := by
    show (Fin.cons W0 C.chartGenerator : Fin (C.chartCount + 1) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) 0 = _
    rw [Fin.cons_zero, map_one, one_mul, hW0, hV]
  have hccs : ∀ a : Fin C.chartCount, C'.chartGenerator a.succ = C.chartGenerator a := fun a => by
    show (Fin.cons W0 C.chartGenerator : Fin (C.chartCount + 1) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a.succ = _
    rw [Fin.cons_succ]
  have hY := _root_.Desingularization.FunctorialResolution.LaurentCharts.image_normalizedLaurentChart_eq_chartPart k A r 𝔠 𝔞 IS 𝔡 d C' hsp' (0 : Fin (C.chartCount + 1)) 1 c s α δ one_ne_zero hc hs hα hδ hcm hsm hαm
    hcc0 Of hup hlow
  have hT := _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomials_mem_firstChart A r 𝔠 𝔞 IS 𝔡 d C' hsp' (0 : Fin (C.chartCount + 1)) 1 c s α δ one_ne_zero hc hs hα hcm hsm hαm hδm hcc0
  have hle : Of ≤ O := by rw [hO]; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hφO : φ⁻¹ ∈ O := by rw [hO]; exact Algebra.subset_adjoin (Or.inr rfl)
  have hl' : l = fun D => algebraMap A _ (δ D) / algebraMap A _ α := funext hl
  subst hl'
  clear hl
  have hl0 : ∀ D, algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) α ≠ 0 := fun D =>
    div_ne_zero ((map_ne_zero_iff _ hKinj).2 (hδ D)) ((map_ne_zero_iff _ hKinj).2 hα)
  obtain ⟨t, ht⟩ : ∃ t : Fin r → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r, t = fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(2 • Pi.single D 1))
      ((algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) α)⁻¹)⁻¹) := ⟨_, rfl⟩
  have htH : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (t D) := fun D => by rw [ht]; exact ⟨_, _, inv_ne_zero (inv_ne_zero (hl0 D)), rfl⟩
  have ht0 : ∀ D, t D ≠ 0 := fun D => by rw [ht]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.laurentToMonomialFractionField_single_ne_zero _ (inv_ne_zero (inv_ne_zero (hl0 D)))
  have hTau : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) α)⁻¹) =
      (t D)⁻¹ := fun D => by
    refine eq_inv_of_mul_eq_one_left ?_
    simp only [ht]
    rw [← map_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial, single_mul_single, add_neg_cancel, inv_inv, inv_mul_cancel₀ (hl0 D),
      ← AddMonoidAlgebra.one_def, map_one]
  have hYP : ∀ X : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r),
      _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart X (fun D => (algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) α)⁻¹) =
        _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Set.range (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ ((X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
          (Set.range (fun D => (t D)⁻¹) ∪ Set.range t))) := fun X => by
    have e1 : (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (algebraMap A (FractionRing A) (δ D) /
        algebraMap A (FractionRing A) α)⁻¹)) = fun D => (t D)⁻¹ := funext hTau
    simp only [_root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart]
    rw [e1, ← ht, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.setOf_isIntegral_adjoin_eq, Set.union_assoc]
  have htX0 : ∀ D, t D ∈ C'.chartAlgebra (0 : Fin (C.chartCount + 1)) := fun D => by rw [ht]; exact hT D
  have hc0 : C'.chartGenerator (0 : Fin (C.chartCount + 1)) = W0 := by
    show (Fin.cons W0 C.chartGenerator : Fin (C.chartCount + 1) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) 0 = _
    rw [Fin.cons_zero]
  have hX0 : ((C'.chartAlgebra (0 : Fin (C.chartCount + 1)) : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ⊆
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Set.range (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ Set.range (fun a => C.chartGenerator a * W0⁻¹)) := by
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chart_eq_integralClosureSet C' (0 : Fin (C.chartCount + 1)), hc0]
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset (Set.union_subset (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl hx))
      (Set.union_subset (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl hx)) ?_))
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    cases a using Fin.cases with
    | zero =>
      show C'.chartGenerator 0 * Ring.inverse W0 ∈ _
      rw [hc0, Ring.inverse_eq_inv', mul_inv_cancel₀ hW0ne]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.one_mem_integralClosureSet _
    | succ a =>
      show C'.chartGenerator a.succ * Ring.inverse W0 ∈ _
      rw [hccs, Ring.inverse_eq_inv']; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr ⟨a, rfl⟩)
  have hY0 : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart Of (fun D => algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) α) :
      Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Set.range (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
        (((C'.chartAlgebra (0 : Fin (C.chartCount + 1)) : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ (Set.range (fun D => (t D)⁻¹) ∪ Set.range t))) :=
    hY.trans (hYP _)
  have hY0X : ∀ x ∈ C'.chartAlgebra (0 : Fin (C.chartCount + 1)), x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart Of (fun D => algebraMap A (FractionRing A) (δ D) /
      algebraMap A (FractionRing A) α) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := fun x hx => by
    rw [hY0]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr (Or.inl hx))
  set Rt := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O (fun D => algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) α) :
    Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) with hRtdef
  have hmono := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.image_normalizedLaurentChart_mono (r := r) hle (fun D => algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) α)
  have hRtic : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet Rt ⊆ Rt := by rw [hRtdef, _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.image_normalizedLaurentChart_eq_integralClosure]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSet_idem _
  have hmemR : ∀ x, x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O (fun D => algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) α) ↔
      _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x ∈ Rt := fun x => (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.laurentToMonomialFractionField_injective.mem_set_image).symm
  obtain ⟨φ', hφ'⟩ : ∃ φ', φ' = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single 0 φ) := ⟨_, rfl⟩
  have hφ'inv : φ'⁻¹ = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single 0 φ⁻¹) := by
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [hφ', ← map_mul, single_mul_single, add_zero, inv_mul_cancel₀ hφ0, ← AddMonoidAlgebra.one_def, map_one]
  have hφ'0 : φ' ≠ 0 := hφ' ▸ _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.laurentToMonomialFractionField_single_ne_zero _ hφ0
  have hφ'H : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction φ' := ⟨0, φ, hφ0, hφ'⟩
  have hOfY : ∀ x ∈ Of, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single 0 x) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart Of (fun D => algebraMap A (FractionRing A) (δ D) /
      algebraMap A (FractionRing A) α) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := fun x hx =>
    ⟨_, _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.adjoinLaurentChart_subset_normalizedLaurentChart _ _ (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩)))), rfl⟩
  have hY0Sg : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart Of (fun D => algebraMap A (FractionRing A) (δ D) /
      algebraMap A (FractionRing A) α) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ⊆
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Set.range (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ Set.range (fun a => C.chartGenerator a * W0⁻¹) ∪
        (Set.range (fun D => (t D)⁻¹) ∪ Set.range t)) := by
    rw [hY0]
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset (Set.union_subset (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (Or.inl hx)))
      (Set.union_subset (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSet_mono Set.subset_union_left (hX0 hx))
        (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr hx))))
  have hRtSg : Rt ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Set.range (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ Set.range (fun a => C.chartGenerator a * W0⁻¹) ∪
      (Set.range (fun D => (t D)⁻¹) ∪ Set.range t) ∪ {φ'⁻¹}) := by
    rw [hRtdef, _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.image_normalizedLaurentChart_eq_integralClosure]
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset ?_
    rintro _ ⟨x, hx, rfl⟩
    have hOfS : ∀ y ∈ Of, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single 0 y) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Set.range (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
        Set.range (fun a => C.chartGenerator a * W0⁻¹) ∪ (Set.range (fun D => (t D)⁻¹) ∪ Set.range t) ∪ {φ'⁻¹}) :=
      fun y hy => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSet_mono Set.subset_union_left (hY0Sg (hOfY y hy))
    have hgen : ∀ z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart Of (fun D => algebraMap A (FractionRing A) (δ D) /
        algebraMap A (FractionRing A) α), _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Set.range (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
          Set.range (fun a => C.chartGenerator a * W0⁻¹) ∪ (Set.range (fun D => (t D)⁻¹) ∪ Set.range t) ∪ {φ'⁻¹}) :=
      fun z hz => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSet_mono Set.subset_union_left (hY0Sg ⟨z, _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.adjoinLaurentChart_subset_normalizedLaurentChart _ _ hz, rfl⟩)
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.image_adjoin_mem_integralClosure (fun a => hOfS _ (Of.algebraMap_mem a)) (fun z hz => ?_) x hx
    rcases hz with ((hz | hz) | hz) | hz
    · obtain ⟨y, hy, rfl⟩ := hz
      have hy' : y ∈ Algebra.adjoin k ((Of : Set (FractionRing A)) ∪ {φ⁻¹}) := by rw [← hO]; exact hy
      refine _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.constant_mem_integralClosure_adjoin_inv hOfS ?_ y hy'
      rw [← hφ'inv]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr rfl)
    · exact hgen z (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr hz))))
    · exact hgen z (Algebra.subset_adjoin (Or.inl (Or.inr hz)))
    · exact hgen z (Algebra.subset_adjoin (Or.inr hz))
  have hφ'R : φ'⁻¹ ∈ Rt := by
    rw [hφ'inv]
    exact ⟨_, _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.adjoinLaurentChart_subset_normalizedLaurentChart _ _ (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨_, hφO, rfl⟩)))), rfl⟩
  have hφ'Y : φ' ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart Of (fun D => algebraMap A (FractionRing A) (δ D) /
      algebraMap A (FractionRing A) α) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := by rw [hφ']; exact hOfY φ hφ
  have hφ'Sg := hY0Sg hφ'Y
  have H : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingHypotheses C Rt W0 :=
    { integrallyClosed := hRtic
      algebraMap_mem := fun a => hmono (by rw [hY0]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl ⟨a, rfl⟩))
      denominator_ne_zero := hW0ne
      denominator_mem_span := hW0sp
      centre_ne_zero := fun i => (hok.2.1 i).ne_zero
      ratio_mem := fun a => hmono (hY0X _ (by
        have h := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.centre_ratio_mem_chart C' (0 : Fin (C.chartCount + 1)) a.succ
        rw [hccs, hc0] at h
        exact h))
      generator_mem_chart := fun i l => (hok.2.2.1 i l).1
      generator_ne_zero := fun i l => nonZeroDivisors.ne_zero (hok.2.2.1 i l).2
      span_generators_eq := hok.2.2.2.2.2.2.2.1 }
  have hg := fun j => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_generator H t ht0 (fun D => hX0 (htX0 D)) (fun D => hmono (by
      rw [hY0]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr (Or.inr (Or.inl ⟨D, rfl⟩))))) hφ'0 hφ'Sg hφ'R hRtSg _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_one
    (fun _ _ => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_mul) (fun _ => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_inv) hW0H hhom.1 htH hφ'H j
  choose g hgH hgX hgR hgsub hgt using hg
  obtain ⟨M, hM⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_threshold_mem_gluedModule H
  have hGlH : ∀ p, ∃ (n : Fin r → ℤ) (c : FractionRing A), c ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.scaledGenerator C W0 M p = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single n c) :=
    fun p => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_pow (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_mul (hhom.1 _) (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_inv hW0H)) _) (hhom.2.1 _ _)
  choose nf cf hcf using hGlH
  have hNY : ∀ x, x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O (fun D => algebraMap A (FractionRing A) (δ D) /
      algebraMap A (FractionRing A) α)) ↔ _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.gluedModule C Rt := fun x => Iff.and (hmemR x) Iff.rfl
  have hspan : (Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O (fun D => algebraMap A (FractionRing A) (δ D) /
      algebraMap A (FractionRing A) α)) (Set.range (fun p => single (nf p) (cf p))) :
        Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O (fun D => algebraMap A (FractionRing A) (δ D) /
      algebraMap A (FractionRing A) α)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hx
      refine (hNY x).2 ?_
      have e : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x = ∑ p, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (b p) * _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.scaledGenerator C W0 M p := by
        rw [← hb, map_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        show _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r ((b p : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * single (nf p) (cf p)) = _
        rw [map_mul, ← (hcf p).2]
      rw [e]
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.sum_mul_mem_gluedModule H _ _ (fun p => hM p.1 p.2 (M + 1) (Nat.le_succ M)) fun p => (hmemR _).1 (b p).2
    · intro hx
      obtain ⟨b, hb, hs⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_sum_eq_of_mem_gluedModule H M ((hNY x).1 hx)
      have hb' : ∀ p, ∃ y, y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O (fun D => algebraMap A (FractionRing A) (δ D) /
          algebraMap A (FractionRing A) α) ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r y = b p := fun p => hb p
      choose bb hbb hbe using hb'
      have e : x = ∑ p, bb p * single (nf p) (cf p) := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.laurentToMonomialFractionField_injective (by
        rw [map_sum, ← hs]
        exact Finset.sum_congr rfl fun p _ => by rw [map_mul, hbe p, ← (hcf p).2])
      show x ∈ Submodule.span _ _
      rw [e]
      exact Submodule.sum_mem _ fun p _ =>
        Submodule.smul_mem _ (⟨bb p, hbb p⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O _) (Submodule.subset_span ⟨p, rfl⟩)
  have hTR : Set.range (fun D => (t D)⁻¹) ∪ Set.range t ⊆ Rt := fun y hy =>
    hmono (by rw [hY0]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr (Or.inr hy)))
  refine ⟨Set.range (fun p => single (nf p) (cf p)), Set.finite_range _, ?_, ?_, ?_, hspan, ?_, ?_⟩
  · have hmc : 0 < C.chartCount := by
      by_contra h0
      have hE : IsEmpty (Fin C.chartCount) := by rw [Nat.eq_zero_of_not_pos h0]; infer_instance
      rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hW0sp
      exact hW0ne hW0sp
    obtain ⟨e, he⟩ := hok.2.2.2.2.2.1
    have hmn : 0 < C.centerCount ⟨0, hmc⟩ := by
      by_contra h0
      have hE : IsEmpty (Fin (C.centerCount ⟨0, hmc⟩)) := by rw [Nat.eq_zero_of_not_pos h0]; infer_instance
      have h1 := he ⟨0, hmc⟩ (s ^ e) (Ideal.pow_mem_pow hsm e)
      rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h1
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_ne_zero (pow_ne_zero e hs) h1
    exact ⟨_, ⟨⟨⟨0, hmc⟩, ⟨0, hmn⟩⟩, rfl⟩⟩
  · rintro _ ⟨p, rfl⟩; exact ⟨nf p, cf p, (hcf p).1, rfl⟩
  · rintro _ ⟨p, rfl⟩
    refine (hmemR _).2 ?_
    rw [← (hcf p).2]
    exact (hM p.1 p.2 (M + 1) (Nat.le_succ M)).1
  · obtain ⟨e, he⟩ := hok.2.2.2.2.2.1
    refine ⟨e, fun a ha => ?_⟩
    have hmem : single 0 (algebraMap A (FractionRing A) a) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O (fun D =>
        algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) α)) := by
      refine (hNY _).2 ?_
      rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.laurentToMonomialFractionField_single_zero, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.fieldAlgebraMap_algebraMap]
      refine ⟨H.algebraMap_mem a, fun i => ?_⟩
      obtain ⟨z, hz, hsum⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mem_span_range_iff_exists_sum.1 (he i a ha)
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mem_span_range_iff_exists_sum.2 ⟨z, fun m => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chart_subset_chartWithBase i (hz m), hsum⟩
    rw [← SetLike.mem_coe, hspan]
    exact hmem
  · intro n c0 hn hc0
    obtain ⟨p, hp⟩ := hn
    obtain ⟨j, m⟩ := p
    have hinv : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c0 n) = Ring.inverse (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.scaledGenerator C W0 M ⟨j, m⟩) := by
      rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.laurentToMonomialFractionField_monomialInverse c0 n hc0, ← hp, ← (hcf ⟨j, m⟩).2]
    refine ⟨j, m, g j, hgH j, _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chart_subset_refinedChart C j m (hgX j), ?_, fun D => by
      have h := hgt j D
      rw [ht] at h
      exact Algebra.adjoin_mono (Set.union_subset_union_left _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.chart_subset_refinedChart C j m)) h⟩
    show _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' _ = _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart _ (fun D => (algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) α)⁻¹)
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.image_normalizedGradedBlowup_eq k A r (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentEmbedding_injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_laurentVariable_mul) _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_laurentVariable_mul _ _ _ _ hc0, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.setOf_isIntegral_adjoin_int_eq, hYP]
    have hset : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O (fun D => algebraMap A (FractionRing A) (δ D) /
        algebraMap A (FractionRing A) α) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪
        (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c0 n) '' Set.range (fun p => single (nf p) (cf p))) =
        Rt ∪ (fun y => y * Ring.inverse (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.scaledGenerator C W0 M ⟨j, m⟩)) '' Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.scaledGenerator C W0 M) := by
      rw [Set.image_union, Set.image_image, ← Set.range_comp, ← Set.range_comp]
      congr 1
      congr 1
      funext q
      simp only [Function.comp_apply]
      rw [map_mul, hinv, ← (hcf q).2]
    rw [hset]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.refinedChart_eq_adjoin H hM j m _ hTR (hgR j) (hgsub j)

end

end

end Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingHomogeneousElements
