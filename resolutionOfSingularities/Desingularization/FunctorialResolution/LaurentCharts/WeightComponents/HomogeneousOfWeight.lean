import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.KaehlerRank.PolynomialWeightSplitting
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonicRoots
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.PolynomialEmbedding
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneityConditions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.HomogeneousOfWeight
universe u

section

open AddMonoidAlgebra

noncomputable section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.embedding_injective : Function.Injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentEmbedding_injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_laurentVariable_mul

open Classical in
def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.toLaurent (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r :=
  if h : x ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) then h.choose else 0

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.embedding_toLaurent {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (h : x ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r)) : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.toLaurent x) = x := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.toLaurent
  rw [dif_pos h]
  exact h.choose_spec

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.toLaurent_embedding (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.toLaurent (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r y) = y :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.embedding_injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.embedding_toLaurent ⟨y, rfl⟩)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component (n : Fin r → ℤ) (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single n ((_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.toLaurent x).coeff n))

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (n : Fin r → ℤ) : Prop := ∃ c : FractionRing A, x = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single n c)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_embedding (n : Fin r → ℤ) (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r y) = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single n (y.coeff n)) := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.toLaurent_embedding]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_component (n : Fin r → ℤ) (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n x) n := ⟨_, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.mem_range_of_isHomogeneousOfWeight {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} {n : Fin r → ℤ} (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight x n) : x ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) :=
  h.elim fun _ hc => ⟨_, hc.symm⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_zero (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight (0 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) n := ⟨0, by rw [single_zero, map_zero]⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_add {x y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} {n : Fin r → ℤ} (hx : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight x n) (hy : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight y n) : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight (x + y) n :=
  hx.elim fun c hc => hy.elim fun d hd => ⟨c + d, by rw [hc, hd, ← map_add, single_add]⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_mul {x y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} {n m : Fin r → ℤ} (hx : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight x n) (hy : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight y m) : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight (x * y) (n + m) :=
  hx.elim fun c hc => hy.elim fun d hd => ⟨c * d, by rw [hc, hd, ← map_mul, single_mul_single]⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_algebraMap (a : A) : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a) 0 := by
  refine ⟨algebraMap A (FractionRing A) a, ?_⟩
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant]
  rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_smul {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} {n : Fin r → ℤ} (a : A) (hx : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight x n) : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight (a • x) n := by
  rw [Algebra.smul_def]
  simpa using _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_algebraMap (r := r) a) hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_of_isHomogeneousOfWeight {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} {m : Fin r → ℤ} (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight x m) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n x = if n = m then x else 0 := by
  refine h.elim fun c hc => ?_
  rw [hc, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_embedding, coeff_single]
  by_cases hn : n = m
  · subst hn
    rw [if_pos rfl, Finsupp.single_eq_same]
  · rw [if_neg hn, Finsupp.single_apply, if_neg (Ne.symm hn), single_zero, map_zero]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_add {x y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : x ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r)) (hy : y ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r)) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n (x + y) = _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n x + _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n y := by
  refine hx.elim fun a ha => hy.elim fun b hb => ?_
  rw [← ha, ← hb, ← map_add, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_embedding, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_embedding, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_embedding, ← map_add, coeff_add, Finsupp.add_apply, single_add]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) : Finset (Fin r → ℤ) := (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.toLaurent x).coeff.support

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.sum_component {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : x ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r)) : ∑ n ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights x, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n x = x := by
  conv_rhs => rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.embedding_toLaurent hx, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_component (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.toLaurent x), map_sum]
  rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_eq_zero_of_not_mem {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} {n : Fin r → ℤ} (hn : n ∉ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights x) : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n x = 0 := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component
  rw [Finsupp.notMem_support_iff.1 hn, single_zero, map_zero]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_mul_homogeneous {f x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} {m : Fin r → ℤ} (hf : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight f m) (hx : x ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r))
    (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component (n + m) (f * x) = _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n x * f := by
  refine hf.elim fun c hc => hx.elim fun b hb => ?_
  rw [hc, ← hb, ← map_mul, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_embedding, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_embedding, ← map_mul, single_mul_single, mul_comm (single m c) b,
    coeff_mul_single_apply, add_neg_cancel_right]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.algebraMap_monomial (a : Fin r →₀ ℕ) (c : A) :
    algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (MvPolynomial.monomial a c) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.negExponent r a) (algebraMap A (FractionRing A) c)) := by
  rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding_comp_map (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_laurentVariable_mul, RingHom.comp_apply, MvPolynomial.map_monomial, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding, RingHom.comp_apply,
    _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inversePolynomialToLaurent_monomial]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_of_mul_eq_monomial {a : Fin r →₀ ℕ} {e c : A} {y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (he : e ∈ nonZeroDivisors A)
    (h : algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (MvPolynomial.C e) * y =
      algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (MvPolynomial.monomial a c)) : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight y (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.negExponent r a) := by
  have he0 : algebraMap A (FractionRing A) e ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 (nonZeroDivisors.ne_zero he)
  have hE : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single 0 (algebraMap A (FractionRing A) e)) ≠ 0 :=
    (map_ne_zero_iff _ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.embedding_injective).2 (by rw [Ne, single_eq_zero]; exact he0)
  refine ⟨algebraMap A (FractionRing A) c / algebraMap A (FractionRing A) e, ?_⟩
  refine mul_left_cancel₀ hE ?_
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant, h, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.algebraMap_monomial, ← _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant, ← map_mul, single_mul_single, zero_add,
    mul_div_cancel₀ _ he0]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_of_mem_weightSpace {a : Fin r →₀ ℕ} {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : x ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r a) : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight x (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.negExponent r a) := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact hy.elim fun e he => he.2.elim fun c hc => _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_of_mul_eq_monomial he.1 hc
  | zero => exact _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_zero _
  | add x y _ _ hx hy => exact _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_add hx hy
  | smul b x _ hx => exact _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_smul b hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneous_of_isHomogeneousOfWeight {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} {n : Fin r → ℤ} (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight x n) (hx : x ≠ 0) : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction x :=
  h.elim fun c hc => ⟨n, c, fun h0 => hx (by rw [hc, h0, single_zero, map_zero]), hc⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.exists_isHomogeneousOfWeight_of_isHomogeneous {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction x) : ∃ n, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight x n :=
  h.elim fun n hn => hn.elim fun c hc => ⟨n, c, hc.2⟩

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGraded (X : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) : Prop := ∀ x ∈ X, x ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) ∧ ∀ n, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n x ∈ X

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGradedModuleFamily (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) : Prop :=
  ∀ ν, ∀ x ∈ Q.piece ν, x ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) ∧ ∀ n, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n x ∈ Q.piece ν

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isGradedModuleFamily_of_splits (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (h : _root_.Desingularization.FunctorialResolution.GoodSetups.SplitsAlong Q (_root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r)) : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGradedModuleFamily Q := by
  classical
  intro ν x hx
  refine (h.2 ν x hx).elim fun s hs => hs.elim fun y hy => ?_
  have hr : ∀ a ∈ s, y a ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) := fun a ha =>
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.mem_range_of_isHomogeneousOfWeight (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_of_mem_weightSpace (hy.1 a ha).2)
  have hsum : ∀ (t : Finset (Fin r →₀ ℕ)), t ⊆ s → (∑ a ∈ t, y a) ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) ∧
      ∀ n, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n (∑ a ∈ t, y a) = ∑ a ∈ t, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n (y a) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨⟨0, map_zero _⟩, fun n => by
        rw [Finset.sum_empty, Finset.sum_empty, ← map_zero (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r), _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_embedding, coeff_zero,
          Finsupp.zero_apply, single_zero, map_zero]⟩
    | insert a t ha ih =>
      intro hts
      have ih' := ih ((Finset.subset_insert a t).trans hts)
      have hya := hr a (hts (Finset.mem_insert_self a t))
      rw [Finset.sum_insert ha]
      refine ⟨?_, fun n => ?_⟩
      · exact hya.elim fun p hp => ih'.1.elim fun q hq => ⟨p + q, by rw [map_add, hp, hq]⟩
      · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_add hya ih'.1, ih'.2 n, Finset.sum_insert ha]
  have H := hsum s subset_rfl
  rw [← hy.2] at H
  refine ⟨H.1, fun n => ?_⟩
  rw [H.2 n]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_of_isHomogeneousOfWeight (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_of_mem_weightSpace (hy.1 a ha).2)]
  split_ifs
  · exact (hy.1 a ha).1
  · exact Submodule.zero_mem _

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.unitCharacter {R : Type*} [CommRing R] (l : Fin r → Rˣ) : Multiplicative (Fin r → ℤ) →* R where
  toFun n := ((∏ D, l D ^ (Multiplicative.toAdd n D) : Rˣ) : R)
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.unitCharacter_apply {R : Type*} [CommRing R] (l : Fin r → Rˣ) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.unitCharacter l (Multiplicative.ofAdd n) = ((∏ D, l D ^ n D : Rˣ) : R) := rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isUnit_unitCharacter {R : Type*} [CommRing R] (l : Fin r → Rˣ) (n : Multiplicative (Fin r → ℤ)) :
    IsUnit (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.unitCharacter l n) := Units.isUnit _

end

end

end Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.HomogeneousOfWeight
