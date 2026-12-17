import Desingularization.FunctorialResolution.AlgebraicityOfCharts.AlgebraicityOfCharts
import Desingularization.Functorial.FractionEvaluation.FractionEvaluation
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
open MvPowerSeries

universe u

namespace Desingularization.Functorial.TorusPresentation

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.Functorial.FractionEvaluation Desingularization.SemistableReduction.BallFamilies.FlattenSeries Desingularization.Functorial.FormalGroupActions Desingularization.FunctorialResolution.AlgebraicityOfCharts

section

variable (r L : ℕ) (R : Type*) [CommRing R]

noncomputable def torusCoordinateSeries {σ : Type} (e : Fin (r + 2) → σ) : Coordinate r L → MvPowerSeries σ R
  | .linear a b => if a = b then 1 + X (e (Fin.castAdd 2 a)) else 0
  | .firstTorus => 1 + X (e (Fin.natAdd r (0 : Fin 2)))
  | .secondTorus => 1 + X (e (Fin.natAdd r (1 : Fin 2)))
  | .translation _ => 0

noncomputable def torusCoordinates : Coordinate r L → MvPolynomial (Fin (r + 2)) R
  | .linear a b => if a = b then 1 + MvPolynomial.X (Fin.castAdd 2 a) else 0
  | .firstTorus => 1 + MvPolynomial.X (Fin.natAdd r (0 : Fin 2))
  | .secondTorus => 1 + MvPolynomial.X (Fin.natAdd r (1 : Fin 2))
  | .translation _ => 0

noncomputable def torusPolynomialCoordinates : Coordinate r L → MvPolynomial (Fin (r + 2)) R
  | .linear a b => if a = b then MvPolynomial.X (Fin.castAdd 2 a) else 0
  | .firstTorus => MvPolynomial.X (Fin.natAdd r (0 : Fin 2))
  | .secondTorus => MvPolynomial.X (Fin.natAdd r (1 : Fin 2))
  | .translation _ => 0

variable (K : Type u) [Field K]

noncomputable def torusEval : MvPolynomial (Coordinate r L) K →+* MvPowerSeries (Fin (r + 2)) K :=
  MvPolynomial.eval₂Hom C (Desingularization.Functorial.TorusPresentation.torusCoordinateSeries r L K id)

noncomputable def torusPolynomialEval : MvPolynomial (Coordinate r L) K →+* MvPolynomial (Fin (r + 2)) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Desingularization.Functorial.TorusPresentation.torusPolynomialCoordinates r L K)

noncomputable def shiftByOne : MvPolynomial (Fin (r + 2)) K →ₐ[K] MvPolynomial (Fin (r + 2)) K :=
  MvPolynomial.aeval fun i => 1 + MvPolynomial.X i

end

section

variable {r L : ℕ} {K : Type u} [Field K]

lemma constantCoeff_torusCoordinateSeries {σ : Type} (e : Fin (r + 2) → σ) (x : Coordinate r L) : constantCoeff (Desingularization.Functorial.TorusPresentation.torusCoordinateSeries r L K e x) = identityValue x := by
  cases x with
  | linear a b =>
    by_cases h : a = b
    · simp [Desingularization.Functorial.TorusPresentation.torusCoordinateSeries, identityValue, h]
    · simp [Desingularization.Functorial.TorusPresentation.torusCoordinateSeries, identityValue, h]
  | firstTorus => simp [Desingularization.Functorial.TorusPresentation.torusCoordinateSeries, identityValue]
  | secondTorus => simp [Desingularization.Functorial.TorusPresentation.torusCoordinateSeries, identityValue]
  | translation l => simp [Desingularization.Functorial.TorusPresentation.torusCoordinateSeries, identityValue]

lemma constantCoeff_torusEval (P : MvPolynomial (Coordinate r L) K) : constantCoeff (Desingularization.Functorial.TorusPresentation.torusEval r L K P) = MvPolynomial.eval identityValue P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Desingularization.Functorial.TorusPresentation.torusEval]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p x hp =>
    rw [map_mul, map_mul, hp, map_mul]
    congr 1
    simp [Desingularization.Functorial.TorusPresentation.torusEval, Desingularization.Functorial.TorusPresentation.constantCoeff_torusCoordinateSeries]

lemma isUnit_torusEval {Q : MvPolynomial (Coordinate r L) K} (hQ : MvPolynomial.eval identityValue Q ≠ 0) : IsUnit (Desingularization.Functorial.TorusPresentation.torusEval r L K Q) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, Desingularization.Functorial.TorusPresentation.constantCoeff_torusEval]
  exact hQ.isUnit

end

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}
variable {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}

lemma isEvaluable_action (hA : IsRationalAction ρ α) (f : K) : Desingularization.Functorial.FractionEvaluation.IsEvaluable (Desingularization.Functorial.TorusPresentation.torusEval r L K) (α f) := by
  obtain ⟨P, Q, hQ, hPQ, -⟩ := hA.1 f
  exact ⟨P, Q, Desingularization.Functorial.TorusPresentation.isUnit_torusEval hQ, hPQ⟩

noncomputable def torusExpansion (hA : IsRationalAction ρ α) : K →ₐ[k] MvPowerSeries (Fin (r + 2)) K where
  toFun f := Desingularization.Functorial.FractionEvaluation.evalFraction (Desingularization.Functorial.TorusPresentation.torusEval r L K) (α f)
  map_one' := by rw [map_one, ← map_one (algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)), Desingularization.Functorial.FractionEvaluation.evalFraction_algebraMap, map_one]
  map_mul' f g := by rw [map_mul, Desingularization.Functorial.FractionEvaluation.evalFraction_mul _ (Desingularization.Functorial.TorusPresentation.isEvaluable_action hA f) (Desingularization.Functorial.TorusPresentation.isEvaluable_action hA g)]
  map_zero' := by rw [map_zero, ← map_zero (algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)), Desingularization.Functorial.FractionEvaluation.evalFraction_algebraMap, map_zero]
  map_add' f g := by rw [map_add, Desingularization.Functorial.FractionEvaluation.evalFraction_add _ (Desingularization.Functorial.TorusPresentation.isEvaluable_action hA f) (Desingularization.Functorial.TorusPresentation.isEvaluable_action hA g)]
  commutes' c := by
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K),
      IsScalarTower.algebraMap_apply K (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K), Desingularization.Functorial.FractionEvaluation.evalFraction_algebraMap, Desingularization.Functorial.TorusPresentation.torusEval,
      MvPolynomial.algebraMap_eq, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPowerSeries.algebraMap_apply]

lemma torusExpansion_apply (hA : IsRationalAction ρ α) (f : K) : Desingularization.Functorial.TorusPresentation.torusExpansion hA f = Desingularization.Functorial.FractionEvaluation.evalFraction (Desingularization.Functorial.TorusPresentation.torusEval r L K) (α f) := rfl

theorem constantCoeff_torusExpansion (hA : IsRationalAction ρ α) (f : K) : constantCoeff (Desingularization.Functorial.TorusPresentation.torusExpansion hA f) = f := by
  obtain ⟨P, Q, hQ, hPQ, hval⟩ := hA.1 f
  have hu := Desingularization.Functorial.TorusPresentation.isUnit_torusEval (r := r) (L := L) hQ
  rw [Desingularization.Functorial.TorusPresentation.torusExpansion_apply,
    Desingularization.Functorial.FractionEvaluation.evalFraction_eq _ ⟨hu, hPQ⟩, map_mul,
    Desingularization.Functorial.FractionEvaluation.map_ring_inverse _ hu,
    Desingularization.Functorial.TorusPresentation.constantCoeff_torusEval,
    Desingularization.Functorial.TorusPresentation.constantCoeff_torusEval, hval, mul_assoc,
    Ring.mul_inverse_cancel _ hQ.isUnit, mul_one]

noncomputable def presentation (hA : IsRationalAction ρ α) : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K where
  N := r + 2
  τ := Desingularization.Functorial.TorusPresentation.torusExpansion hA
  id0 := Desingularization.Functorial.TorusPresentation.constantCoeff_torusExpansion hA
  T := 1
  ε := fun _ => true
  expand_radius := by rw [map_one, map_one]

lemma presentation_apply (hA : IsRationalAction ρ α) : (Desingularization.Functorial.TorusPresentation.presentation hA).τ = Desingularization.Functorial.TorusPresentation.torusExpansion hA := rfl

theorem torusExpansion_mul_torusEval (hA : IsRationalAction ρ α) (f : K) (P Q : MvPolynomial (Coordinate r L) K)
    (h : α f * algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) Q = algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) P) :
    Desingularization.Functorial.TorusPresentation.torusExpansion hA f * Desingularization.Functorial.TorusPresentation.torusEval r L K Q = Desingularization.Functorial.TorusPresentation.torusEval r L K P := by
  obtain ⟨P₀, Q₀, hQ₀, hPQ₀, -⟩ := hA.1 f
  have hu := Desingularization.Functorial.TorusPresentation.isUnit_torusEval (r := r) (L := L) hQ₀
  have key : P₀ * Q = P * Q₀ := by
    apply IsFractionRing.injective (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)
    rw [map_mul, map_mul, ← hPQ₀, ← h]
    ring
  rw [Desingularization.Functorial.TorusPresentation.torusExpansion_apply,
    Desingularization.Functorial.FractionEvaluation.evalFraction_eq _ ⟨hu, hPQ₀⟩, mul_right_comm,
    ← map_mul, key, map_mul, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

end

section

variable {r L : ℕ} {K : Type u} [Field K]

lemma evalTorus_eq (P : MvPolynomial (Coordinate r L) K) :
    restrictToTorus r L K P = algebraMap (MvPolynomial (Fin (r + 2)) K) (FractionRing (MvPolynomial (Fin (r + 2)) K)) (Desingularization.Functorial.TorusPresentation.torusPolynomialEval r L K P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [restrictToTorus, Desingularization.Functorial.TorusPresentation.torusPolynomialEval,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (r + 2)) K), MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p x hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    cases x with
    | linear a b =>
      by_cases h : a = b
      · simp [restrictToTorus, Desingularization.Functorial.TorusPresentation.torusPolynomialEval, Desingularization.Functorial.TorusPresentation.torusPolynomialCoordinates, h]
      · simp [restrictToTorus, Desingularization.Functorial.TorusPresentation.torusPolynomialEval, Desingularization.Functorial.TorusPresentation.torusPolynomialCoordinates, h]
    | firstTorus => simp [restrictToTorus, Desingularization.Functorial.TorusPresentation.torusPolynomialEval, Desingularization.Functorial.TorusPresentation.torusPolynomialCoordinates]
    | secondTorus => simp [restrictToTorus, Desingularization.Functorial.TorusPresentation.torusPolynomialEval, Desingularization.Functorial.TorusPresentation.torusPolynomialCoordinates]
    | translation l => simp [restrictToTorus, Desingularization.Functorial.TorusPresentation.torusPolynomialEval, Desingularization.Functorial.TorusPresentation.torusPolynomialCoordinates]

lemma torusEval_eq (P : MvPolynomial (Coordinate r L) K) :
    Desingularization.Functorial.TorusPresentation.torusEval r L K P = ((Desingularization.Functorial.TorusPresentation.shiftByOne r K (Desingularization.Functorial.TorusPresentation.torusPolynomialEval r L K P) : MvPolynomial (Fin (r + 2)) K) : MvPowerSeries (Fin (r + 2)) K) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [Desingularization.Functorial.TorusPresentation.torusEval, Desingularization.Functorial.TorusPresentation.torusPolynomialEval, Desingularization.Functorial.TorusPresentation.shiftByOne]
  | add p q hp hq => rw [map_add, map_add, map_add, MvPolynomial.coe_add, hp, hq]
  | mul_X p x hp =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.coe_mul, hp]
    congr 1
    cases x with
    | linear a b =>
      by_cases h : a = b
      · simp [Desingularization.Functorial.TorusPresentation.torusEval, Desingularization.Functorial.TorusPresentation.torusPolynomialEval, Desingularization.Functorial.TorusPresentation.torusPolynomialCoordinates, Desingularization.Functorial.TorusPresentation.torusCoordinateSeries, Desingularization.Functorial.TorusPresentation.shiftByOne, h]
      · simp [Desingularization.Functorial.TorusPresentation.torusEval, Desingularization.Functorial.TorusPresentation.torusPolynomialEval, Desingularization.Functorial.TorusPresentation.torusPolynomialCoordinates, Desingularization.Functorial.TorusPresentation.torusCoordinateSeries, Desingularization.Functorial.TorusPresentation.shiftByOne, h]
    | firstTorus => simp [Desingularization.Functorial.TorusPresentation.torusEval, Desingularization.Functorial.TorusPresentation.torusPolynomialEval, Desingularization.Functorial.TorusPresentation.torusPolynomialCoordinates, Desingularization.Functorial.TorusPresentation.torusCoordinateSeries, Desingularization.Functorial.TorusPresentation.shiftByOne]
    | secondTorus => simp [Desingularization.Functorial.TorusPresentation.torusEval, Desingularization.Functorial.TorusPresentation.torusPolynomialEval, Desingularization.Functorial.TorusPresentation.torusPolynomialCoordinates, Desingularization.Functorial.TorusPresentation.torusCoordinateSeries, Desingularization.Functorial.TorusPresentation.shiftByOne]
    | translation l => simp [Desingularization.Functorial.TorusPresentation.torusEval, Desingularization.Functorial.TorusPresentation.torusPolynomialEval, Desingularization.Functorial.TorusPresentation.torusPolynomialCoordinates, Desingularization.Functorial.TorusPresentation.torusCoordinateSeries, Desingularization.Functorial.TorusPresentation.shiftByOne]

lemma shiftByOne_injective : Function.Injective (Desingularization.Functorial.TorusPresentation.shiftByOne r K) := by
  have hcomp : (MvPolynomial.aeval fun i => (MvPolynomial.X i - 1 : MvPolynomial (Fin (r + 2)) K)).comp
      (Desingularization.Functorial.TorusPresentation.shiftByOne r K) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [Desingularization.Functorial.TorusPresentation.shiftByOne]
  intro p q hpq
  have := congrArg (MvPolynomial.aeval fun i => (MvPolynomial.X i - 1 : MvPolynomial (Fin (r + 2)) K)) hpq
  have hp := AlgHom.congr_fun hcomp p
  have hq := AlgHom.congr_fun hcomp q
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at hp hq
  rw [hp, hq] at this
  exact this

lemma shiftByOne_X (i : Fin (r + 2)) :
    ((Desingularization.Functorial.TorusPresentation.shiftByOne r K (MvPolynomial.X i) : MvPolynomial (Fin (r + 2)) K) : MvPowerSeries (Fin (r + 2)) K) = 1 + X i := by
  simp [Desingularization.Functorial.TorusPresentation.shiftByOne]

lemma zpow_mul_zpow_neg_toNat {F : Type*} [Field F] {x : F} (hx : x ≠ 0) (n : ℤ) : x ^ n * x ^ (-n).toNat = x ^ n.toNat := by
  rcases n with m | m
  · simp
  · rw [Int.neg_negSucc, zpow_negSucc]
    simp [hx]

end

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}
variable {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}

theorem torusExpansion_weight (hA : IsRationalAction ρ α) {l : Fin (r + 2) → ℤ} {f : K} (hw : IsWeightVector α l f) :
    Desingularization.Functorial.TorusPresentation.torusExpansion hA f * ∏ i, (1 + X i) ^ (-l i).toNat = C f * ∏ i, (1 + X i) ^ (l i).toNat := by
  obtain ⟨P, Q, hQ, hPQ, hval⟩ := hw
  set Φ : MvPolynomial (Fin (r + 2)) K →+* MvPowerSeries (Fin (r + 2)) K :=
    MvPolynomial.coeToMvPowerSeries.ringHom.comp (Desingularization.Functorial.TorusPresentation.shiftByOne r K).toRingHom with hΦ
  have hΦe : ∀ R : MvPolynomial (Coordinate r L) K,
      Desingularization.Functorial.TorusPresentation.torusEval r L K R = Φ (Desingularization.Functorial.TorusPresentation.torusPolynomialEval r L K R) := by
    intro R
    rw [Desingularization.Functorial.TorusPresentation.torusEval_eq]
    rfl
  set p := Desingularization.Functorial.TorusPresentation.torusPolynomialEval r L K P
  set q := Desingularization.Functorial.TorusPresentation.torusPolynomialEval r L K Q
  have hq0 : q ≠ 0 := by
    intro h0
    apply hQ
    rw [Desingularization.Functorial.TorusPresentation.evalTorus_eq]
    change algebraMap _ _ q = 0
    rw [h0, map_zero]
  have hΦq : Φ q ≠ 0 := by
    intro h0
    apply hq0
    apply Desingularization.Functorial.TorusPresentation.shiftByOne_injective (r := r) (K := K)
    apply MvPolynomial.coe_injective
    rw [map_zero, MvPolynomial.coe_zero]
    exact h0
  
  have hpoly : p * ∏ i, (MvPolynomial.X i) ^ (-l i).toNat =
      MvPolynomial.C f * (∏ i, (MvPolynomial.X i) ^ (l i).toNat) * q := by
    apply IsFractionRing.injective (MvPolynomial (Fin (r + 2)) K) (FractionRing (MvPolynomial (Fin (r + 2)) K))
    have e1 : restrictToTorus r L K P = algebraMap _ (FractionRing (MvPolynomial (Fin (r + 2)) K)) p :=
      Desingularization.Functorial.TorusPresentation.evalTorus_eq P
    have e2 : restrictToTorus r L K Q = algebraMap _ (FractionRing (MvPolynomial (Fin (r + 2)) K)) q :=
      Desingularization.Functorial.TorusPresentation.evalTorus_eq Q
    rw [e1, e2] at hval
    simp only [map_mul, map_prod, map_pow]
    rw [hval, IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (r + 2)) K) (FractionRing (MvPolynomial (Fin (r + 2)) K)) f,
      MvPolynomial.algebraMap_eq]
    have hx : ∀ i : Fin (r + 2), algebraMap (MvPolynomial (Fin (r + 2)) K) (FractionRing (MvPolynomial (Fin (r + 2)) K)) (MvPolynomial.X i) ≠ 0 := by
      intro i
      rw [map_ne_zero_iff _ (IsFractionRing.injective _ _)]
      exact MvPolynomial.X_ne_zero i
    have hprod : (∏ i, algebraMap (MvPolynomial (Fin (r + 2)) K) (FractionRing (MvPolynomial (Fin (r + 2)) K)) (MvPolynomial.X i) ^ l i) *
        ∏ i, algebraMap (MvPolynomial (Fin (r + 2)) K) (FractionRing (MvPolynomial (Fin (r + 2)) K)) (MvPolynomial.X i) ^ (-l i).toNat =
        ∏ i, algebraMap (MvPolynomial (Fin (r + 2)) K) (FractionRing (MvPolynomial (Fin (r + 2)) K)) (MvPolynomial.X i) ^ (l i).toNat := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => Desingularization.Functorial.TorusPresentation.zpow_mul_zpow_neg_toNat (hx i) (l i)
    rw [← hprod]
    ring
  have hser := congrArg Φ hpoly
  simp only [map_mul, map_prod, map_pow] at hser
  have hXi : ∀ i, Φ (MvPolynomial.X i) = 1 + X i := fun i =>
    Desingularization.Functorial.TorusPresentation.shiftByOne_X i
  have hCf : Φ (MvPolynomial.C f) = C f := by
    simp [hΦ, Desingularization.Functorial.TorusPresentation.shiftByOne]
  simp only [hXi, hCf] at hser
  have hmul := Desingularization.Functorial.TorusPresentation.torusExpansion_mul_torusEval hA f P Q hPQ
  rw [hΦe, hΦe] at hmul
  rw [← hmul] at hser
  have hsub : (Desingularization.Functorial.TorusPresentation.torusExpansion hA f * ∏ i, (1 + X i) ^ (-l i).toNat -
      C f * ∏ i, (1 + X i) ^ (l i).toNat) * Φ q = 0 := by
    rw [sub_mul, sub_eq_zero]
    rw [mul_right_comm] at hser
    rw [hser]
  rcases mul_eq_zero.1 hsub with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h hΦq

end

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}
variable {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}

theorem presentation_isTorusPresentation (hA : IsRationalAction ρ α) (G : _root_.Desingularization.LogRegularModels.TorusGrading k K (r + 2)) (hG : ∀ l f, f ∈ G.pc l → IsWeightVector α l f) :
    _root_.Desingularization.SemistableReduction.BallPresentations.IsTorusPresentation G (Desingularization.Functorial.TorusPresentation.presentation hA) := by
  refine ⟨rfl, fun _ => rfl, rfl, fun l f hf => ?_⟩
  exact Desingularization.Functorial.TorusPresentation.torusExpansion_weight hA (hG l f hf)

theorem presentation_isTorusPresentation_of_iff (hA : IsRationalAction ρ α) (G : _root_.Desingularization.LogRegularModels.TorusGrading k K (r + 2)) (hG : ∀ l f, f ∈ G.pc l ↔ IsWeightVector α l f) :
    _root_.Desingularization.SemistableReduction.BallPresentations.IsTorusPresentation G (Desingularization.Functorial.TorusPresentation.presentation hA) := by
  exact Desingularization.Functorial.TorusPresentation.presentation_isTorusPresentation hA G fun l f h => (hG l f).1 h

lemma constantCoeff_torusCoordinates (x : Coordinate r L) : MvPolynomial.constantCoeff (Desingularization.Functorial.TorusPresentation.torusCoordinates r L k x) = identityValue x := by
  cases x with
  | linear a b =>
    by_cases h : a = b
    · simp [Desingularization.Functorial.TorusPresentation.torusCoordinates, identityValue, h]
    · simp [Desingularization.Functorial.TorusPresentation.torusCoordinates, identityValue, h]
  | firstTorus => simp [Desingularization.Functorial.TorusPresentation.torusCoordinates, identityValue]
  | secondTorus => simp [Desingularization.Functorial.TorusPresentation.torusCoordinates, identityValue]
  | translation l => simp [Desingularization.Functorial.TorusPresentation.torusCoordinates, identityValue]

lemma evalSeries_torusCoordinates (P : MvPolynomial (Coordinate r L) K) : evalPowerSeries (K := K) (Desingularization.Functorial.TorusPresentation.torusCoordinates r L k) P = Desingularization.Functorial.TorusPresentation.torusEval r L K P := by
  rw [evalPowerSeries]
  induction P using MvPolynomial.induction_on with
  | C a => simp [Desingularization.Functorial.TorusPresentation.torusEval]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p x hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    cases x with
    | linear a b =>
      by_cases h : a = b
      · simp [Desingularization.Functorial.TorusPresentation.torusEval, Desingularization.Functorial.TorusPresentation.torusCoordinates, Desingularization.Functorial.TorusPresentation.torusCoordinateSeries, h]
      · simp [Desingularization.Functorial.TorusPresentation.torusEval, Desingularization.Functorial.TorusPresentation.torusCoordinates, Desingularization.Functorial.TorusPresentation.torusCoordinateSeries, h]
    | firstTorus => simp [Desingularization.Functorial.TorusPresentation.torusEval, Desingularization.Functorial.TorusPresentation.torusCoordinates, Desingularization.Functorial.TorusPresentation.torusCoordinateSeries]
    | secondTorus => simp [Desingularization.Functorial.TorusPresentation.torusEval, Desingularization.Functorial.TorusPresentation.torusCoordinates, Desingularization.Functorial.TorusPresentation.torusCoordinateSeries]
    | translation l => simp [Desingularization.Functorial.TorusPresentation.torusEval, Desingularization.Functorial.TorusPresentation.torusCoordinates, Desingularization.Functorial.TorusPresentation.torusCoordinateSeries]

theorem presentation_isRestriction (hA : IsRationalAction ρ α) : IsRestrictionOfAction α (Desingularization.Functorial.TorusPresentation.presentation hA) (Desingularization.Functorial.TorusPresentation.torusCoordinates r L k) := by
  refine ⟨Desingularization.Functorial.TorusPresentation.constantCoeff_torusCoordinates, fun f P Q h => ?_⟩
  show Desingularization.Functorial.TorusPresentation.torusExpansion hA f * evalPowerSeries (K := K) (Desingularization.Functorial.TorusPresentation.torusCoordinates r L k) Q =
    evalPowerSeries (K := K) (Desingularization.Functorial.TorusPresentation.torusCoordinates r L k) P
  rw [Desingularization.Functorial.TorusPresentation.evalSeries_torusCoordinates,
    Desingularization.Functorial.TorusPresentation.evalSeries_torusCoordinates]
  exact Desingularization.Functorial.TorusPresentation.torusExpansion_mul_torusEval hA f P Q h

end

end Desingularization.Functorial.TorusPresentation
