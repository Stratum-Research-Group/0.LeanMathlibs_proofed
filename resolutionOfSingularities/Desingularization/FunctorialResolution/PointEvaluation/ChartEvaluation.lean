import Desingularization.FunctorialResolution.EquivariantChartValuations.InversePoints
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
open MvPolynomial

universe u

namespace Desingularization.FunctorialResolution.PointEvaluation

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.EquivariantResolution Desingularization.Functorial.StableCharts Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.EquivariantChartValuations

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {κ : Type u} [Field κ] [Algebra k κ] {r L : ℕ}

section
variable (A : Subalgebra k K) (E : MvPolynomial (Coordinate r L) A →+* HahnRing κ) (B : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K))
  (hB : ∀ b ∈ B, ∃ c, HasRegularValue A E b c) (hk : ∀ c : k, E (C (algebraMap k A c)) = algebraMap k (HahnRing κ) c)

theorem hasValue_algebraMap (c : k) : HasRegularValue A E (algebraMap k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) c) (E (C (algebraMap k A c))) := by
  refine hasRegularValue_of_eq ?_ rfl
  simp only [embedPolynomials, RingHom.coe_comp, Function.comp_apply, map_C]
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K),
    MvPolynomial.algebraMap_apply]
  rfl

noncomputable def evalOfHasValue : B →ₐ[k] HahnRing κ where
  toFun b := Classical.choose (hB b b.2)
  map_one' := (Classical.choose_spec (hB (1 : B) (1 : B).2)).unique hasRegularValue_one
  map_mul' x y := (Classical.choose_spec (hB (x * y) (x * y).2)).unique
    ((Classical.choose_spec (hB x x.2)).mul (Classical.choose_spec (hB y y.2)))
  map_zero' := (Classical.choose_spec (hB (0 : B) (0 : B).2)).unique hasRegularValue_zero
  map_add' x y := (Classical.choose_spec (hB (x + y) (x + y).2)).unique
    ((Classical.choose_spec (hB x x.2)).add (Classical.choose_spec (hB y y.2)))
  commutes' c := by
    have := (Classical.choose_spec (hB (algebraMap k B c) (algebraMap k B c).2)).unique (hasValue_algebraMap A E c)
    rw [hk] at this
    exact this

theorem hasValue_evalOfHasValue (b : B) : HasRegularValue A E b (evalOfHasValue A E B hB hk b) := by
  exact Classical.choose_spec (hB b b.2)

theorem evalOfHasValue_eq {b : B} {v : HahnRing κ} (hv : HasRegularValue A E b v) : evalOfHasValue A E B hB hk b = v := by
  exact (hasValue_evalOfHasValue A E B hB hk b).unique hv

end

noncomputable def pointEval (A : Subalgebra k K) (y : A →ₐ[k] HahnRing κ) (c : Coordinate r L → HahnRing κ) :
    MvPolynomial (Coordinate r L) A →+* HahnRing κ :=
  eval₂Hom y.toRingHom c

theorem exists_chart_evaluation {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {ι Λ : Type} [Fintype Λ] {A : ι → Subalgebra k K}
    {ci cj : Λ → ι} {h : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hch : IsChartCover α A ci cj h) (i : ι) (y : A i →ₐ[k] HahnRing κ)
    (c : Coordinate r L → HahnRing κ) (hD : IsUnit ((Matrix.of fun a b => c (Coordinate.linear a b)).det * c Coordinate.firstTorus * c Coordinate.secondTorus)) :
    ∃ w, ci w = i ∧ ∃ ev : localizedCoordinateRing r L (A i) (h w) →ₐ[k] HahnRing κ,
      (∀ (a : A i) (ha : algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) a ∈ localizedCoordinateRing r L (A i) (h w)), ev ⟨_, ha⟩ = y a) ∧
      (∀ (x : Coordinate r L) (hx : algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (X x) ∈ localizedCoordinateRing r L (A i) (h w)),
        ev ⟨_, hx⟩ = c x) := by
  set E := pointEval (A i) y c with hE
  have hdet : IsUnit (E (determinant r L (A i))) := by
    rw [map_det_coordinates]
    simpa [E, pointEval] using hD
  obtain ⟨w, hw, s, hs, hden⟩ := exists_chart_with_isUnit_of_isUnit_det (κ := κ) hch i E hdet
  have hB : ∀ b ∈ localizedCoordinateRing r L (A i) (h w), ∃ v, HasRegularValue (A i) E b v := by
    intro b hb
    obtain ⟨P, N, hPN⟩ := hden b hb
    rw [embed_eq_embedPolynomials, ← map_pow] at hPN
    have hu : IsUnit (E (s ^ N)) := by
      rw [map_pow]
      exact hs.pow N
    exact ⟨_, HasRegularValue.of_mul_eq hPN hu⟩
  have hk : ∀ c' : k, E (C (algebraMap k (A i) c')) = algebraMap k (HahnRing κ) c' := by
    intro c'
    simp [E, pointEval]
  refine ⟨w, hw, evalOfHasValue (A i) E _ hB hk, ?_, ?_⟩
  · intro a ha
    apply evalOfHasValue_eq
    refine hasRegularValue_of_eq (P := C a) ?_ ?_
    · simp only [embedPolynomials, RingHom.coe_comp, Function.comp_apply, map_C]
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K),
        MvPolynomial.algebraMap_eq]
      rfl
    · simp [E, pointEval]
  · intro x hx
    apply evalOfHasValue_eq
    refine hasRegularValue_of_eq (P := X x) ?_ ?_
    · simp only [embedPolynomials, RingHom.coe_comp, Function.comp_apply, map_X]
    · simp [E, pointEval]

end Desingularization.FunctorialResolution.PointEvaluation
