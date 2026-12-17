import Desingularization.SemistableReduction.PolydiscInvariance.LocalUniformizationDefs
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.TransportDerivation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem coeff_single_one_mul (a : Fin n) (F G : MvPowerSeries (Fin n) K) :
    coeff (Finsupp.single a 1) (F * G) =
      constantCoeff F * coeff (Finsupp.single a 1) G + coeff (Finsupp.single a 1) F * constantCoeff G := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
  simp [Finset.Nat.antidiagonal_succ]

noncomputable def coeffDerivation (q : SeriesAlgHom k K (Fin n)) (hq : IsDeformation q) (a : Fin n) : Derivation k K K :=
  Derivation.mk' ((coeff (Finsupp.single a 1)).restrictScalars k ∘ₗ q.toLinearMap) fun f g => by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
      AlgHom.toLinearMap_apply, map_mul, coeff_single_one_mul, hq f, hq g, smul_eq_mul]
    ring

theorem coeffDerivation_apply (q : SeriesAlgHom k K (Fin n)) (hq : IsDeformation q) (a : Fin n) (f : K) :
    coeffDerivation q hq a f = coeff (Finsupp.single a 1) (q f) := rfl

theorem coeffDerivation_mul_le_of_isInvariantUnderPolydisc (η : Desingularization.LogRegularModels.SeminormPoint k K) (hR : η.R = ⊤) (q : SeriesAlgHom k K (Fin n)) (hq : IsDeformation q) {r : ℝ}
    (hF : IsInvariantUnderPolydisc η (fun _ => r) q) (a : Fin n) (f : K) : η.v (coeffDerivation q hq a f) * r ≤ η.v f := by
  have h := (hF f (by rw [hR]; trivial)).2 (Finsupp.single a 1)
  simpa [radiusPow, Finsupp.prod_single_index, coeffDerivation_apply] using h

theorem coeffDerivation_of_translatesCoords (q : SeriesAlgHom k K (Fin n)) (hq : IsDeformation q) (x : Fin n → K) (ε : Fin n → Bool)
    (hT : TranslatesCoords q x ε X 1) (a b : Fin n) :
    coeffDerivation q hq a (x b) = if a = b then (if ε b then x b else 1) else 0 := by
  classical
  rw [coeffDerivation_apply, hT b]
  have h1 : (Finsupp.single a 1 : Fin n →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have h2 : (Finsupp.single a 1 : Fin n →₀ ℕ) = Finsupp.single b 1 ↔ a = b :=
    Finsupp.single_left_inj one_ne_zero
  by_cases hab : a = b <;> cases ε b <;> simp [coeff_X, coeff_C, h1, h2, hab, mul_add]

end Desingularization.SemistableReduction.CubeTranslations.TransportDerivation
