import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.IndependenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.DifferentialsBasis
section

open KaehlerDifferential TensorProduct

universe u

section
variable {n : ℕ} {S : Type u} [CommRing S]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.differentialsBasis (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) : Module.Basis (Fin n) S Ω[S⁄ℤ] :=
  letI := C.τ.toAlgebra
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  haveI := IsScalarTower.of_algebraMap_eq (R := ℤ) (S := MvPolynomial (Fin n) ℤ) (A := S) (fun x => by simp)
  ((mvPolynomialBasis ℤ (Fin n)).baseChange S).map
    (tensorKaehlerEquivOfFormallyEtale ℤ (MvPolynomial (Fin n) ℤ) S)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.differentialsBasis_apply (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (k : Fin n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.differentialsBasis C k = D ℤ S (C.coord k) := by
  let _ := C.τ.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  have := IsScalarTower.of_algebraMap_eq (R := ℤ) (S := MvPolynomial (Fin n) ℤ) (A := S) (fun x => by simp)
  show (((mvPolynomialBasis ℤ (Fin n)).baseChange S).map
    (tensorKaehlerEquivOfFormallyEtale ℤ (MvPolynomial (Fin n) ℤ) S)) k = _
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, mvPolynomialBasis_apply,
    ← tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap ℤ (MvPolynomial (Fin n) ℤ) S,
    LinearEquiv.apply_symm_apply]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.differential_eq_sum_basis (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (s : S) :
    D ℤ S s = ∑ k, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.differentialsBasis C).repr (D ℤ S s) k • D ℤ S (C.coord k) := by
  conv_lhs => rw [← (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.differentialsBasis C).sum_repr (D ℤ S s)]
  simp_rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.differentialsBasis_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.essFiniteType_of_chart (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) : Algebra.EssFiniteType ℤ S := by
  let _ := C.τ.toAlgebra
  have : Algebra.EssFiniteType (MvPolynomial (Fin n) ℤ) S := C.eft
  have := IsScalarTower.of_algebraMap_eq (R := ℤ) (S := MvPolynomial (Fin n) ℤ) (A := S) (fun x => by simp)
  exact Algebra.EssFiniteType.comp ℤ (MvPolynomial (Fin n) ℤ) S

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.coeff_single_mul {R : Type*} [CommRing R] (i : Fin n) (f g : MvPowerSeries (Fin n) R) :
    MvPowerSeries.coeff (Finsupp.single i 1) (f * g) =
      MvPowerSeries.constantCoeff f * MvPowerSeries.coeff (Finsupp.single i 1) g +
        MvPowerSeries.coeff (Finsupp.single i 1) f * MvPowerSeries.constantCoeff g := by
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.linearPart_eq_basis_repr (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O) (Jg : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (hJg : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j Jg) (s : S) (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg s i = j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.differentialsBasis C).repr (D ℤ S s) i) * j (C.logCoordOrOne i) := by
  let _ : Algebra S (WittVector p O) := j.toAlgebra
  let d : Derivation ℤ S (WittVector p O) := Derivation.mk'
    (((MvPowerSeries.coeff (Finsupp.single i 1)).toAddMonoidHom.comp Jg.toAddMonoidHom).toIntLinearMap)
    (fun a b => by
      show MvPowerSeries.coeff (Finsupp.single i 1) (Jg (a * b)) =
        j a * MvPowerSeries.coeff (Finsupp.single i 1) (Jg b) + j b * MvPowerSeries.coeff (Finsupp.single i 1) (Jg a)
      rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.coeff_single_mul, hJg.1, hJg.1]
      ring)
  have key := congrArg d.liftKaehlerDifferential (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.differential_eq_sum_basis C s)
  simp only [Derivation.liftKaehlerDifferential_comp_D, map_sum, map_smul] at key
  have hd : ∀ x, d x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg x i := fun x => rfl
  have hc : ∀ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (C.coord k) i =
      if k = i then j (C.logCoordOrOne i) else 0 := by
    intro k
    show MvPowerSeries.coeff (Finsupp.single i 1) (Jg (C.coord k)) = _
    rw [hJg.2 k, map_add, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply,
      MvPowerSeries.coeff_C, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk, Finsupp.single_left_inj, Ne.symm hk]
  rw [hd] at key
  rw [key, Finset.sum_eq_single i]
  · rw [hd, hc, if_pos rfl, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  · intro k _ hk
    rw [hd, hc, if_neg hk, smul_zero]
  · simp

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.DifferentialsBasis
