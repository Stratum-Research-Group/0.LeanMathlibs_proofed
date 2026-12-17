import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ChartGluing.PowerSeriesPartialDerivatives
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart MvPowerSeries

universe u w

namespace FirstOrderTruncation

variable {n : ℕ}

lemma coeff_single_one_mul {R : Type*} [CommRing R] (f g : MvPowerSeries (Fin n) R) (l : Fin n) :
    coeff (Finsupp.single l 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single l 1) g +
      coeff (Finsupp.single l 1) f * constantCoeff g := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ, coeff_zero_eq_constantCoeff_apply]

noncomputable def linearTruncationHom (n : ℕ) (R : Type*) [CommRing R] :
    MvPowerSeries (Fin n) R →+* TrivSqZeroExt R (Fin n → R) where
  toFun f := TrivSqZeroExt.inl (constantCoeff f) + TrivSqZeroExt.inr (fun l => coeff (Finsupp.single l 1) f)
  map_one' := by
    classical
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · funext l; simp [coeff_one]
  map_mul' f g := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · funext l; simp [coeff_single_one_mul, TrivSqZeroExt.snd_mul]; ring
  map_zero' := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · funext l; simp
  map_add' f g := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · funext l; simp

noncomputable def firstOrderHomOfDerivations {S B : Type*} [CommRing S] [CommRing B] (ν : Fin n → S)
    (D : Fin n → Derivation ℤ S S) (j : S →+* B) : S →+* TrivSqZeroExt B (Fin n → B) where
  toFun s := TrivSqZeroExt.inl (j s) + TrivSqZeroExt.inr (fun l => j (D l s) * j (ν l))
  map_one' := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · funext l; simp
  map_mul' a b := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · funext l; simp [Derivation.leibniz, TrivSqZeroExt.snd_mul]; ring
  map_zero' := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · funext l; simp
  map_add' a b := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · funext l; simp; ring

@[simp] lemma linearTruncationHom_fst {R : Type*} [CommRing R] (f : MvPowerSeries (Fin n) R) :
    (linearTruncationHom n R f).fst = constantCoeff f := by simp [linearTruncationHom]

@[simp] lemma linearTruncationHom_snd {R : Type*} [CommRing R] (f : MvPowerSeries (Fin n) R) (l : Fin n) :
    (linearTruncationHom n R f).snd l = coeff (Finsupp.single l 1) f := by simp [linearTruncationHom]

@[simp] lemma firstOrderHomOfDerivations_fst {S B : Type*} [CommRing S] [CommRing B] (ν : Fin n → S)
    (D : Fin n → Derivation ℤ S S) (j : S →+* B) (s : S) : (firstOrderHomOfDerivations ν D j s).fst = j s := by
  simp [firstOrderHomOfDerivations]

@[simp] lemma firstOrderHomOfDerivations_snd {S B : Type*} [CommRing S] [CommRing B] (ν : Fin n → S)
    (D : Fin n → Derivation ℤ S S) (j : S →+* B) (s : S) (l : Fin n) :
    (firstOrderHomOfDerivations ν D j s).snd l = j (D l s) * j (ν l) := by
  simp [firstOrderHomOfDerivations]

end FirstOrderTruncation

open Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates.FirstOrderTruncation

theorem powerSeriesExtensionLinearCoeffEq (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
    (n : ℕ) (S : Type w) [CommRing S] : PowerSeriesExtensionLinearCoeffEq p O n S := by
  intro C D hD j J hJ s l
  have hτ : ((linearTruncationHom n (WittVector p O)).comp J).comp C.τ = (firstOrderHomOfDerivations C.logCoordOrOne D j).comp C.τ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_int
        (((linearTruncationHom n (WittVector p O)).comp J).comp C.τ |>.comp MvPolynomial.C)
        (((firstOrderHomOfDerivations C.logCoordOrOne D j).comp C.τ).comp MvPolynomial.C)) r
    · intro m
      change linearTruncationHom n (WittVector p O) (J (C.coord m)) = firstOrderHomOfDerivations C.logCoordOrOne D j (C.coord m)
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [linearTruncationHom_fst, firstOrderHomOfDerivations_fst, hJ.1]
      · funext k
        rw [linearTruncationHom_snd, firstOrderHomOfDerivations_snd, hJ.2 m, hD k m]
        by_cases hkm : k = m
        · subst hkm; simp [← c_eq_algebraMap, coeff_C, coeff_C_mul, coeff_X]
        · simp [← c_eq_algebraMap, coeff_C, coeff_C_mul, coeff_X, hkm,
            Finsupp.single_left_inj one_ne_zero]
  let _ : Algebra (MvPolynomial (Fin n) ℤ) S := C.τ.toAlgebra
  let _ : Algebra (MvPolynomial (Fin n) ℤ) (TrivSqZeroExt (WittVector p O) (Fin n → WittVector p O)) :=
    ((firstOrderHomOfDerivations C.logCoordOrOne D j).comp C.τ).toAlgebra
  have _ : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  let g1 : S →ₐ[MvPolynomial (Fin n) ℤ] TrivSqZeroExt (WittVector p O) (Fin n → WittVector p O) :=
    { (linearTruncationHom n (WittVector p O)).comp J with commutes' := fun r => RingHom.congr_fun hτ r }
  let g2 : S →ₐ[MvPolynomial (Fin n) ℤ] TrivSqZeroExt (WittVector p O) (Fin n → WittVector p O) :=
    { firstOrderHomOfDerivations C.logCoordOrOne D j with commutes' := fun _ => rfl }
  have hnil : IsNilpotent (RingHom.ker
      ((TrivSqZeroExt.fstHom (WittVector p O) (WittVector p O) (Fin n → WittVector p O)).toRingHom)) :=
    ⟨2, TrivSqZeroExt.kerIdeal_sq _ _⟩
  have heq : g1 = g2 := Algebra.FormallyUnramified.ext' _ hnil g1 g2 fun x => by
    change (linearTruncationHom n (WittVector p O) (J x)).fst = (firstOrderHomOfDerivations C.logCoordOrOne D j x).fst
    rw [linearTruncationHom_fst, firstOrderHomOfDerivations_fst, hJ.1]
  have h : (linearTruncationHom n (WittVector p O) (J s)).snd l = (firstOrderHomOfDerivations C.logCoordOrOne D j s).snd l :=
    congrFun (congrArg TrivSqZeroExt.snd (AlgHom.congr_fun heq s)) l
  rwa [linearTruncationHom_snd, firstOrderHomOfDerivations_snd] at h

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
