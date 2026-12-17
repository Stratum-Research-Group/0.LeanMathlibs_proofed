import Foliation.AllRanks.Resolution.ChartMapToRootExtensionProperties
import Foliation.AllRanks.Resolution.ExtendDerivationToKummerChart

universe u

noncomputable section

set_option synthInstance.maxHeartbeats 200000

namespace Foliation.AllRanks.Resolution.RootExtension

open Polynomial Resolution BlowupChartGenerators

def dualNumberHomOfRingHomDer {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (δ : IntDerivation A) : A →+* DualNumber B where
  toFun m := TrivSqZeroExt.inl (φ m) + TrivSqZeroExt.inr (φ (δ m))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [BlowupChartRing.der_mul]; ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [add_comm, add_left_comm, add_assoc]

lemma dualNumberHomOfRingHomDer_fst {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (δ : IntDerivation A) (m : A) :
    (dualNumberHomOfRingHomDer φ δ m).fst = φ m := by
  simp [dualNumberHomOfRingHomDer]

lemma dualNumberHomOfRingHomDer_snd {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (δ : IntDerivation A) (m : A) :
    (dualNumberHomOfRingHomDer φ δ m).snd = φ (δ m) := by
  simp [dualNumberHomOfRingHomDer]

variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r) (u : ci.chartRing)

lemma eval₂_unitRootPolynomial {S : Type*} [CommRing S] (g : ci.ChartAway u →+* S) (x : S) :
    (ci.unitRootPolynomial u).eval₂ g x = x ^ (ci.denominator * ci.exponent) - g (algebraMap ci.chartRing (ci.ChartAway u) u) := by
  unfold BlowupChartData.unitRootPolynomial
  rw [eval₂_sub, eval₂_X_pow, eval₂_C]

abbrev chartDualNumberHom (δ : IntDerivation ci.chartRing) : ci.chartRing →+* DualNumber (ci.UnitRootAlgebra u) := dualNumberHomOfRingHomDer (ci.unitRootAlgebraMap u) δ

lemma chartDualNumberHom_fst (δ : IntDerivation ci.chartRing) (m : ci.chartRing) : (chartDualNumberHom ci u δ m).fst = ci.unitRootAlgebraMap u m :=
  dualNumberHomOfRingHomDer_fst _ _ _

lemma chartDualNumberHom_snd (δ : IntDerivation ci.chartRing) (m : ci.chartRing) : (chartDualNumberHom ci u δ m).snd = ci.unitRootAlgebraMap u (δ m) :=
  dualNumberHomOfRingHomDer_snd _ _ _

lemma isUnit_unitRootAlgebraMap_self : IsUnit (ci.unitRootAlgebraMap u u) := by
  unfold BlowupChartData.unitRootAlgebraMap
  rw [RingHom.comp_apply]
  exact (isUnit_algebraMap_chartAway ci u).map _

lemma isUnit_chartDualNumberHom_self (δ : IntDerivation ci.chartRing) : IsUnit (chartDualNumberHom ci u δ u) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, chartDualNumberHom_fst]
  exact isUnit_unitRootAlgebraMap_self ci u

def localizedDualNumberHom (δ : IntDerivation ci.chartRing) : ci.ChartAway u →+* DualNumber (ci.UnitRootAlgebra u) :=
  IsLocalization.Away.lift u (isUnit_chartDualNumberHom_self ci u δ)

lemma localizedDualNumberHom_algebraMap (δ : IntDerivation ci.chartRing) (m : ci.chartRing) :
    localizedDualNumberHom ci u δ (algebraMap ci.chartRing (ci.ChartAway u) m) = chartDualNumberHom ci u δ m := by
  rw [localizedDualNumberHom, IsLocalization.Away.lift_eq]

lemma localizedDualNumberHom_fst (δ : IntDerivation ci.chartRing) (a : ci.ChartAway u) :
    (localizedDualNumberHom ci u δ a).fst = algebraMap (ci.ChartAway u) (ci.UnitRootAlgebra u) a := by
  have h : (TrivSqZeroExt.fstHom (ci.UnitRootAlgebra u) (ci.UnitRootAlgebra u) (ci.UnitRootAlgebra u)).toRingHom.comp (localizedDualNumberHom ci u δ)
      = algebraMap (ci.ChartAway u) (ci.UnitRootAlgebra u) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers u)
    refine RingHom.ext fun m => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      TrivSqZeroExt.fstHom_apply, localizedDualNumberHom_algebraMap, chartDualNumberHom_fst]
    rfl
  have := congrArg (fun φ : ci.ChartAway u →+* ci.UnitRootAlgebra u => φ a) h
  simpa using this

section ext
variable (hn : IsUnit ((ci.denominator * ci.exponent : ℕ) : ci.UnitRootAlgebra u)) (hpos : 1 ≤ ci.denominator * ci.exponent)

def rootDerCoeff (δ : IntDerivation ci.chartRing) : ci.UnitRootAlgebra u :=
  ci.unitRoot u * ci.unitRootAlgebraMap u ((δ : ci.chartRing → ci.chartRing) u) * ((hn.unit⁻¹ : (ci.UnitRootAlgebra u)ˣ) : ci.UnitRootAlgebra u) *
    (((isUnit_unitRootAlgebraMap_self ci u).unit⁻¹ : (ci.UnitRootAlgebra u)ˣ) : ci.UnitRootAlgebra u)

def rootDualNumber (δ : IntDerivation ci.chartRing) : DualNumber (ci.UnitRootAlgebra u) :=
  TrivSqZeroExt.inl (ci.unitRoot u) + TrivSqZeroExt.inr (rootDerCoeff ci u hn δ)

include hpos in
lemma rootDualNumber_pow (δ : IntDerivation ci.chartRing) :
    rootDualNumber ci u hn δ ^ (ci.denominator * ci.exponent) = localizedDualNumberHom ci u δ (algebraMap ci.chartRing (ci.ChartAway u) u) := by
  rw [localizedDualNumberHom_algebraMap]
  ext
  · rw [TrivSqZeroExt.fst_pow, chartDualNumberHom_fst]
    simp only [rootDualNumber, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    exact unitRoot_pow ci u
  · rw [TrivSqZeroExt.snd_pow, chartDualNumberHom_snd]
    simp only [rootDualNumber, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, rootDerCoeff,
      nsmul_eq_mul, smul_eq_mul, Nat.pred_eq_sub_one]
    have h1 : ((ci.denominator * ci.exponent : ℕ) : ci.UnitRootAlgebra u) * ((hn.unit⁻¹ : (ci.UnitRootAlgebra u)ˣ) : ci.UnitRootAlgebra u) = 1 := by
      have := hn.mul_val_inv
      simpa using this
    have h2 : ci.unitRootAlgebraMap u u * (((isUnit_unitRootAlgebraMap_self ci u).unit⁻¹ : (ci.UnitRootAlgebra u)ˣ) : ci.UnitRootAlgebra u) = 1 :=
      (isUnit_unitRootAlgebraMap_self ci u).mul_val_inv
    have h3 : ci.unitRoot u ^ (ci.denominator * ci.exponent - 1) * ci.unitRoot u = ci.unitRootAlgebraMap u u := by
      rw [← pow_succ, Nat.sub_add_cancel hpos, unitRoot_pow]
    calc ((ci.denominator * ci.exponent : ℕ) : ci.UnitRootAlgebra u) * (ci.unitRoot u ^ (ci.denominator * ci.exponent - 1) *
          (ci.unitRoot u * ci.unitRootAlgebraMap u (δ u) * ((hn.unit⁻¹ : (ci.UnitRootAlgebra u)ˣ) : ci.UnitRootAlgebra u) *
            (((isUnit_unitRootAlgebraMap_self ci u).unit⁻¹ : (ci.UnitRootAlgebra u)ˣ) : ci.UnitRootAlgebra u)))
        = ci.unitRootAlgebraMap u (δ u) * (((ci.denominator * ci.exponent : ℕ) : ci.UnitRootAlgebra u) * ((hn.unit⁻¹ : (ci.UnitRootAlgebra u)ˣ) : ci.UnitRootAlgebra u)) *
          ((ci.unitRoot u ^ (ci.denominator * ci.exponent - 1) * ci.unitRoot u) *
            (((isUnit_unitRootAlgebraMap_self ci u).unit⁻¹ : (ci.UnitRootAlgebra u)ˣ) : ci.UnitRootAlgebra u)) := by ring
      _ = ci.unitRootAlgebraMap u (δ u) := by rw [h1, h3, h2, mul_one, mul_one]

include hpos in
lemma eval₂_unitRootPolynomial_rootDualNumber (δ : IntDerivation ci.chartRing) : (ci.unitRootPolynomial u).eval₂ (localizedDualNumberHom ci u δ) (rootDualNumber ci u hn δ) = 0 := by
  rw [eval₂_unitRootPolynomial, rootDualNumber_pow ci u hn hpos, sub_self]

def rootBDualNumberHom (δ : IntDerivation ci.chartRing) : ci.UnitRootAlgebra u →+* DualNumber (ci.UnitRootAlgebra u) :=
  AdjoinRoot.lift (localizedDualNumberHom ci u δ) (rootDualNumber ci u hn δ) (eval₂_unitRootPolynomial_rootDualNumber ci u hn hpos δ)

lemma rootBDualNumberHom_fst (δ : IntDerivation ci.chartRing) (b : ci.UnitRootAlgebra u) : (rootBDualNumberHom ci u hn hpos δ b).fst = b := by
  have h : ((TrivSqZeroExt.fstHom (ci.UnitRootAlgebra u) (ci.UnitRootAlgebra u) (ci.UnitRootAlgebra u)).toRingHom.comp
      (rootBDualNumberHom ci u hn hpos δ)) = RingHom.id (ci.UnitRootAlgebra u) := by
    apply AdjoinRoot.ringHom_ext
    · refine RingHom.ext fun a => ?_
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        TrivSqZeroExt.fstHom_apply, rootBDualNumberHom, AdjoinRoot.lift_of, localizedDualNumberHom_fst, RingHom.id_apply]
      rfl
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        TrivSqZeroExt.fstHom_apply, rootBDualNumberHom, AdjoinRoot.lift_root, RingHom.id_apply, rootDualNumber,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      rfl
  have := congrArg (fun φ : ci.UnitRootAlgebra u →+* ci.UnitRootAlgebra u => φ b) h
  simpa using this

def extendDerRootB (δ : IntDerivation ci.chartRing) : IntDerivation (ci.UnitRootAlgebra u) := derivationOfDualNumberHom (rootBDualNumberHom ci u hn hpos δ) (rootBDualNumberHom_fst ci u hn hpos δ)

lemma extendDerRootB_unitRootAlgebraMap (δ : IntDerivation ci.chartRing) (m : ci.chartRing) : extendDerRootB ci u hn hpos δ (ci.unitRootAlgebraMap u m) = ci.unitRootAlgebraMap u (δ m) := by
  rw [extendDerRootB, derivationOfDualNumberHom_apply]
  have e : ci.unitRootAlgebraMap u m = AdjoinRoot.of (ci.unitRootPolynomial u) (algebraMap ci.chartRing (ci.ChartAway u) m) := rfl
  rw [e, rootBDualNumberHom, AdjoinRoot.lift_of, localizedDualNumberHom_algebraMap, chartDualNumberHom_snd]

end ext

end Foliation.AllRanks.Resolution.RootExtension
