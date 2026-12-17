import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations

section
variable {n : ℕ}

lemma isUnit_one_add_X (i : Fin n) : IsUnit (1 + X i : MvPowerSeries (Fin n) ℤ) :=
  isUnit_iff_constantCoeff.mpr (by simp)

noncomputable def oneAddXUnit (i : Fin n) : (MvPowerSeries (Fin n) ℤ)ˣ := (isUnit_one_add_X i).unit

lemma coe_oneAddXUnit (i : Fin n) : ((oneAddXUnit i : (MvPowerSeries (Fin n) ℤ)ˣ) : MvPowerSeries (Fin n) ℤ) = 1 + X i := rfl

noncomputable def characterUnitInt (l : Fin n → ℤ) : (MvPowerSeries (Fin n) ℤ)ˣ := ∏ i, oneAddXUnit i ^ l i

noncomputable def character (R : Type*) [CommRing R] (l : Fin n → ℤ) : MvPowerSeries (Fin n) R :=
  map (Int.castRingHom R) (characterUnitInt l : MvPowerSeries (Fin n) ℤ)

noncomputable def prodOneAddXPow (R : Type*) [CommRing R] (m : Fin n → ℕ) : MvPowerSeries (Fin n) R :=
  ∏ i, (1 + X i) ^ m i

variable (R : Type*) [CommRing R]

lemma characterUnitInt_add (l m : Fin n → ℤ) : characterUnitInt (l + m) = characterUnitInt l * characterUnitInt m := by
  simp [characterUnitInt, zpow_add, Finset.prod_mul_distrib]

lemma character_add (l m : Fin n → ℤ) : character R (l + m) = character R l * character R m := by
  simp [character, characterUnitInt_add]

lemma character_zero : character R (0 : Fin n → ℤ) = 1 := by
  simp [character, characterUnitInt]

lemma prodOneAddXPow_add (a b : Fin n → ℕ) : prodOneAddXPow R (a + b) = prodOneAddXPow R a * prodOneAddXPow R b := by
  simp [prodOneAddXPow, pow_add, Finset.prod_mul_distrib]

lemma constantCoeff_prodOneAddXPow (a : Fin n → ℕ) : constantCoeff (prodOneAddXPow R a) = 1 := by
  simp [prodOneAddXPow]

lemma map_intCastRingHom_prodOneAddXPow (a : Fin n → ℕ) : map (Int.castRingHom R) (prodOneAddXPow ℤ a) = prodOneAddXPow R a := by
  simp [prodOneAddXPow, map_prod, map_pow]

lemma prodOneAddXPow_int_eq_prod_oneAddXUnit (a : Fin n → ℕ) :
    prodOneAddXPow ℤ a = ((∏ i, oneAddXUnit i ^ ((a i : ℕ) : ℤ) : (MvPowerSeries (Fin n) ℤ)ˣ) : MvPowerSeries (Fin n) ℤ) := by
  simp [prodOneAddXPow, coe_oneAddXUnit, zpow_natCast]

lemma characterUnitInt_mul_prodOneAddXPow (l : Fin n → ℤ) :
    (characterUnitInt l : MvPowerSeries (Fin n) ℤ) * prodOneAddXPow ℤ (fun i => (-l i).toNat) = prodOneAddXPow ℤ (fun i => (l i).toNat) := by
  have h : ∀ i, oneAddXUnit (n := n) i ^ l i * oneAddXUnit i ^ (((-l i).toNat : ℕ) : ℤ) = oneAddXUnit i ^ (((l i).toNat : ℕ) : ℤ) :=
    fun i => by rw [← zpow_add]; congr 1; omega
  simp only [prodOneAddXPow_int_eq_prod_oneAddXUnit, characterUnitInt, ← Units.val_mul, ← Finset.prod_mul_distrib, h]

lemma character_mul_prodOneAddXPow (l : Fin n → ℤ) :
    character R l * prodOneAddXPow R (fun i => (-l i).toNat) = prodOneAddXPow R (fun i => (l i).toNat) := by
  rw [character, ← map_intCastRingHom_prodOneAddXPow R (fun i => (-l i).toNat), ← map_intCastRingHom_prodOneAddXPow R (fun i => (l i).toNat), ← map_mul, characterUnitInt_mul_prodOneAddXPow]

lemma constantCoeff_character (l : Fin n → ℤ) : constantCoeff (character R l) = 1 := by
  have h := congrArg constantCoeff (character_mul_prodOneAddXPow R l)
  rwa [map_mul, constantCoeff_prodOneAddXPow, constantCoeff_prodOneAddXPow, mul_one] at h

lemma coeff_character (l : Fin n → ℤ) (d : Fin n →₀ ℕ) :
    coeff d (character R l) = ((coeff d (characterUnitInt l : MvPowerSeries (Fin n) ℤ) : ℤ) : R) := by
  simp [character, coeff_map]

end
end Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations
