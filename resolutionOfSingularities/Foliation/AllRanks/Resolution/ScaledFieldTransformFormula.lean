import Foliation.AllRanks.Resolution.ChartDatumIsDatum

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

namespace TransformFormula

variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r)

lemma der_one {A : Type*} [CommRing A] (D : IntDerivation A) : D (1 : A) = 0 := D.map_one_eq_zero

lemma der_radicalInv (D : IntDerivation ci.AdjoinRadicalAway) : D ci.radicalInv = -(ci.radicalInv * ci.radicalInv * D ci.radical) := by
  have h := congrArg D (BlowupChartTransforms.radicalInv_mul_radical ci)
  rw [LocalizedChart.der_mul] at h
  have h1 : D (1 : ci.AdjoinRadicalAway) = 0 := der_one D
  rw [h1] at h
  have : D ci.radicalInv = D ci.radicalInv * (ci.radical * ci.radicalInv) := by rw [BlowupChartTransforms.radical_mul_radicalInv, mul_one]
  rw [this]
  linear_combination ci.radicalInv * h

lemma der_pow_eq_add_zero (D : IntDerivation ci.AdjoinRadicalAway) (a : ci.AdjoinRadicalAway) : ∀ n : ℕ, D (a ^ n) = (n : ci.AdjoinRadicalAway) * a ^ n * 0 + (n : ci.AdjoinRadicalAway) * a ^ (n - 1) * D a
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, LocalizedChart.der_mul, der_pow_eq_add_zero D a n]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring

lemma der_radicalZpow (D : IntDerivation ci.AdjoinRadicalAway) (m : ℤ) :
    D (ci.radicalZpow m) = (m : ci.AdjoinRadicalAway) * ci.radicalZpow m * ci.radicalInv * D ci.radical := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · rw [BlowupChartTransforms.radicalZpow_natCast, der_pow_eq_add_zero]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, mul_zero, zero_add]
      have : ci.radical ^ (n + 1) * ci.radicalInv = ci.radical ^ n := by
        rw [pow_succ, mul_assoc, BlowupChartTransforms.radical_mul_radicalInv, mul_one]
      push_cast
      rw [mul_assoc ((n : ci.AdjoinRadicalAway) + 1) (ci.radical ^ (n + 1)) ci.radicalInv, this]
  · rw [BlowupChartTransforms.radicalZpow_neg_natCast, der_pow_eq_add_zero, der_radicalInv]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, mul_zero, zero_add]
      push_cast
      ring

def fieldDer (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway) (T : Fin r → ci.AdjoinRadicalAway) : IntDerivation ci.AdjoinRadicalAway := ∑ i, T i • Dt i

lemma fieldDer_apply (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway) (T : Fin r → ci.AdjoinRadicalAway) (g : ci.AdjoinRadicalAway) :
    fieldDer ci Dt T g = ci.actionLocal Dt T g := by
  unfold fieldDer BlowupChartData.actionLocal
  rw [LocalizedChart.der_sum_apply]
  simp only [LocalizedChart.der_smul_apply]

lemma actionLocal_mul (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway) (T : Fin r → ci.AdjoinRadicalAway) (a b : ci.AdjoinRadicalAway) :
    ci.actionLocal Dt T (a * b) = a * ci.actionLocal Dt T b + b * ci.actionLocal Dt T a := by
  rw [← fieldDer_apply, ← fieldDer_apply, ← fieldDer_apply, LocalizedChart.der_mul]

variable (Δ : DerivationDatum M)

def scaledField (k : ℕ) (θ : Fin Δ.rank → M) (ci : BlowupChartData M Δ.rank) : Fin Δ.rank → ci.AdjoinRadicalAway :=
  fun i => ci.radical ^ k * ci.toAdjoinRadicalAway (θ i)

lemma actionLocal_scaledField_ι (ci : BlowupChartData M Δ.rank) (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway)
    (hext : ∀ i f, Dt i (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (Δ.derivation i f)) (k : ℕ) (θ : Fin Δ.rank → M) (f : M) :
    ci.actionLocal Dt (scaledField Δ k θ ci) (ci.toAdjoinRadicalAway f) = ci.radical ^ k * ci.toAdjoinRadicalAway (Δ.action θ f) := by
  unfold BlowupChartData.actionLocal scaledField DerivationDatum.action
  simp only [hext, _root_.map_sum, _root_.map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem actionLocal_scaledField_transform (ci : BlowupChartData M Δ.rank) (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway)
    (hext : ∀ i f, Dt i (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (Δ.derivation i f)) (k : ℕ) (θ : Fin Δ.rank → M) (f : M) (n : ℤ) :
    ci.actionLocal Dt (scaledField Δ k θ ci) (ci.toAdjoinRadicalAway f * ci.radicalZpow (-n)) =
      ci.toAdjoinRadicalAway (Δ.action θ f) * ci.radicalZpow (-(n - k)) -
        (n : ci.AdjoinRadicalAway) * (ci.actionLocal Dt (scaledField Δ k θ ci) ci.radical * ci.radicalInv) * (ci.toAdjoinRadicalAway f * ci.radicalZpow (-n)) := by
  rw [actionLocal_mul, actionLocal_scaledField_ι Δ ci Dt hext, ← fieldDer_apply, der_radicalZpow, fieldDer_apply]
  have e : ci.radicalZpow (-(n - k)) = ci.radicalZpow (-n) * ci.radical ^ k := by
    rw [← BlowupChartTransforms.radicalZpow_natCast, ← BlowupChartTransforms.radicalZpow_add]; congr 1; ring
  rw [e]
  push_cast
  ring

end TransformFormula

end Foliation.AllRanks.Resolution

end
