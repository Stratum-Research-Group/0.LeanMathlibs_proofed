import LargeCharacteristic.LimitLemma.SettingFacts
import LargeCharacteristic.SeriesDescent

noncomputable section

universe u

namespace LargeCharacteristic.CharZero

open LargeCharacteristic.LimitLemma

theorem limitLemmaExtract_levels {p n : ℕ} [Fact p.Prime] (S : Setting.{u} p n)
    (hw : ∀ i, 0 < S.centre.w i) (Lev : Finset ℝ)
    (hLev : ∀ a : ℝ, 0 ≤ a → a ≤ S.maxWeight → ∃ b ∈ Lev, a ≤ b ∧
      ∀ γ : Fin n →₀ ℕ, (a ≤ exponentWeight S.centre.w γ ↔ b ≤ exponentWeight S.centre.w γ))
    {T : Fin n → S.Ser} (hT : IsParameters T) :
    ∀ i, ∃ b ∈ Lev, (S.ubar (T i)).toReal ≤ b ∧ T i ∈ S.Fbar b := by
  classical
  intro i
  obtain ⟨t, ht⟩ : ∃ t, MvPowerSeries.coeff (Finsupp.single t 1) (T i) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hT.linearIndependent.ne_zero i (funext fun t => hcon t)
  have hne : T i ≠ 0 := fun h0 => ht (by rw [h0, map_zero])
  have hord1 : seriesOrder (T i) ≤ 1 := by
    have h := MvPowerSeries.order_le (f := T i) (d := Finsupp.single t 1) ht
    simpa using h
  have hord : (seriesOrder (T i)).toNat ≤ 1 := by
    generalize seriesOrder (T i) = o at hord1
    induction o using ENat.recTopCoe with
    | top => simp
    | coe N =>
      simp only [ENat.toNat_natCast]
      exact_mod_cast hord1
  have hR0 : 0 ≤ S.maxWeight :=
    (S.centre.nonneg i).trans (le_ciSup (Finite.bddAbove_range _) i)
  have hub : S.ubar (T i) ≤ ENNReal.ofReal S.maxWeight := by
    refine (S.ubar_le_maxWeight_mul_order hne).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : ((seriesOrder (T i)).toNat : ℝ) ≤ 1 := by exact_mod_cast hord
    nlinarith
  have ha0 : 0 ≤ (S.ubar (T i)).toReal := ENNReal.toReal_nonneg
  have haR : (S.ubar (T i)).toReal ≤ S.maxWeight := ENNReal.toReal_le_of_le_ofReal hR0 hub
  obtain ⟨b, hb, hab, hiff⟩ := hLev _ ha0 haR
  refine ⟨b, hb, hab, ?_⟩
  obtain ⟨h', hred, hnu⟩ := S.exists_lift_nuK_eq_ubar hw hne
  have hle : ENNReal.ofReal (S.ubar (T i)).toReal ≤ S.nuK h' := by
    rw [hnu]
    exact ENNReal.ofReal_toReal_le
  have hmem : S.io h' ∈ S.centre.ideal (S.ubar (T i)).toReal :=
    SeriesDescent.mem_ideal_of_le_value S.centre hle
  have heq : S.centre.ideal (S.ubar (T i)).toReal = S.centre.ideal b := by
    unfold Centre.ideal
    congr 1
    ext g
    simp only [Set.mem_ofPred_eq, hiff]
  rw [heq] at hmem
  rw [← hred]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 hmem)

end LargeCharacteristic.CharZero

end
