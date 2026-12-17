import Foliation.AllRanks.Resolution.TransformedCoordinateNonZeroDivisor

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

section

open Resolution

def dualNumberHomOfTwistedDerivation {A T : Type*} [CommRing A] [CommRing T] (τ : A →+* T) (δ : A → T)
    (hadd : ∀ a b, δ (a + b) = δ a + δ b) (hmul : ∀ a b, δ (a * b) = τ a * δ b + τ b * δ a) :
    A →+* DualNumber T where
  toFun a := TrivSqZeroExt.inl (τ a) + TrivSqZeroExt.inr (δ a)
  map_one' := by
    have h := hmul 1 1
    simp only [mul_one, _root_.map_one, one_mul] at h
    have h1 : δ 1 = 0 := by linear_combination -h
    ext <;> simp [h1]
  map_mul' a b := by
    ext
    · simp
    · simp [hmul]; ring
  map_zero' := by
    have h := hadd 0 0
    simp only [add_zero] at h
    have h0 : δ 0 = 0 := by linear_combination -h
    ext <;> simp [h0]
  map_add' a b := by ext <;> simp [hadd]

lemma dualNumberHomOfTwistedDerivation_snd {A T : Type*} [CommRing A] [CommRing T] (τ : A →+* T) (δ : A → T)
    (hadd : ∀ a b, δ (a + b) = δ a + δ b) (hmul : ∀ a b, δ (a * b) = τ a * δ b + τ b * δ a) (a : A) :
    (dualNumberHomOfTwistedDerivation τ δ hadd hmul a).snd = δ a := by simp [dualNumberHomOfTwistedDerivation]

lemma twistedDerivation_pow_succ {A T : Type*} [CommRing A] [CommRing T] (τ : A →+* T) (δ : A → T)
    (hmul : ∀ a b, δ (a * b) = τ a * δ b + τ b * δ a) (a : A) :
    ∀ n : ℕ, δ (a ^ (n + 1)) = ((n + 1 : ℕ) : T) * τ a ^ n * δ a := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, hmul, ih, _root_.map_pow]
    push_cast
    ring

variable {M M' : Type u} [CommRing M] [CommRing M'] {r' : ℕ}

lemma laurentChartTransferHom_derivation_ext {r : ℕ} (ci : BlowupChartData M r) (ciM : BlowupChartData M' r') (π : M →+* M')
    (hw : ciM.denominator = ci.denominator) (hN : ciM.exponent = ci.exponent) (hF : ciM.radicand = π ci.radicand)
    (hU : IsUnit ((ci.denominator * ci.exponent : ℕ) : ciM.AdjoinRadicalAway)) (hwN : 1 ≤ ci.denominator * ci.exponent)
    (δ1 δ2 : ci.AdjoinRadicalAway → ciM.AdjoinRadicalAway)
    (hadd1 : ∀ a b, δ1 (a + b) = δ1 a + δ1 b)
    (hmul1 : ∀ a b, δ1 (a * b) = Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF a * δ1 b + Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF b * δ1 a)
    (hadd2 : ∀ a b, δ2 (a + b) = δ2 a + δ2 b)
    (hmul2 : ∀ a b, δ2 (a * b) = Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF a * δ2 b + Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF b * δ2 a)
    (h : ∀ f, δ1 (ci.toAdjoinRadicalAway f) = δ2 (ci.toAdjoinRadicalAway f)) : ∀ z, δ1 z = δ2 z := by
  have hs : δ1 ci.radical = δ2 ci.radical := by
    obtain ⟨n, hn⟩ : ∃ n, ci.denominator * ci.exponent = n + 1 := ⟨ci.denominator * ci.exponent - 1, by omega⟩
    have e1 := twistedDerivation_pow_succ _ δ1 hmul1 ci.radical n
    have e2 := twistedDerivation_pow_succ _ δ2 hmul2 ci.radical n
    rw [← hn, BlowupChartRing.radical_pow] at e1 e2
    rw [h, e2, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_radical] at e1
    have hV : IsUnit (((ci.denominator * ci.exponent : ℕ) : ciM.AdjoinRadicalAway) * ciM.radical ^ n) := hU.mul ((BlowupChartRing.isUnit_radical ciM).pow _)
    exact (hV.mul_left_cancel e1).symm
  have hh : dualNumberHomOfTwistedDerivation _ δ1 hadd1 hmul1 = dualNumberHomOfTwistedDerivation _ δ2 hadd2 hmul2 := by
    apply BlowupChartRing.ls_hom_ext ci
    · intro f; ext <;> simp [dualNumberHomOfTwistedDerivation, h]
    · ext <;> simp [dualNumberHomOfTwistedDerivation, hs]
  intro z
  rw [← dualNumberHomOfTwistedDerivation_snd _ δ1 hadd1 hmul1, ← dualNumberHomOfTwistedDerivation_snd _ δ2 hadd2 hmul2, hh]

end

theorem laurentChartTransferHom_actionLocal_fieldToLocal {M M' : Type u} [CommRing M] [CommRing M'] (Δ : DerivationDatum M) (Δ' : DerivationDatum M')
    (ci : BlowupChartData M Δ.rank) (ciM : BlowupChartData M' Δ'.rank) (π : M →+* M')
    (ρ : (Fin Δ.rank → M) → (Fin Δ'.rank → M')) (x : M)
    (hact : ∀ η ∈ Δ.fieldsVanishingOn [x], ∀ f, Δ'.action (ρ η) (π f) = π (Δ.action η f))
    (hw : ciM.denominator = ci.denominator) (hN : ciM.exponent = ci.exponent) (hF : ciM.radicand = π ci.radicand)
    (hunit : ∀ n : ℕ, n ≠ 0 → IsUnit (n : M')) (hw1 : 1 ≤ ci.denominator) (hN1 : 1 ≤ ci.exponent)
    (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway) (hE : ci.IsActionExtension Δ rfl Dt)
    (DtM : Fin Δ'.rank → IntDerivation ciM.AdjoinRadicalAway) (hEM : ciM.IsActionExtension Δ' rfl DtM)
    (g : Fin Δ.rank → M) (hg : g ∈ Δ.fieldsVanishingOn [x]) (z : ci.AdjoinRadicalAway) :
    Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF (ci.actionLocal Dt (ci.fieldToLocal g) z) =
      ciM.actionLocal DtM (ciM.fieldToLocal (ρ g)) (Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF z) := by
  have hU : IsUnit ((ci.denominator * ci.exponent : ℕ) : ciM.AdjoinRadicalAway) := by
    have := BlowupChartRing.isUnit_natCast_wN ciM hunit (by rw [hw]; exact hw1) (by rw [hN]; exact hN1)
    rwa [hw, hN] at this
  refine laurentChartTransferHom_derivation_ext ci ciM π hw hN hF hU (Nat.one_le_iff_ne_zero.mpr (by positivity))
    (fun z => Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF (ci.actionLocal Dt (ci.fieldToLocal g) z))
    (fun z => ciM.actionLocal DtM (ciM.fieldToLocal (ρ g)) (Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap ci ciM π hw hN hF z)) ?_ ?_ ?_ ?_ ?_ z
  · intro a b; simp only [actionLocal_apply_add, _root_.map_add]
  · intro a b; simp only [actionLocal_apply_mul, _root_.map_add, _root_.map_mul]
  · intro a b; simp only [_root_.map_add, actionLocal_apply_add]
  · intro a b; simp only [_root_.map_mul, actionLocal_apply_mul]
  · intro f
    rw [actionLocal_fieldToLocal_ι_eq_ι_act Δ ci Dt hE, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_toAdjoinRadicalAway, Foliation.AllRanks.Resolution.BlowupChartRingMap.adjoinRadicalAwayMap_toAdjoinRadicalAway, actionLocal_fieldToLocal_ι_eq_ι_act Δ' ciM DtM hEM, hact g hg]

end Foliation.AllRanks.Resolution

end
