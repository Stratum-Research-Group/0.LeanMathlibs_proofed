import Foliation.AllRanks.Global.Stages.PresentationsAndZigzags
import Foliation.AllRanks.Resolution.InvariantChartTheoremsAnyUniverse

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Foliation.AllRanks.Resolution Polynomial

section gen
variable {M : Type*} [CommRing M]

theorem adjoinedRoot_pow (n : ℕ) (F : M) : Foliation.AllRanks.Global.Stages.adjoinedRoot n F ^ n = algebraMap M (Foliation.AllRanks.Global.Stages.RootAdjoinedRing n F) F := by
  have h := AdjoinRoot.mk_self (f := (X ^ n - Polynomial.C F : M[X]))
  rw [_root_.map_sub, _root_.map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
  rw [AdjoinRoot.algebraMap_eq]; exact h

theorem isUnit_adjoinedRoot (n : ℕ) (F : M) (hF : IsUnit F) (hn : 1 ≤ n) : IsUnit (Foliation.AllRanks.Global.Stages.adjoinedRoot n F) := by
  have h : IsUnit (Foliation.AllRanks.Global.Stages.adjoinedRoot n F ^ n) := by rw [Foliation.AllRanks.Global.Stages.adjoinedRoot_pow]; exact hF.map _
  exact (isUnit_pow_iff (by omega)).mp h

theorem derivationDatum_action_add (Δ : DerivationDatum M) (η : Fin Δ.rank → M) (f g : M) : Δ.action η (f + g) = Δ.action η f + Δ.action η g := by
  simp only [DerivationDatum.action, _root_.map_add, mul_add, Finset.sum_add_distrib]

theorem derivationDatum_action_zero (Δ : DerivationDatum M) (η : Fin Δ.rank → M) : Δ.action η 0 = 0 := by
  simp only [DerivationDatum.action, _root_.map_zero, mul_zero, Finset.sum_const_zero]

theorem derivationDatum_action_mul (Δ : DerivationDatum M) (η : Fin Δ.rank → M) (f g : M) :
    Δ.action η (f * g) = f * Δ.action η g + g * Δ.action η f := by
  simp only [DerivationDatum.action, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

theorem rootAdjoinedRing_leibniz_eq_zero {B : Type*} [CommRing B] (n : ℕ) (F : M) (hn : 1 ≤ n)
    (φ : Foliation.AllRanks.Global.Stages.RootAdjoinedRing n F →+* B) (d : Foliation.AllRanks.Global.Stages.RootAdjoinedRing n F → B)
    (hadd : ∀ a b, d (a + b) = d a + d b)
    (hmul : ∀ a b, d (a * b) = φ a * d b + φ b * d a)
    (hM : ∀ f, d (algebraMap M (Foliation.AllRanks.Global.Stages.RootAdjoinedRing n F) f) = 0)
    (hu : IsUnit ((n : B) * φ (Foliation.AllRanks.Global.Stages.adjoinedRoot n F) ^ (n - 1))) : ∀ m, d m = 0 := by
  have hpow : ∀ k : ℕ, d (Foliation.AllRanks.Global.Stages.adjoinedRoot n F ^ (k + 1)) = ((k + 1 : ℕ) : B) * φ (Foliation.AllRanks.Global.Stages.adjoinedRoot n F) ^ k * d (Foliation.AllRanks.Global.Stages.adjoinedRoot n F) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, hmul, ih, _root_.map_pow]
      push_cast
      ring
  have hs : d (Foliation.AllRanks.Global.Stages.adjoinedRoot n F) = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h := hpow k
    rw [Foliation.AllRanks.Global.Stages.adjoinedRoot_pow, hM] at h
    rw [Nat.add_sub_cancel] at hu
    exact (hu.mul_right_eq_zero).mp h.symm
  have h1 : d 1 = 0 := by
    have := hM 1
    rwa [_root_.map_one] at this
  have hpow0 : ∀ k : ℕ, d (Foliation.AllRanks.Global.Stages.adjoinedRoot n F ^ k) = 0 := by
    intro k
    cases k with
    | zero => simpa using h1
    | succ k => rw [hpow, hs, mul_zero]
  intro m
  induction m using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C a =>
      rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]
      exact hM a
    | add p q hp hq => rw [_root_.map_add, hadd, hp, hq, add_zero]
    | monomial k a _ =>
      rw [_root_.map_mul, _root_.map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, ← AdjoinRoot.algebraMap_eq, hmul]
      have := hpow0 (k + 1)
      simp only [Foliation.AllRanks.Global.Stages.adjoinedRoot] at this
      rw [this, hM]
      ring

end gen

theorem unitRootExtensionDatum : Foliation.AllRanks.Global.Stages.UnitRootExtensionDatum := by
  intro M _ Δ n hD hn F hF D1 hc
  obtain ⟨D0, -, huniq, hdat⟩ := AnyUniverse.adjoinUnitRootIsDatum Δ n hD hn F hF
  have hD1 : D1 = D0 := huniq D1 hc
  subst hD1
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hs : IsUnit (Foliation.AllRanks.Global.Stages.adjoinedRoot n F) := Foliation.AllRanks.Global.Stages.isUnit_adjoinedRoot n F hF hn
    exact ⟨hs.unit⁻¹ * D1 i (Foliation.AllRanks.Global.Stages.adjoinedRoot n F), by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩
  · intro q1 hq1 hR1
    have hqR : Δ.ideal ≤ q1.comap (algebraMap M (Foliation.AllRanks.Global.Stages.RootAdjoinedRing n F)) := Ideal.map_le_iff_le_comap.mp hR1
    exact (AnyUniverse.invariantBaseChange Δ (algebraMap M (Foliation.AllRanks.Global.Stages.RootAdjoinedRing n F)) D1 _ q1 hD hdat hc (hq1.comap _) hqR hq1
      rfl).2.1
  · intro Θ hΘ y hy
    change y ∈ Ideal.span _ at hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, hr, rfl⟩ := hx
      have e : (Δ.baseChange (algebraMap M (Foliation.AllRanks.Global.Stages.RootAdjoinedRing n F)) D1).action (fun i => algebraMap M (Foliation.AllRanks.Global.Stages.RootAdjoinedRing n F) (Θ i))
          (algebraMap M (Foliation.AllRanks.Global.Stages.RootAdjoinedRing n F) r) = algebraMap M (Foliation.AllRanks.Global.Stages.RootAdjoinedRing n F) (Δ.action Θ r) := by
        show ∑ i, algebraMap M (Foliation.AllRanks.Global.Stages.RootAdjoinedRing n F) (Θ i) * D1 i (algebraMap M (Foliation.AllRanks.Global.Stages.RootAdjoinedRing n F) r) = _
        simp only [DerivationDatum.action, hc _ r, _root_.map_sum, _root_.map_mul]
      rw [e]
      exact Ideal.mem_map_of_mem _ (hΘ r hr)
    | zero => rw [Foliation.AllRanks.Global.Stages.derivationDatum_action_zero]; exact Ideal.zero_mem _
    | add x y _ _ hx hy => rw [Foliation.AllRanks.Global.Stages.derivationDatum_action_add]; exact Ideal.add_mem _ hx hy
    | smul a x hx0 hx =>
      rw [smul_eq_mul, Foliation.AllRanks.Global.Stages.derivationDatum_action_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hx0)

end Foliation.AllRanks.Global.Stages

end
