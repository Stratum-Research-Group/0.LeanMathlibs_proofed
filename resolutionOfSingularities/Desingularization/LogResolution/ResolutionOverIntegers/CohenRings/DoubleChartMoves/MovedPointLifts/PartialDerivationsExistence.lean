import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.PartialDerivations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogDerivations
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ChartGluing.PartialDerivativeExistence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe w

namespace DerivationSections

variable {S : Type w} [CommRing S]

lemma derivationOfSection_apply (σ : S →+* TrivSqZeroExt S S) (hσ : ∀ s, (σ s).fst = s) (s : S) :
    Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates.DerivationSections.derivationOfSection σ hσ s = (σ s).snd := rfl

theorem apply_mem_span_pow_of_isPBasisSpanningModPrime {B : Type*} [CommRing B] {p d : ℕ} {t : Fin d → S} (hs : NilpotentLifting.IsPBasisSpanningModPrime p t)
    (j : S →+* B) (δ : S → B) (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = j a * δ b + j b * δ a) (ht : ∀ i, δ (t i) = 0) :
    ∀ k : ℕ, ∀ s, δ s ∈ Ideal.span {(p : B)} ^ k := by
  have h0 : δ 0 = 0 := by
    have := hadd 0 0; rw [add_zero] at this; exact left_eq_add.mp this
  let δh : S →+ B := { toFun := δ, map_zero' := h0, map_add' := hadd }
  have h1 : δ 1 = 0 := by
    have := hmul 1 1; rw [mul_one, map_one, one_mul] at this
    have h2 : δ 1 + δ 1 = δ 1 + 0 := by rw [← this, add_zero]
    exact add_left_cancel h2
  have hnat : ∀ m : ℕ, δ (m : S) = 0 := fun m => by
    have : δ ((m : S)) = δh (m • (1 : S)) := by simp [δh]
    rw [this, map_nsmul]; simp [δh, h1]
  have hpow : ∀ (x : S) (m : ℕ), δ (x ^ (m + 1)) = ((m + 1 : ℕ) : B) * j x ^ m * δ x := by
    intro x m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, hmul, ih, map_pow]; push_cast; ring
  have hmono : ∀ α : Fin d → Fin p, δ (NilpotentLifting.monomial t α) = 0 := by
    intro α
    unfold NilpotentLifting.monomial
    refine Finset.prod_induction _ (fun x => δ x = 0) (fun a b ha hb => by rw [hmul, ha, hb]; ring) h1 ?_
    intro i _
    rcases Nat.eq_zero_or_eq_succ_pred (α i : ℕ) with h | h
    · rw [h, pow_zero]; exact h1
    · rw [h, hpow, ht, mul_zero]
  intro k
  induction k with
  | zero => intro s; simp
  | succ k ih =>
    intro s
    obtain ⟨c, s', rfl⟩ := hs s
    have hpk : ∀ x ∈ Ideal.span {(p : B)} ^ k, (p : B) * x ∈ Ideal.span {(p : B)} ^ (k + 1) := fun x hx => by
      rw [pow_succ']; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hx
    have hsum : δ (∑ α, c α ^ p * NilpotentLifting.monomial t α) = ∑ α, δ (c α ^ p * NilpotentLifting.monomial t α) :=
      map_sum δh _ _
    rw [hadd, hsum]
    refine Ideal.add_mem _ (Ideal.sum_mem _ fun α _ => ?_) ?_
    · rw [hmul, hmono, mul_zero, zero_add]
      refine Ideal.mul_mem_left _ _ ?_
      rcases Nat.eq_zero_or_eq_succ_pred p with h | h
      · have hc : c α ^ p = 1 := by rw [h, pow_zero]
        rw [hc, h1]; exact Ideal.zero_mem _
      · have h' : p.pred + 1 = p := h.symm
        have hc : c α ^ p = c α ^ (p.pred + 1) := by rw [h']
        rw [hc, hpow, h', mul_comm (p : B), mul_assoc]
        exact Ideal.mul_mem_left _ _ (hpk _ (ih _))
    · rw [hmul, hnat, mul_zero, add_zero, map_natCast]
      exact hpk _ (ih s')

end DerivationSections

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.DerivationSections

variable {p n : ℕ} {S : Type w} [CommRing S]

lemma exists_derivation_apply_coord_eq_ite [Fact p.Prime] (C : StrictLogChart p n S) (l : Fin n) :
    ∃ D : Derivation ℤ S S, ∀ m, D (C.coord m) = if l = m then 1 else 0 := by
  obtain ⟨D, hD, -⟩ := existsUnique_derivation_of_isPBasisPair p Fact.out C.coord C.fpair l
  exact ⟨D, fun m => by rw [hD m]; simp only [eq_comm]⟩

lemma derivation_eq_of_apply_coord_eq (C : StrictLogChart p n S) (D D' : Derivation ℤ S S)
    (h : ∀ m, D (C.coord m) = D' (C.coord m)) : D = D' := by
  ext s
  have hs := NilpotentLifting.isPBasisSpanningModPrime_of_isPBasis C.fpair.2.2
  have hz := DerivationOfLift.eq_zero_of_forall_mem_pow C.fpair.2.1.toIsHausdorff (D s - D' s)
    (apply_mem_span_pow_of_isPBasisSpanningModPrime hs (RingHom.id S) (fun x => D x - D' x)
      (fun a b => by simp only [map_add]; ring)
      (fun a b => by simp only [Derivation.leibniz, smul_eq_mul, RingHom.id_apply]; ring)
      (fun i => by simp only [sub_eq_zero]; exact h i) · s)
  exact sub_eq_zero.mp hz

theorem existsUniquePartialDerivations (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type w) [CommRing S] : ExistsUniquePartialDerivations p n S := by
  intro C
  refine ⟨⟨fun l => (exists_derivation_apply_coord_eq_ite C l).choose, fun l m => (exists_derivation_apply_coord_eq_ite C l).choose_spec m⟩,
    fun D D' hD hD' => funext fun l => derivation_eq_of_apply_coord_eq C _ _ fun m => by rw [hD, hD']⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.DerivationSections
export Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates.DerivationSections (derivationOfSection)
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.DerivationSections
