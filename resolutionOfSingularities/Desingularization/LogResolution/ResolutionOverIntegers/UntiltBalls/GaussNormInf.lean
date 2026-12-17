import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PPowTeichmullerIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace GaussNormMultiplicativity

variable (V : PerfectCompleteValuation p O) {n : ℕ}

def MemSpanTeichmullerAdd (Φ' : MvPowerSeries (Fin n) (WittVector p O)) (c : O)
    (g : MvPowerSeries (Fin n) (WittVector p O)) : Prop :=
  ∃ g' k : MvPowerSeries (Fin n) (WittVector p O), IsRestricted V g' ∧ IsRestricted V k ∧
    g = algebraMap (WittVector p O) _ (WittVector.teichmuller p c) * g' + Φ' * k

lemma gaussNorm_eq_sInf (Φ' g : MvPowerSeries (Fin n) (WittVector p O)) :
    gaussNorm V Φ' g = sInf ((fun a => V.v a) '' {a | MemSpanTeichmullerAdd V Φ' a g}) := rfl

noncomputable def pSubTeichmullerMul (π₀ : O) (h' : MvPowerSeries (Fin n) (WittVector p O)) :
    MvPowerSeries (Fin n) (WittVector p O) :=
  algebraMap (WittVector p O) _ (p : WittVector p O) -
    algebraMap (WittVector p O) _ (WittVector.teichmuller p π₀) * h'

lemma rescaleByTeichmuller_algebraMap (ρ : O) (x : WittVector p O) :
    rescaleByTeichmuller (p := p) (n := n) ρ
        (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) x) =
      algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) x := by
  ext I
  rw [algebraMap_eq_C, rescaleByTeichmuller, MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

lemma rescaleByTeichmuller_distinguishedPowerSeries (π₀ ρ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) :
    rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h) = pSubTeichmullerMul π₀ (rescaleByTeichmuller ρ h) := by
  rw [distinguishedPowerSeries, pSubTeichmullerMul, map_sub, map_mul, rescaleByTeichmuller_algebraMap, rescaleByTeichmuller_algebraMap]

lemma isRestricted_rescaleByTeichmuller {ρ : O} (hρ : V.v ρ < 1) (h : MvPowerSeries (Fin n) (WittVector p O)) :
    IsRestricted V (rescaleByTeichmuller ρ h) := by
  classical
  apply isRestricted_of_isRestrictedMod V
  intro ϖ hϖ hv m
  obtain ⟨N, hN⟩ := UntiltDomain.exists_pow_v_le V hρ hϖ
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at hN; exact absurd (lt_of_le_of_lt hN hv) (lt_irrefl _)
    · exact h
  obtain ⟨d, hd⟩ := V.dvd_of_le (ρ ^ N) ϖ (by rw [map_pow]; exact hN)
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => N))).subset ?_
  intro I hI
  simp only [Set.mem_ofPred_eq, Set.mem_Iic] at hI ⊢
  intro i
  by_contra hlt
  push Not at hlt
  apply hI
  rw [rescaleByTeichmuller, MvPowerSeries.coeff_rescale]
  apply Ideal.mul_mem_right
  have hi : i ∈ I.support := by
    rw [Finsupp.mem_support_iff]; simp at hlt; omega
  have h1 : WittVector.teichmuller p ρ ^ N ∣
      I.prod fun _ m => WittVector.teichmuller p ρ ^ m := by
    refine dvd_trans (pow_dvd_pow _ ?_)
      (Finset.dvd_prod_of_mem (fun s => WittVector.teichmuller p ρ ^ I s) hi)
    simp at hlt; omega
  obtain ⟨e, he⟩ := h1
  rw [he, ← map_pow, hd, map_mul, mul_assoc]
  exact teichmuller_mul_mem_idealPPowTeichmuller ϖ m _

lemma dvd_coeff_zero_coeff_of_eq_teichmuller_mul_add {π₀ c : O} {h' g g' k : MvPowerSeries (Fin n) (WittVector p O)} (hc : c ∣ π₀)
    (hg : g = algebraMap (WittVector p O) _ (WittVector.teichmuller p c) * g' + pSubTeichmullerMul π₀ h' * k)
    (I : Fin n →₀ ℕ) :
    c ∣ (WittVector.constantCoeff : WittVector p O →+* O) (MvPowerSeries.coeff I g) := by
  have : MvPowerSeries.coeff I g =
      WittVector.teichmuller p c * MvPowerSeries.coeff I g' +
      (p : WittVector p O) * MvPowerSeries.coeff I k -
        WittVector.teichmuller p π₀ * MvPowerSeries.coeff I (h' * k) := by
    rw [hg, pSubTeichmullerMul, sub_mul, mul_assoc, map_add, map_sub, coeff_algebraMap_mul, coeff_algebraMap_mul, coeff_algebraMap_mul]
    ring
  rw [this, map_sub, map_add, map_mul, map_mul, map_mul, coeff_zero_teichmuller, coeff_zero_teichmuller, coeff_zero_p, zero_mul, add_zero]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left hc _)

end GaussNormMultiplicativity

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
