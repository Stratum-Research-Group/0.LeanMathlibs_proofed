import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.DistinguishedMulSpan
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace GaussNormMultiplicativity

variable (V : PerfectCompleteValuation p O) {n : ℕ}

lemma coeff_mem_of_forall_coeff_mul_mem {Φ' w : MvPowerSeries (Fin n) (WittVector p O)} {J : Ideal (WittVector p O)}
    (hξc : ∀ z, MvPowerSeries.constantCoeff Φ' * z ∈ J → z ∈ J)
    (h : ∀ I, MvPowerSeries.coeff I (Φ' * w) ∈ J) (I : Fin n →₀ ℕ) :
    MvPowerSeries.coeff I w ∈ J := by
  classical
  refine WellFoundedLT.induction (motive := fun I => MvPowerSeries.coeff I w ∈ J) I (fun I ih => ?_)
  have h0 := h I
  rw [MvPowerSeries.coeff_mul] at h0
  have hmem : ((0 : Fin n →₀ ℕ), I) ∈ Finset.antidiagonal I := by simp
  rw [← Finset.add_sum_erase _ _ hmem] at h0
  have hrest : ∑ x ∈ (Finset.antidiagonal I).erase ((0 : Fin n →₀ ℕ), I),
      MvPowerSeries.coeff x.1 Φ' * MvPowerSeries.coeff x.2 w ∈ J := by
    refine Ideal.sum_mem _ (fun x hx => ?_)
    rw [Finset.mem_erase, Finset.mem_antidiagonal] at hx
    obtain ⟨hx2, hx1⟩ := hx
    apply Ideal.mul_mem_left
    apply ih
    refine lt_of_le_of_ne (hx1 ▸ le_add_self) ?_
    intro heq
    apply hx2
    have : x.1 = 0 := by
      have := hx1
      rw [heq] at this
      exact add_eq_right.1 this
    ext1 <;> simp [this, heq]
  have := (Ideal.add_mem_iff_left _ hrest).1 h0
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at this
  exact hξc _ this

lemma memSpanTeichmullerAdd_of_teichmuller_mul_eq {Φ' x u w : MvPowerSeries (Fin n) (WittVector p O)} {e s : O} (he : e ≠ 0)
    (hξc : ∀ z, MvPowerSeries.constantCoeff Φ' * z ∈ Ideal.span {WittVector.teichmuller p e} →
      z ∈ Ideal.span {WittVector.teichmuller p e})
    (hu : IsRestricted V u) (hw : IsRestricted V w)
    (heq : algebraMap (WittVector p O) _ (WittVector.teichmuller p e) * x =
      algebraMap (WittVector p O) _ (WittVector.teichmuller p (e * s)) * u + Φ' * w) :
    MemSpanTeichmullerAdd V Φ' s x := by
  have := UntiltDomain.isDomain V
  have hΦw : Φ' * w = algebraMap (WittVector p O) _ (WittVector.teichmuller p e) *
      (x - algebraMap (WittVector p O) _ (WittVector.teichmuller p s) * u) := by
    rw [mul_sub, ← mul_assoc, ← map_mul, ← map_mul, heq]; ring
  have h1 : ∀ I, MvPowerSeries.coeff I (Φ' * w) ∈ Ideal.span {WittVector.teichmuller p e} :=
    fun I => by
      rw [hΦw, coeff_algebraMap_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have h2 := coeff_mem_of_forall_coeff_mul_mem hξc h1
  choose w'' hw'' using fun I => Ideal.mem_span_singleton'.1 (h2 I)
  obtain ⟨W, hW⟩ : ∃ W : MvPowerSeries (Fin n) (WittVector p O),
      ∀ I, MvPowerSeries.coeff I W = w'' I :=
    ⟨fun I => w'' I, fun _ => rfl⟩
  have hwW : w = algebraMap (WittVector p O) _ (WittVector.teichmuller p e) * W := by
    ext I
    rw [coeff_algebraMap_mul, hW, ← hw'' I]
    ring
  have hwK := isRestrictedMod_of_isRestricted V hw
  have hWr : IsRestricted V W := isRestricted_of_isRestrictedMod V (fun ϖ hϖ hv m => by
    have hϖe : ϖ * e ≠ 0 := mul_ne_zero hϖ he
    have hv' : V.v (ϖ * e) < 1 := by
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (V.le_one e)) hv
    refine (hwK _ hϖe hv' m).subset ?_
    intro I hI
    simp only [Set.mem_ofPred_eq] at hI ⊢
    intro hmem
    apply hI
    rw [hW]
    apply mem_idealPPowTeichmuller_of_teichmuller_mul_mem V he
    rw [mul_comm (WittVector.teichmuller p e) (w'' I), hw'' I]
    exact hmem)
  refine ⟨u, W, hu, hWr, ?_⟩
  have : IsDomain (MvPowerSeries (Fin n) (WittVector p O)) := NoZeroDivisors.to_isDomain _
  have hne : algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
      (WittVector.teichmuller p e) ≠ 0 := by
    intro h0
    have := congrArg (MvPowerSeries.coeff (0 : Fin n →₀ ℕ)) h0
    rw [algebraMap_eq_C, MvPowerSeries.coeff_C, if_pos rfl, map_zero] at this
    exact teichmuller_ne_zero he this
  apply mul_left_cancel₀ hne
  rw [heq, hwW]
  simp only [map_mul]
  ring

end GaussNormMultiplicativity

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
