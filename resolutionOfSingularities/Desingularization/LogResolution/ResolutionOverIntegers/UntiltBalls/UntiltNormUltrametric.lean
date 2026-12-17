import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace UntiltNormSymmetry

theorem untiltNorm_le_untiltNorm_symm (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (ξ ξ' : WittVector p O)
    (hξ : IsDistinguished V ξ) (hξ' : IsDistinguished V ξ') : untiltNorm V ξ' ξ ≤ untiltNorm V ξ ξ' := by
  obtain ⟨hT, hmul, -, -, -, hle1, hcong, -, -, -, -⟩ := hN ξ hξ
  obtain ⟨hT', -, -, -, -, -, -, hdiv', hval', -, -⟩ := hN ξ' hξ'
  obtain ⟨a, ha⟩ := hval' ξ
  obtain ⟨z, hz⟩ := hdiv' (WittVector.teichmuller p a) ξ (le_of_eq (by rw [hT', ha]))
  obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp hz
  have h1 : untiltNorm V ξ (WittVector.teichmuller p a) = untiltNorm V ξ (ξ' * m) := by
    apply hcong
    rw [Ideal.mem_span_singleton']
    exact ⟨z, by rw [mul_comm ξ' m, hm]; ring⟩
  rw [ha, ← hT a, h1, hmul]
  exact mul_le_of_le_one_right zero_le (hle1 m)

theorem untiltNorm_le_max (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (ξ ξ' : WittVector p O)
    (hξ : IsDistinguished V ξ) (hξ' : IsDistinguished V ξ') (g : WittVector p O) :
    untiltNorm V ξ g ≤ max (untiltNorm V ξ' g) (untiltNorm V ξ' ξ) := by
  have hU := untiltNorm_le_untiltNorm_symm V hN ξ' ξ hξ' hξ
  obtain ⟨hT, hmul, hadd, -, -, hle1, -, -, -, -, -⟩ := hN ξ hξ
  obtain ⟨-, -, -, hle', -, -, -, -, hval', -, -⟩ := hN ξ' hξ'
  obtain ⟨a, ha⟩ : ∃ a, max (untiltNorm V ξ' g) (untiltNorm V ξ' ξ) = V.v a := by
    rcases le_total (untiltNorm V ξ' g) (untiltNorm V ξ' ξ) with h | h
    · rw [max_eq_right h]; exact hval' _
    · rw [max_eq_left h]; exact hval' _
  have hg : g ∈ Ideal.span ({WittVector.teichmuller p a, ξ'} : Set (WittVector p O)) :=
    (hle' g a).mp (by rw [← ha]; exact le_max_left _ _)
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.mp hg
  rw [ha, ← hcd]
  refine le_trans (hadd _ _) (max_le ?_ ?_)
  · rw [hmul, hT]; exact mul_le_of_le_one_left zero_le (hle1 c)
  · rw [hmul]
    refine le_trans (mul_le_of_le_one_left zero_le (hle1 d)) ?_
    rw [← ha]; exact le_trans hU (le_max_right _ _)

end UntiltNormSymmetry

theorem untiltNormSymmUltrametric_of_untiltNormIsValuation (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) : UntiltNormSymmUltrametric V := fun ξ ξ' hξ hξ' =>
  ⟨le_antisymm (UntiltNormSymmetry.untiltNorm_le_untiltNorm_symm V hN ξ ξ' hξ hξ') (UntiltNormSymmetry.untiltNorm_le_untiltNorm_symm V hN ξ' ξ hξ' hξ),
    fun g => UntiltNormSymmetry.untiltNorm_le_max V hN ξ ξ' hξ hξ' g⟩

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
