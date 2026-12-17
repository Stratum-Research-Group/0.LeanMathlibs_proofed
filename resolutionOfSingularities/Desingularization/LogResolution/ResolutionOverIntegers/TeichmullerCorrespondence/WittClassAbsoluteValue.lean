import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.EvalEqOneInterpolation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormTeichmullerDifference
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : PerfectCompleteValuation p O) (hC : UntiltFieldIsValued V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) [IsDomain (UntiltRing V ξ)]

noncomputable def untiltFieldAbsoluteValue : AbsoluteValue (UntiltField V ξ) ℝ where
  toFun z := (untiltFieldNorm V ξ z : ℝ)
  map_mul' x y := by rw [(hC ξ hξ).2.2.1 x y, NNReal.coe_mul]
  nonneg' _ := NNReal.coe_nonneg _
  eq_zero' z := by
    rw [NNReal.coe_eq_zero]; exact (hC ξ hξ).2.2.2.2.1 z
  add_le' x y := by
    have h := (hC ξ hξ).2.2.2.1 x y
    have : (untiltFieldNorm V ξ (x + y) : ℝ) ≤ max (untiltFieldNorm V ξ x : ℝ) (untiltFieldNorm V ξ y) := by exact_mod_cast h
    exact this.trans (max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

theorem untiltFieldAbsoluteValue_apply (z : UntiltField V ξ) : untiltFieldAbsoluteValue V hC hξ z = (untiltFieldNorm V ξ z : ℝ) := rfl

theorem isNonarchimedean_untiltFieldAbsoluteValue : IsNonarchimedean (untiltFieldAbsoluteValue V hC hξ) := fun x y => by
  simp only [untiltFieldAbsoluteValue_apply]
  exact_mod_cast (hC ξ hξ).2.2.2.1 x y

noncomputable abbrev wittClass (x : WittVector p O) : UntiltField V ξ := algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ x)

theorem untiltFieldAbsoluteValue_wittClass (x : WittVector p O) : untiltFieldAbsoluteValue V hC hξ (wittClass V x) = (untiltNorm V ξ x : ℝ) := by
  rw [untiltFieldAbsoluteValue_apply, (hC ξ hξ).2.2.2.2.2.1, (hC ξ hξ).1]

theorem exists_untiltFieldAbsoluteValue_eq (hN : UntiltNormIsValuation V) : ∀ r : ℝ, 0 < r → r < 1 → ∃ y : UntiltField V ξ, untiltFieldAbsoluteValue V hC hξ y = r := by
  intro r hr0 hr1
  obtain ⟨c, hc⟩ := V.exists_val ⟨r, hr0.le⟩ (by exact_mod_cast hr0) (by exact_mod_cast hr1.le)
  refine ⟨wittClass V (WittVector.teichmuller p c), ?_⟩
  rw [untiltFieldAbsoluteValue_wittClass, (hN ξ hξ).1 c, hc]; rfl

theorem exists_wittClass_eq_of_le_one (z : UntiltField V ξ) (hz : untiltFieldAbsoluteValue V hC hξ z ≤ 1) : ∃ x : WittVector p O, z = wittClass V x := by
  have : untiltFieldNorm V ξ z ≤ 1 := by rw [untiltFieldAbsoluteValue_apply] at hz; exact_mod_cast hz
  obtain ⟨y, rfl⟩ := ((hC ξ hξ).2.2.2.2.2.2 z).1 this
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨x, rfl⟩

theorem infiniteResidueField_untiltFieldAbsoluteValue (hN : UntiltNormIsValuation V) (hS : SharpSurjective V) : InfiniteResidueField (untiltFieldAbsoluteValue V hC hξ) := by
  classical
  intro S
  have hc : ∀ s : UntiltField V ξ, ∃ c : O, untiltFieldAbsoluteValue V hC hξ s ≤ 1 → s = wittClass V (WittVector.teichmuller p c) := by
    intro s
    by_cases hs : untiltFieldAbsoluteValue V hC hξ s ≤ 1
    · obtain ⟨x, rfl⟩ := exists_wittClass_eq_of_le_one V hC hξ s hs
      obtain ⟨c, hxc⟩ := hS ξ hξ x
      refine ⟨c, fun _ => ?_⟩
      unfold wittClass; congr 1
      exact Ideal.Quotient.eq.mpr hxc
    · exact ⟨0, fun h => absurd h hs⟩
  choose c hcs using hc
  obtain ⟨a, ha⟩ := V.res_infinite (insert 0 (S.image c))
  have ha0 : V.v a = 1 := by simpa using ha 0 (Finset.mem_insert_self _ _)
  refine ⟨wittClass V (WittVector.teichmuller p a), ?_, ?_⟩
  · rw [untiltFieldAbsoluteValue_wittClass, (hN ξ hξ).1 a, ha0]; rfl
  · intro s hs hs1
    rw [hcs s hs1]
    have e : (wittClass V (WittVector.teichmuller p a) - wittClass V (WittVector.teichmuller p (c s)) : UntiltField V ξ)
        = wittClass V (WittVector.teichmuller p a - WittVector.teichmuller p (c s)) := by
      unfold wittClass; rw [map_sub, map_sub]
    rw [e, untiltFieldAbsoluteValue_wittClass]
    have hts := CorrespondencePreservesDist.max_untiltNorm_teichmuller_sub_div_eq V hN hξ a (c s) 1 (by rw [map_one]; exact one_pos)
      (by rw [map_one]; exact V.le_one _)
    have has : V.v (a - c s) = 1 := ha (c s) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c hs))
    rw [map_one, div_one, div_one, has] at hts
    have hp' : untiltNorm V ξ (p : WittVector p O) < 1 := (hN ξ hξ).2.2.2.2.2.2.2.2.2.2
    have : untiltNorm V ξ (WittVector.teichmuller p a - WittVector.teichmuller p (c s)) = 1 := by
      rcases le_total (untiltNorm V ξ (WittVector.teichmuller p a - WittVector.teichmuller p (c s)))
          (untiltNorm V ξ (p : WittVector p O)) with h | h
      · rw [max_eq_right h, max_eq_left hp'.le] at hts; exact absurd hts (ne_of_lt hp')
      · rw [max_eq_left h, max_eq_left hp'.le] at hts; exact hts
    rw [this]; rfl
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
