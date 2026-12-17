import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
open NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.normSet (ξ x : WittVector p O) : Set O :=
  {c : O | x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_eq_sInf (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x = sInf ((fun c => V.v c) '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.normSet ξ x) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.one_mem_normSet (ξ x : WittVector p O) : (1 : O) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.normSet ξ x := by
  have h1 : (1 : WittVector p O) ∈
      Ideal.span ({WittVector.teichmuller p (1 : O), ξ} : Set (WittVector p O)) := by
    apply Ideal.subset_span
    simp
  show x ∈ Ideal.span ({WittVector.teichmuller p (1 : O), ξ} : Set (WittVector p O))
  rw [(Ideal.eq_top_iff_one _).mpr h1]
  trivial

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.image_normSet_nonempty (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ x : WittVector p O) :
    ((fun c => V.v c) '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.normSet ξ x).Nonempty :=
  ⟨_, 1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.one_mem_normSet ξ x, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_le_of_mem (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ x : WittVector p O} {c : O} (hc : c ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.normSet ξ x) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x ≤ V.v c :=
  csInf_le (OrderBot.bddBelow _) ⟨c, hc, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_congr_span (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'})
    (x : WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
  congr 2
  ext c
  simp only [Set.mem_ofPred_eq]
  have e1 : Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) =
      Ideal.span {WittVector.teichmuller p c} ⊔ Ideal.span {ξ} := Ideal.span_insert _ _
  have e2 : Ideal.span ({WittVector.teichmuller p c, ξ'} : Set (WittVector p O)) =
      Ideal.span {WittVector.teichmuller p c} ⊔ Ideal.span {ξ'} := Ideal.span_insert _ _
  rw [e1, e2, h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.span_le_span_pair (ξ : WittVector p O) (c : O) :
    Ideal.span {ξ} ≤ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) :=
  Ideal.span_mono (by simp)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_congr_mod (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) {x x' : WittVector p O}
    (h : x - x' ∈ Ideal.span {ξ}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x' := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
  congr 2
  ext c
  simp only [Set.mem_ofPred_eq]
  have h' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.span_le_span_pair ξ c h
  constructor
  · intro hx
    have := Ideal.sub_mem _ hx h'
    simpa using this
  · intro hx
    have := Ideal.add_mem _ hx h'
    simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_le_one (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ x : WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x ≤ 1 :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_le_of_mem V (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.one_mem_normSet ξ x)).trans (by simp)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_mul_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ a x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (a * x) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_eq_sInf, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_eq_sInf]
  refine csInf_le_csInf (OrderBot.bddBelow _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.image_normSet_nonempty V ξ x) ?_
  rintro r ⟨c, hc, rfl⟩
  exact ⟨c, show a * x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) from
    Ideal.mul_mem_left _ a hc, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.span_pair_le_of_dvd (ξ : WittVector p O) {c d : O} (hcd : c ∣ d) :
    Ideal.span ({WittVector.teichmuller p d, ξ} : Set (WittVector p O)) ≤
      Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) := by
  obtain ⟨e, rfl⟩ := hcd
  rw [Ideal.span_le]
  intro z hz
  rcases hz with rfl | hz
  · rw [map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · rw [Set.mem_singleton_iff.mp hz]
    exact Ideal.subset_span (by simp)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_add_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ x y : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x + y) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y) := by
  by_contra hlt
  rw [not_le] at hlt
  have hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x + y) := lt_of_le_of_lt (le_max_left _ _) hlt
  have hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x + y) := lt_of_le_of_lt (le_max_right _ _) hlt
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_eq_sInf V ξ x] at hx
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_eq_sInf V ξ y] at hy
  obtain ⟨_, ⟨c, hc, rfl⟩, hcl⟩ := exists_lt_of_csInf_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.image_normSet_nonempty V ξ x) hx
  obtain ⟨_, ⟨d, hd, rfl⟩, hdl⟩ := exists_lt_of_csInf_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.image_normSet_nonempty V ξ y) hy
  have key : ∀ e : O, V.v e < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x + y) → x + y ∈ Ideal.span
      ({WittVector.teichmuller p e, ξ} : Set (WittVector p O)) → False :=
    fun e he hmem => absurd he (not_lt.mpr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_le_of_mem V (show e ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.normSet ξ (x + y) from hmem)))
  have hc' : x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) := hc
  have hd' : y ∈ Ideal.span ({WittVector.teichmuller p d, ξ} : Set (WittVector p O)) := hd
  rcases le_total (V.v d) (V.v c) with hdc | hcd
  · exact key c hcl (Ideal.add_mem _ hc' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.span_pair_le_of_dvd ξ (V.dvd_of_le d c hdc) hd'))
  · exact key d hdl (Ideal.add_mem _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.span_pair_le_of_dvd ξ (V.dvd_of_le c d hcd) hc') hd')

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
