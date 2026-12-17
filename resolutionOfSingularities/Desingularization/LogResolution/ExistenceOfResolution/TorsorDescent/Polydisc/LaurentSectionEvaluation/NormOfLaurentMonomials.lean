import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.NormOfLaurentMonomials
open scoped BigOperators
open NNReal
section
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {ξ : WittVector p O}
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.exists_untiltFieldNorm_zpow_eq (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {L : Subalgebra k K'}
    (f : L →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (y : K') (hy : y ∈ L) (hy' : y⁻¹ ∈ L) (hne : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f ⟨y, hy⟩) ≠ 0) (m : ℤ) :
    ∃ h : y ^ m ∈ L, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f ⟨y ^ m, h⟩) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f ⟨y, hy⟩) ^ m := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hne
    have : (⟨0, hy⟩ : L) = 0 := rfl
    rw [this, map_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_zero hC hξ]
  have hinv : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f ⟨y⁻¹, hy'⟩) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f ⟨y, hy⟩))⁻¹ := by
    have h1 : (⟨y⁻¹, hy'⟩ : L) * ⟨y, hy⟩ = 1 := Subtype.ext (by simp [hy0])
    have h2 := congrArg (fun z => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f z)) h1
    simp only [map_mul, map_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_mul hC hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_one hC hN hξ] at h2
    exact eq_inv_of_mul_eq_one_left h2
  rcases m with n | n
  · refine ⟨by simpa using pow_mem hy n, ?_⟩
    have : (⟨y ^ (Int.ofNat n), by simpa using pow_mem hy n⟩ : L) = ⟨y, hy⟩ ^ n := Subtype.ext (by simp)
    rw [this, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_pow hC hN hξ]; simp
  · have hm : y ^ (Int.negSucc n) = (y⁻¹) ^ (n + 1) := by rw [zpow_negSucc, inv_pow]
    refine ⟨by rw [hm]; exact pow_mem hy' _, ?_⟩
    have : (⟨y ^ (Int.negSucc n), by rw [hm]; exact pow_mem hy' _⟩ : L) = ⟨y⁻¹, hy'⟩ ^ (n + 1) :=
      Subtype.ext (by simp [hm])
    rw [this, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_pow hC hN hξ, hinv, zpow_negSucc, inv_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.exists_untiltFieldNorm_prod_eq (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {L : Subalgebra k K'}
    (f : L →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) {ι : Type*} (s : Finset ι) (w : ι → K') (t : ι → ℝ≥0)
    (h : ∀ i ∈ s, ∃ hw : w i ∈ L, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f ⟨w i, hw⟩) = t i) :
    ∃ hw : (∏ i ∈ s, w i) ∈ L, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f ⟨_, hw⟩) = ∏ i ∈ s, t i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using L.one_mem, ?_⟩
    have : (⟨∏ i ∈ (∅ : Finset ι), w i, by simpa using L.one_mem⟩ : L) = 1 := Subtype.ext (by simp)
    rw [this, map_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_one hC hN hξ]; simp
  | insert a s ha ih =>
    obtain ⟨hs, hs'⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨ha', ha''⟩ := h a (Finset.mem_insert_self a s)
    have hm : (∏ i ∈ insert a s, w i) ∈ L := by rw [Finset.prod_insert ha]; exact mul_mem ha' hs
    refine ⟨hm, ?_⟩
    have : (⟨∏ i ∈ insert a s, w i, hm⟩ : L) = ⟨w a, ha'⟩ * ⟨_, hs⟩ :=
      Subtype.ext (by simp [Finset.prod_insert ha])
    rw [this, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_mul hC hξ, ha'', hs', Finset.prod_insert ha]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.exists_untiltFieldNorm_laurentMonomial_eq (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {L : Subalgebra k K'}
    (f : L →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) {n l : ℕ} (xs : Finset (Fin n)) (x : Fin n → K') (v : Fin l → K')
    (hx : ∀ i ∈ xs, x i ∈ L) (hx' : ∀ i ∈ xs, (x i)⁻¹ ∈ L) (hv : ∀ j, v j ∈ L) (hv' : ∀ j, (v j)⁻¹ ∈ L)
    (r : Fin n → ℝ≥0) (s : Fin l → ℝ≥0)
    (hr : ∀ i (hi : i ∈ xs), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f ⟨x i, hx i hi⟩) = r i) (hs : ∀ j, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f ⟨v j, hv j⟩) = s j)
    (hr0 : ∀ i ∈ xs, r i ≠ 0) (hs0 : ∀ j, s j ≠ 0) (a : Fin n → ℤ) (b : Fin l → ℤ) (ha : ∀ i, i ∉ xs → a i = 0) :
    ∃ h : (∏ i, x i ^ a i) * (∏ j, v j ^ b j) ∈ L,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f ⟨_, h⟩) = (∏ i, r i ^ a i) * ∏ j, s j ^ b j := by
  obtain ⟨h1, h1'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.exists_untiltFieldNorm_prod_eq hC hN hξ f Finset.univ (fun i => x i ^ a i) (fun i => r i ^ a i) (by
    intro i _
    by_cases hi : i ∈ xs
    · obtain ⟨hm, hm'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.exists_untiltFieldNorm_zpow_eq hC hN hξ f (x i) (hx i hi) (hx' i hi) (by rw [hr i hi]; exact hr0 i hi) (a i)
      exact ⟨hm, by rw [hm', hr i hi]⟩
    · have h0 := ha i hi
      refine ⟨by simp [h0, L.one_mem], ?_⟩
      have : (⟨x i ^ a i, by simp [h0, L.one_mem]⟩ : L) = 1 := Subtype.ext (by simp [h0])
      rw [this, map_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_one hC hN hξ, h0, zpow_zero])
  obtain ⟨h2, h2'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.exists_untiltFieldNorm_prod_eq hC hN hξ f Finset.univ (fun j => v j ^ b j) (fun j => s j ^ b j) (by
    intro j _
    obtain ⟨hm, hm'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.exists_untiltFieldNorm_zpow_eq hC hN hξ f (v j) (hv j) (hv' j) (by rw [hs j]; exact hs0 j) (b j)
    exact ⟨hm, by rw [hm', hs j]⟩)
  refine ⟨mul_mem h1 h2, ?_⟩
  have : (⟨_, mul_mem h1 h2⟩ : L) = ⟨_, h1⟩ * ⟨_, h2⟩ := rfl
  rw [this, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_mul hC hξ, h1', h2']
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.NormOfLaurentMonomials
