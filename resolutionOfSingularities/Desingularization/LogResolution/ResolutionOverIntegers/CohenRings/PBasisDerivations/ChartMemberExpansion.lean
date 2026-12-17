import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.PBasisDerivations.MonomialChartPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.AdicLiftingCharP

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedTaylorPresentation.MemberExpansion

open MvPowerSeries

section
variable {σ : Type*} {R : Type*} [CommRing R]

theorem constantCoeff_eq_zero_of_mem_span_X {F : MvPowerSeries σ R} (h : F ∈ Ideal.span (Set.range (X (σ := σ) (R := R)))) :
    constantCoeff F = 0 := by
  have : Ideal.span (Set.range (X (σ := σ) (R := R))) ≤ RingHom.ker (constantCoeff (σ := σ) (R := R)) := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; simp
  exact this h

theorem mem_span_X_of_coeff_eq_zero_of_vanishing_on_finset [DecidableEq σ] (S : Finset σ) : ∀ F : MvPowerSeries σ R,
    (∀ d : σ →₀ ℕ, (∀ j ∈ S, d j = 0) → coeff d F = 0) → F ∈ Ideal.span (Set.range (X (σ := σ) (R := R))) := by
  induction S using Finset.induction_on with
  | empty =>
    intro F hF
    have : F = 0 := by ext d; simpa using hF d (by simp)
    rw [this]; exact Ideal.zero_mem _
  | insert i S hi ih =>
    intro F hF
    let Rr : MvPowerSeries σ R := fun d => if d i = 0 then coeff d F else 0
    have hRc : ∀ d, coeff d Rr = if d i = 0 then coeff d F else 0 := fun d => rfl
    obtain ⟨Q, hQ⟩ : X i ∣ F - Rr := by
      rw [X_dvd_iff]; intro m hm; simp [hRc, hm]
    have hR : Rr ∈ Ideal.span (Set.range (X (σ := σ) (R := R))) := ih Rr fun d hd => by
      rw [hRc]; split_ifs with h
      · exact hF d (by simp only [Finset.forall_mem_insert]; exact ⟨h, hd⟩)
      · rfl
    have : F = X i * Q + Rr := by rw [← hQ]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)) hR

theorem mem_span_X_of_constantCoeff_eq_zero [Finite σ] (F : MvPowerSeries σ R) (h : constantCoeff F = 0) :
    F ∈ Ideal.span (Set.range (X (σ := σ) (R := R))) := by
  classical
  cases nonempty_fintype σ
  refine mem_span_X_of_coeff_eq_zero_of_vanishing_on_finset Finset.univ F fun d hd => ?_
  have : d = 0 := by ext j; simpa using hd j (Finset.mem_univ j)
  subst this; rw [coeff_zero_eq_constantCoeff_apply]; exact h

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedTaylorPresentation.MemberExpansion
