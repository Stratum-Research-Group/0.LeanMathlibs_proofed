import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelSubgroups.ResidueRepresentation
open MvPolynomial

universe u
noncomputable section
namespace Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j) (A : DeckGroupExhaustion U) (n : ℕ)

lemma isIsometry_of_mem_finiteSubgroup : ∀ δ ∈ A.E n, IsIsometry U δ := fun δ h => A.grp.iso δ (A.le n h)

lemma exists_finiteSubgroup_residueRingMap_reduction_eq {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ)
    (hfix : ∀ y : unitBall U, (y : P) ∈ invariantSubring U (A.E n) → residueRingMap U θ (A.grp.iso θ hθ) (reduction U y) = reduction U y)
    (y : unitBall U) : ∃ ε : A.E n, residueRingMap U θ (A.grp.iso θ hθ) (reduction U y) =
      residueRingMap U ε (isIsometry_of_mem_finiteSubgroup U A n ε ε.2) (reduction U y) := by
  classical
  letI := (A.fin n).fintype
  set q := orbitCharpoly U (A.E n) (A.fin n) (isIsometry_of_mem_finiteSubgroup U A n) y with hq
  set qb := q.map (reduction U) with hqb
  have h0 : qb.eval (reduction U y) = 0 := by
    rw [hqb, Polynomial.eval_map, Polynomial.eval₂_at_apply, orbitCharpoly_eval_self, map_zero]
  have hmapθ : qb.map (residueRingMap U θ (A.grp.iso θ hθ)) = qb := by
    ext i
    rw [Polynomial.coeff_map, hqb, Polynomial.coeff_map]
    exact hfix _ (orbitCharpoly_coeff_mem_invariantSubring U (A.E n) (A.fin n) (isIsometry_of_mem_finiteSubgroup U A n) y i)
  have h1 : qb.eval (residueRingMap U θ (A.grp.iso θ hθ) (reduction U y)) = 0 := by
    rw [← hmapθ, Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero]
  have hprod : qb = ∏ δ : A.E n,
      (Polynomial.X - Polynomial.C (residueRingMap U δ (isIsometry_of_mem_finiteSubgroup U A n δ δ.2) (reduction U y))) := by
    rw [hqb, hq, orbitCharpoly, Polynomial.map_prod]
    congr 1
    funext δ
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, residueRingMap_reduction]
  rw [hprod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h1
  obtain ⟨ε, -, hε⟩ := h1
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hε
  exact ⟨ε, hε⟩

theorem mem_finiteSubgroup_of_residueRingMap_reduction_eq [Infinite (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')] {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ)
    (hfix : ∀ y : unitBall U, (y : P) ∈ invariantSubring U (A.E n) → residueRingMap U θ (A.grp.iso θ hθ) (reduction U y) = reduction U y) :
    θ ∈ A.E n := by
  classical
  haveI : Finite (A.E n) := (A.fin n).to_subtype
  let r : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' → residueRing U := fun t => ∑ a : Fin U.M, residueFieldToResidueRing U t ^ (a : ℕ) * reduction U (frameInUnitBall U a)
  choose y hy using fun t => reduction_surjective U (r t)
  choose ε hε using fun t => exists_finiteSubgroup_residueRingMap_reduction_eq U A n hθ hfix (y t)
  obtain ⟨ε₀, hinf⟩ := Finite.exists_infinite_fiber ε
  have hmθ : IsCloseToIdentityOnBaseField U θ := A.grp.base θ hθ
  have hmε : IsCloseToIdentityOnBaseField U ε₀ := A.grp.base ε₀ (A.le n ε₀.2)
  let d : Fin U.M → residueRing U := fun a => residueRingMap U θ (A.grp.iso θ hθ) (reduction U (frameInUnitBall U a)) -
    residueRingMap U ε₀ (isIsometry_of_mem_finiteSubgroup U A n ε₀ ε₀.2) (reduction U (frameInUnitBall U a))
  let Q : Polynomial (residueRing U) := ∑ a : Fin U.M, Polynomial.C (d a) * Polynomial.X ^ (a : ℕ)
  have hQroot : ∀ t ∈ ε ⁻¹' {ε₀}, Q.IsRoot (residueFieldToResidueRing U t) := by
    intro t ht
    have ht' : ε t = ε₀ := ht
    have e := hε t
    rw [hy t, ht'] at e
    simp only [r, map_sum, map_mul, map_pow, residueRingMap_residueFieldToResidueRing U (A.grp.iso θ hθ) hmθ,
      residueRingMap_residueFieldToResidueRing U (isIsometry_of_mem_finiteSubgroup U A n ε₀ ε₀.2) hmε] at e
    rw [Polynomial.IsRoot, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, d]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at e
    rw [← e]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hi : (ε ⁻¹' {ε₀}).Infinite := Set.infinite_coe_iff.1 hinf
    have himg := hi.image (RingHom.injective (residueFieldToResidueRing U)).injOn
    refine himg.mono ?_
    rintro z ⟨t, ht, rfl⟩
    exact hQroot t ht
  have hd : ∀ a, d a = 0 := by
    intro a
    have := congrArg (fun q => Polynomial.coeff q (a : ℕ)) hQ
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single a] at this
    · simpa using this
    · intro b _ hb; rw [if_neg]; exact fun h => hb (Fin.ext h.symm)
    · simp
  have hρ : residueFrameMatrix U A θ = residueFrameMatrix U A ε₀ := by
    apply eq_of_evalResidueFrame_linearSubst_X_eq U
    intro a
    rw [← (residueFrameMatrix_isUnitriangular_and_linearSubst U A hθ).2, ← (residueFrameMatrix_isUnitriangular_and_linearSubst U A (A.le n ε₀.2)).2]
    have e : evalResidueFrame U (X a) = reduction U (frameInUnitBall U a) := by simp [evalResidueFrame]
    rw [e]
    exact sub_eq_zero.1 (hd a)
  rw [eq_of_residueFrameMatrix_eq U A hθ (A.le n ε₀.2) hρ]
  exact ε₀.2

end

end Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
end
