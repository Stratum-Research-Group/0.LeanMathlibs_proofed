import Desingularization.SemistableReduction.LevelSubgroups.PositionRank
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.BoundedLevelCurve
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames Desingularization.SemistableReduction.AnalyticFrames.CoefficientRetraction

variable {m : ℕ}

theorem exists_maximal_positionRank_boundedLevelCurve {p : ℕ} [Fact p.Prime] (hS : SeparableSpecialization.{u} p) {κ : Type u} [Field κ] [CharP κ p]
    [IsSepClosed κ] {J : Set (MvPolynomial (Fin m) κ)} (hJ : BoundedTotalDegree J)
    (hγ : ∃ γ : Matrix (Fin m) (Fin m) (Polynomial κ), StabilizesSpan Polynomial.C J γ ∧
      γ.map (fun f => f.coeff 0) = 1 ∧ γ ≠ 1) :
    ∃ (S : StabilizerCurveLevelData p J) (_ : ReducedEchelonBasis J) (γ : Matrix (Fin m) (Fin m) (Polynomial κ)) (a₀ l₀ : Fin m),
      IsBoundedLevelCurve S (RingHom.id κ) γ ∧ (γ a₀ l₀).coeff 1 = 1 ∧
      (∀ a l, positionRank a l < positionRank a₀ l₀ → (γ a l).coeff 1 = 0) ∧
      ∀ c, IsBoundedLevelCurve S (RingHom.id κ) c → ∀ a l, (c a l).coeff 1 ≠ 0 →
        (∀ a' l', positionRank a' l' < positionRank a l → (c a' l').coeff 1 = 0) → positionRank a l ≤ positionRank a₀ l₀ := by
  classical
  obtain ⟨S⟩ := nonempty_stabilizerCurveLevelData hS hJ hγ
  obtain ⟨EB⟩ := nonempty_reducedEchelonBasis J hJ
  haveI := infinite_of_isSepClosed p κ
  have hid : IsSeparableHom p (RingHom.id κ) := isSeparableHom_of_surjective p _ Function.surjective_id
  let Qs : ℕ → Prop := fun n => ∃ c, IsBoundedLevelCurve S (RingHom.id κ) c ∧ ∃ a l, positionRank a l = n ∧
    (c a l).coeff 1 ≠ 0 ∧ ∀ a' l', positionRank a' l' < n → (c a' l').coeff 1 = 0
  have hQ : ∃ n, Qs n := by
    obtain ⟨c, h1, h2, h3, h4, h5⟩ := S.ex
    have hc : IsBoundedLevelCurve S (RingHom.id κ) c := ⟨by rwa [RingHom.comp_id], h2, h3, h4⟩
    have hX : c.map (fun f => f.coeff 1) ≠ 0 := fun h => h5 (eq_one_of_map_coeff_one_eq_zero S EB _ hid hc h)
    obtain ⟨a, l, hne, hmin⟩ := exists_ne_zero_positionRank_minimal hX
    exact ⟨positionRank a l, c, hc, a, l, rfl, hne, fun a' l' h => hmin a' l' h⟩
  obtain ⟨n1, hn1⟩ := hQ
  have hbd : ∀ n, Qs n → n ≤ m * m := fun n ⟨c, _, a, l, h, _⟩ => h ▸ (positionRank_lt_mul_self a l).le
  have hn₀ : Qs (Nat.findGreatest Qs (m * m)) := Nat.findGreatest_spec (hbd n1 hn1) hn1
  obtain ⟨γ₀, hγ₀, a₀, l₀, hrk, hx, hz⟩ := hn₀
  refine ⟨S, EB, γ₀.map (rescaleX ((γ₀ a₀ l₀).coeff 1)⁻¹), a₀, l₀, isBoundedLevelCurve_map_rescaleX S _ hγ₀ _, ?_, ?_, ?_⟩
  · simp only [Matrix.map_apply, coeff_rescaleX, pow_one]
    exact inv_mul_cancel₀ hx
  · intro a l h
    simp only [Matrix.map_apply, coeff_rescaleX]
    rw [hz a l (by rw [← hrk]; exact h), mul_zero]
  · intro c hc a l hne hmin
    rw [hrk]
    exact Nat.le_findGreatest (positionRank_lt_mul_self a l).le ⟨c, hc, a, l, rfl, hne, hmin⟩

end Desingularization.SemistableReduction.AnalyticFrames.BoundedLevelCurve
