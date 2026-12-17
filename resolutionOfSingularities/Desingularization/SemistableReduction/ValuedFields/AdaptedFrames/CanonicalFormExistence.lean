import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.MatrixRank
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.UpperTriangularCanonicalForm
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ResidueReduction

variable {m : ℕ}

theorem exists_canonicalForm {p : ℕ} [Fact p.Prime] (hS : Spectrum.{u} p) {κ : Type u} [Field κ] [CharP κ p]
    [IsSepClosed κ] {J : Set (MvPolynomial (Fin m) κ)} (hJ : BoundedDegree J)
    (hγ : ∃ γ : Matrix (Fin m) (Fin m) (Polynomial κ), Stabilizer Polynomial.C J γ ∧
      γ.map (fun f => f.coeff 0) = 1 ∧ γ ≠ 1) :
    ∃ (S : ReductionData p J) (_ : ExtensionBound J) (γ : Matrix (Fin m) (Fin m) (Polynomial κ)) (a₀ l₀ : Fin m),
      IsInDomain S (RingHom.id κ) γ ∧ (γ a₀ l₀).coeff 1 = 1 ∧
      (∀ a l, rank a l < rank a₀ l₀ → (γ a l).coeff 1 = 0) ∧
      ∀ c, IsInDomain S (RingHom.id κ) c → ∀ a l, (c a l).coeff 1 ≠ 0 →
        (∀ a' l', rank a' l' < rank a l → (c a' l').coeff 1 = 0) → rank a l ≤ rank a₀ l₀ := by
  classical
  obtain ⟨S⟩ := exists_initialData hS hJ hγ
  obtain ⟨EB⟩ := exists_basis J hJ
  haveI := infinite_of_isSepClosed p κ
  have hid : SeparableHom p (RingHom.id κ) := separableHom_of_surjective p _ Function.surjective_id
  let Qs : ℕ → Prop := fun n => ∃ c, IsInDomain S (RingHom.id κ) c ∧ ∃ a l, rank a l = n ∧
    (c a l).coeff 1 ≠ 0 ∧ ∀ a' l', rank a' l' < n → (c a' l').coeff 1 = 0
  have hQ : ∃ n, Qs n := by
    obtain ⟨c, h1, h2, h3, h4, h5⟩ := S.ex
    have hc : IsInDomain S (RingHom.id κ) c := ⟨by rwa [RingHom.comp_id], h2, h3, h4⟩
    have hX : c.map (fun f => f.coeff 1) ≠ 0 := fun h => h5 (isUnit_two S EB _ hid hc h)
    obtain ⟨a, l, hne, hmin⟩ := exists_first_ne_zero hX
    exact ⟨rank a l, c, hc, a, l, rfl, hne, fun a' l' h => hmin a' l' h⟩
  obtain ⟨n1, hn1⟩ := hQ
  have hbd : ∀ n, Qs n → n ≤ m * m := fun n ⟨c, _, a, l, h, _⟩ => h ▸ (rank_lt_of_square a l).le
  have hn₀ : Qs (Nat.findGreatest Qs (m * m)) := Nat.findGreatest_spec (hbd n1 hn1) hn1
  obtain ⟨γ₀, hγ₀, a₀, l₀, hrk, hx, hz⟩ := hn₀
  refine ⟨S, EB, γ₀.map (scale ((γ₀ a₀ l₀).coeff 1)⁻¹), a₀, l₀, scalar_mem S _ hγ₀ _, ?_, ?_, ?_⟩
  · simp only [Matrix.map_apply, coeff_scalar, pow_one]
    exact inv_mul_cancel₀ hx
  · intro a l h
    simp only [Matrix.map_apply, coeff_scalar]
    rw [hz a l (by rw [← hrk]; exact h), mul_zero]
  · intro c hc a l hne hmin
    rw [hrk]
    exact Nat.le_findGreatest (rank_lt_of_square a l).le ⟨c, hc, a, l, rfl, hne, hmin⟩

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.UpperTriangularCanonicalForm
