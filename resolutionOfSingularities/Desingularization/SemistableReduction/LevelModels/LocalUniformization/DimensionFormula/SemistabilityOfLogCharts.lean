import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.OpennessOfLogCoordinates
import Mathlib
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.UnitFaceAndNormalityDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.UnitJacobianParameters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.StandardSimplex
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.OpennessOfGoodLocus
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isSemistableAt_of_isLogChart (hC : JacobianParameters.ExistsParametersWithUnitJacobian vk) {π : IdealSheaf vk K}
    {A R0 : Subalgebra vk.integer K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : Set (k × (Fin r → ℤ))} {y : Fin c → K}
    {W : Fin d → K} {a₀ : k × (Fin r → ℤ)} (hL : IsLogChart π A e Q y W a₀)
    (hQ : (∀ q, q ∈ Q) ∨ ∃ ϖ : k, ϖ ≠ 0 ∧ vk ϖ < 1 ∧
      ∀ q : k × (Fin r → ℤ), q ∈ Q ↔ vk q.1 ≤ 1 ∧ ∀ i, vk (q.1 * ϖ ^ q.2 i) ≤ 1)
    (h0 : R0 ∈ spec A) : IsSemistableAt π R0 := by
  classical
  obtain ⟨p, hp, rfl⟩ := h0
  have hAR : A ≤ localizationAt A p := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have htRQ : ∀ q ∈ Q, monomialTerm e q ∈ localizationAt A p := fun q hq =>
    hAR (hL.2.2.1.1 (Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩))))
  let Φ : ∀ (r' m' : ℕ), (Fin m' → Fin r' → kˣ) → Prop := fun r' m' t' =>
    m' = 0 ∨ ∃ ϖ : k, ϖ ≠ 0 ∧ vk ϖ < 1 ∧
      ∀ q : k × (Fin r' → ℤ), q ∈ polytopeMonoid vk t' ↔ vk q.1 ≤ 1 ∧ ∀ i, vk (q.1 * ϖ ^ q.2 i) ≤ 1
  have hfin : ∀ C : LogCoordinates (localizationAt A p) (π (localizationAt A p)), Φ C.r C.m C.t → IsSemistableAt π (localizationAt A p) :=
    fun C h => ⟨C, h⟩
  by_cases hH : ∃ c₀ : k, vk c₀ < 1 ∧ c₀ ≠ 0 ∧ IsUnitIn (localizationAt A p) (algebraMap k K c₀)
  · obtain ⟨m, t, -, rfl⟩ := hL.2.1
    obtain ⟨c₀, hc1, hc0, hcU⟩ := hH
    have hcF : (c₀, (0 : Fin r → ℤ)) ∈ JacobianParameters.unitFace (localizationAt A p) e t :=
      ⟨Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid hc1.le, hc0, by rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const]; exact hcU⟩
    obtain ⟨hP1, hP3⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.quotient_polytopeMonoid_trivial_of_face_valuation_lt_one t (JacobianParameters.unitFace (localizationAt A p) e t) (fun f hf => ⟨hf.1, hf.2.1⟩)
      ⟨Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid, one_ne_zero, by rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const, map_one]; exact JacobianParameters.isUnitIn_one _⟩
      (JacobianParameters.mul_mem_unitFace_iff htRQ) hc1 hcF
    obtain ⟨C, hCΦ⟩ := JacobianParameters.exists_logCoordinates_localizationAt hC hL p hp (0 : (Fin r → ℤ) →+ (Fin 0 → ℤ)) (fun j => j.elim0)
      (fun s : Fin 0 => (s.elim0 : Fin 0 → kˣ)) (fun v => ⟨0, Subsingleton.elim _ _⟩) (fun j => j.elim0)
      (fun _ => ⟨rfl, c₀, hc1, hcF⟩) hP1 (fun f _ => rfl) (fun a _ => hP3 a) Φ (Or.inl rfl)
    exact hfin C hCΦ
  · rcases hQ with hall | ⟨ϖ, hϖ0, hϖ1, hQ⟩
    · exfalso
      have hne := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk)
      have h1 := htRQ (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, 0) (hall _)
      have h2 := htRQ ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹, 0) (hall _)
      rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const] at h1 h2
      rw [map_inv₀] at h2
      exact hH ⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk), hne, h1, (map_ne_zero _).2 hne, h2⟩
    · have hQe : Q = polytopeMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.standardSimplexVertex (Units.mk0 ϖ hϖ0) r) :=
        Set.ext fun q => (hQ q).trans (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mem_polytopeMonoid_standardSimplexVertex_iff (Units.mk0 ϖ hϖ0) r q).symm
      subst hQe
      have hV : ¬ ∃ c₀ : k, vk c₀ < 1 ∧
          (c₀, (0 : Fin r → ℤ)) ∈ JacobianParameters.unitFace (localizationAt A p) e (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.standardSimplexVertex (Units.mk0 ϖ hϖ0) r) := by
        rintro ⟨c₀, h1, hF⟩
        exact hH ⟨c₀, h1, hF.2.1, by have := hF.2.2; rwa [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const] at this⟩
      obtain ⟨r', φ, b, hsurj, hb, hP1, hP2, hP3⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_quotient_standardSimplex_by_face (Units.mk0 ϖ hϖ0) hϖ1 r
        (JacobianParameters.unitFace (localizationAt A p) e (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.standardSimplexVertex (Units.mk0 ϖ hϖ0) r)) (fun f hf => ⟨hf.1, hf.2.1⟩)
        ⟨Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid, one_ne_zero, by rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const, map_one]; exact JacobianParameters.isUnitIn_one _⟩
        (JacobianParameters.mul_mem_unitFace_iff htRQ) hV
      obtain ⟨C, hCΦ⟩ := JacobianParameters.exists_logCoordinates_localizationAt hC hL p hp φ b (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.standardSimplexVertex (Units.mk0 ϖ hϖ0) r') hsurj hb
        (fun h => absurd h (Nat.succ_ne_zero r')) hP1 hP2 hP3 Φ
        (Or.inr ⟨ϖ, hϖ0, hϖ1, fun q => Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mem_polytopeMonoid_standardSimplexVertex_iff (Units.mk0 ϖ hϖ0) r' q⟩)
      exact hfin C hCΦ

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.OpennessOfGoodLocus
