import Desingularization.SemistableReduction.LevelSubgroups.SpanStabilizers
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.BoundedLevelCurve
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames Desingularization.SemistableReduction.AnalyticFrames.CoefficientRetraction

variable {m : ℕ}

theorem exists_stabilizesSpan_over_base_coeff_ne_zero {p : ℕ} [Fact p.Prime] (hS : SeparableSpecialization.{u} p) {κ : Type u} [Field κ] [CharP κ p]
    [IsSepClosed κ] {J : Set (MvPolynomial (Fin m) κ)} (hJ : BoundedTotalDegree J) {E : Type u} [Field E]
    (T : κ →+* E) (hT : IsSeparableHom p T) (c : Matrix (Fin m) (Fin m) (Polynomial E))
    (hc : StabilizesSpan (Polynomial.C.comp T) J c) (a l : Fin m) (k : ℕ) (hk : (c a l).coeff k ≠ 0) :
    ∃ c₀ : Matrix (Fin m) (Fin m) (Polynomial κ), StabilizesSpan Polynomial.C J c₀ ∧
      (c₀ a l).coeff k ≠ 0 ∧ ∀ a' l' k', (c a' l').coeff k' = 0 → (c₀ a' l').coeff k' = 0 := by
  classical
  obtain ⟨EB⟩ := nonempty_reducedEchelonBasis J hJ
  letI : Algebra κ E := T.toAlgebra
  let s : Finset E := Finset.univ.biUnion fun al : Fin m × Fin m => (c al.1 al.2).coeffs
  let B := Algebra.adjoin κ (s : Set E)
  have hcoef : ∀ a' l' k', (c a' l').coeff k' ∈ B := by
    intro a' l' k'
    by_cases h0 : (c a' l').coeff k' = 0
    · rw [h0]; exact B.zero_mem
    · apply Algebra.subset_adjoin
      simp only [s, Finset.coe_biUnion]
      simp only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, Finset.mem_coe]
      exact ⟨(a', l'), Polynomial.coeff_mem_coeffs h0⟩
  have hlift : ∀ a' l', ∃ q : Polynomial B, q.map (algebraMap B E) = c a' l' := by
    intro a' l'
    have : c a' l' ∈ Polynomial.lifts (algebraMap B E) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n; exact ⟨⟨_, hcoef a' l' n⟩, rfl⟩
    exact (Polynomial.mem_lifts _).mp this
  choose cB hcB using hlift
  let f : Polynomial B →+* Polynomial E := Polynomial.mapRingHom (algebraMap B E)
  have hfinj : Function.Injective f :=
    Polynomial.map_injective _ (Subtype.val_injective)
  have hcmap : (Matrix.of cB).map f = c := by
    ext a' l'; simp [f, hcB]
  have hstB : StabilizesSpan (Polynomial.C.comp (algebraMap κ B)) J (Matrix.of cB) := by
    apply stabilizesSpan_of_map_of_injective EB _ f hfinj
    have heq : f.comp (Polynomial.C.comp (algebraMap κ B)) = Polynomial.C.comp T := by
      ext x; simp [f]; rfl
    rw [heq, hcmap]; exact hc
  have hg : (cB a l).coeff k ≠ 0 := by
    intro h0; apply hk
    rw [← hcB, Polynomial.coeff_map, h0, map_zero]
  obtain ⟨ψ, hψ⟩ := hS.1 κ E hT s _ hg
  let f' : Polynomial B →+* Polynomial κ := Polynomial.mapRingHom (ψ : B →+* κ)
  refine ⟨(Matrix.of cB).map f', ?_, ?_, ?_⟩
  · have := stabilizesSpan_map_comp _ f' J _ hstB
    have heq : f'.comp (Polynomial.C.comp (algebraMap κ B)) = Polynomial.C := by
      ext x; simp [f']
    rwa [heq] at this
  · simpa [f'] using hψ
  · intro a' l' k' h0
    have : (cB a' l').coeff k' = 0 := by
      apply Subtype.val_injective
      have := h0; rw [← hcB, Polynomial.coeff_map] at this; exact this
    simp [f', this]

end Desingularization.SemistableReduction.AnalyticFrames.BoundedLevelCurve
