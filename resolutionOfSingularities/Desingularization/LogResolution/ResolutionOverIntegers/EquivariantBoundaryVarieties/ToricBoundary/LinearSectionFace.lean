import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonoidFace
import Mathlib.LinearAlgebra.FreeModule.PID
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
variable {r : ℕ}

theorem exists_linearMap_section_ker_eq_span_inter {Q Q' : AddSubmonoid (Fin r → ℤ)} {F' : Set (Fin r → ℤ)} (hF : IsFace Q' F') (hQQ' : Q ≤ Q')
    (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) :
    ∃ (d : ℕ) (κ : Submodule.span ℤ F' →ₗ[ℤ] (Fin d → ℤ)) (sec : (Fin d → ℤ) →ₗ[ℤ] Submodule.span ℤ F'),
      (∀ v, κ (sec v) = v) ∧ ∀ g, κ g = 0 ↔ (g : Fin r → ℤ) ∈ Submodule.span ℤ {q | q ∈ Q ∧ q ∈ F'} := by
  set G' := Submodule.span ℤ F'
  set G1 := Submodule.span ℤ {q | q ∈ Q ∧ q ∈ F'}
  let N : Submodule ℤ G' := G1.comap G'.subtype
  haveI : Module.IsTorsionFree ℤ (G' ⧸ N) := by
    refine Module.IsTorsionFree.of_smul_eq_zero ?_
    intro n x hx
    induction x using Submodule.Quotient.induction_on with | H g => ?_
    by_cases hn : n = 0
    · left; exact hn
    right
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.Quotient.mk_eq_zero]
    simp only [N, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_smul] at hx ⊢
    have hx' : n.natAbs • (g : Fin r → ℤ) ∈ G1 := by
      obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
      · rw [Int.natAbs_natCast, ← natCast_zsmul]; exact hx
      · rw [Int.natAbs_neg, Int.natAbs_natCast, ← natCast_zsmul, ← neg_neg ((m : ℤ) • (g : Fin r → ℤ)),
          ← neg_smul]
        exact G1.neg_mem hx
    exact mem_span_inter_of_nsmul_mem hF hQQ' hsat g.2 (Int.natAbs_pos.mpr hn) hx'
  obtain ⟨d, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := G' ⧸ N)
  let κ : G' →ₗ[ℤ] (Fin d → ℤ) := b.equivFun.toLinearMap ∘ₗ N.mkQ
  have hs : Function.Surjective κ := b.equivFun.surjective.comp (Submodule.mkQ_surjective N)
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property κ LinearMap.id hs
  refine ⟨d, κ, sec, fun v => LinearMap.congr_fun hsec v, fun g => ?_⟩
  simp only [κ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace
