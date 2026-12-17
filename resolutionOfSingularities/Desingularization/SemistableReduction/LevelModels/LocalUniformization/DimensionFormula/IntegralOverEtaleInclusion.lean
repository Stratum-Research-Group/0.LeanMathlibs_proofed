import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AdjoinTerms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators TensorProduct
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isIntegral_of_le {S T : Subalgebra vk.integer K} (h : S ≤ T) {x : K} (hx : IsIntegral S x) : IsIntegral T x :=
  IsIntegral.map_of_comp_eq (Subalgebra.inclusion h).toRingHom (RingHom.id K)
    (RingHom.ext fun _ => rfl) hx

theorem mem_of_isIntegral_of_isEtaleInclusion (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (P' L A A' : Subalgebra vk.integer K) (hP'L : P' ≤ L) (hP'A' : P' ≤ A')
    (hAA' : A ≤ A') (hchart : IsAffineChart A) (s : K) (hsA : s ∈ A) (hs0 : s ≠ 0) (hA'away : A' ≤ away A s)
    (hsL : s⁻¹ ∈ L)
    (hcl : letI := (Subalgebra.inclusion hP'L).toRingHom.toAlgebra
      ∀ w : L, IsIntegral P' w → (w : K) ∈ P')
    (hnf : letI := (Subalgebra.inclusion hP'L).toRingHom.toAlgebra
      letI := (Subalgebra.inclusion hP'A').toRingHom.toAlgebra
      ∀ t : A' ⊗[P'] L, ∃ (x : A') (u : L), (u : K) ≠ 0 ∧ t = x ⊗ₜ[P'] u)
    (hE : IsEtaleInclusion P' A' hP'A') : ∀ x : K, IsIntegral A' x → x ∈ A' := by
  unfold IsEtaleInclusion at hE
  let _iP'A' : Algebra P' A' := (Subalgebra.inclusion hP'A').toRingHom.toAlgebra
  let _iP'L : Algebra P' L := (Subalgebra.inclusion hP'L).toRingHom.toAlgebra
  have _t1 : IsScalarTower P' A' K := IsScalarTower.of_algebraMap_eq (fun p => rfl)
  have _hE : Algebra.Etale P' A' := hE
  let gL : L →ₐ[P'] K := { toRingHom := L.val.toRingHom, commutes' := fun p => rfl }
  let μ : A' ⊗[P'] L →ₐ[A'] K := Algebra.TensorProduct.lift (Algebra.ofId A' K) gL (fun _ _ => Commute.all _ _)
  have hμ : ∀ (a : A') (l : L), μ (a ⊗ₜ l) = (a : K) * l := fun a l => by
    rw [Algebra.TensorProduct.lift_tmul]; rfl
  have hinj : Function.Injective μ := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨a, u, hu, rfl⟩ := hnf t
    rw [hμ] at ht
    have ha : a = 0 := Subtype.ext ((mul_eq_zero.1 ht).resolve_right hu)
    rw [ha, TensorProduct.zero_tmul]
  intro x hx
  have hxa : x ∈ away A s := (hB.away_chart hchart hsA hs0).1.2.2 x (isIntegral_of_le hA'away hx)
  obtain ⟨n, hn⟩ := (hB.mem_away hsA hs0).1 hxa
  let a : A' := ⟨s ^ n * x, hAA' hn⟩
  let u : L := ⟨s⁻¹ ^ n, pow_mem hsL n⟩
  have hμt : μ (a ⊗ₜ u) = x := by
    rw [hμ]
    change s ^ n * x * s⁻¹ ^ n = x
    rw [mul_comm, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs0, one_pow, one_mul]
  have hint : IsIntegral A' (a ⊗ₜ[P'] u) := by
    rw [← isIntegral_algHom_iff μ hinj, hμt]; exact hx
  obtain ⟨v, hv⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := P') (S := A') (B := L)).2
    ⟨a ⊗ₜ u, hint⟩
  have hv' := congrArg Subtype.val hv
  simp only [TensorProduct.toIntegralClosure, AlgHom.coe_codRestrict] at hv'
  letI : Algebra P' (integralClosure P' L) := (integralClosure P' L).algebra
  have hmem : ∀ v : A' ⊗[P'] integralClosure P' L, μ (Algebra.TensorProduct.map (AlgHom.id A' A') (integralClosure P' L).val v) ∈ A' := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact A'.zero_mem
    | tmul b w =>
      rw [Algebra.TensorProduct.map_tmul, hμ]
      exact A'.mul_mem b.2 (hP'A' (hcl _ w.2))
    | add v1 v2 h1 h2 => rw [map_add, map_add]; exact A'.add_mem h1 h2
  rw [← hμt, ← hv']
  exact hmem v
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents
