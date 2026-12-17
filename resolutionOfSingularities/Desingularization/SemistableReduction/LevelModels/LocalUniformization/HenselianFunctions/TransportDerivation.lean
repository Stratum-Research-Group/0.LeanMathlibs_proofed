import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.DualDerivations
open IntermediateField
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace DerivationTransport

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem exists_derivation_dual_of_algebraicIndependent {ι : Type} [DecidableEq ι] {E : IntermediateField k Ω} {z : ι → Ω}
    (hind : AlgebraicIndependent k z) (hzE : ∀ j, z j ∈ E)
    (hsep : ∀ a ∈ E, IsSeparable (IntermediateField.adjoin k (Set.range z)) a) (i : ι) (c : Ω) (hc : c ∈ E) :
    ∃ D : Derivation k E Ω, (∀ j (h : z j ∈ E), D ⟨z j, h⟩ = if j = i then c else 0) ∧ ∀ x, D x ∈ E := by
  have hK1 : IntermediateField.adjoin k (Set.range z) ≤ E :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact hzE j)
  obtain ⟨D₀, hD₀⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.PartialDerivations.exists_derivation_adjoin_apply_eq_ite hind i c
  obtain ⟨D, hD⟩ := (Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.DerivationValuationBound.exists_extension_and_unique_derivation_of_isSeparable hK1 hsep).1 D₀
  have hDz : ∀ j (h : z j ∈ E), D ⟨z j, h⟩ = if j = i then c else 0 := by
    intro j h
    have := hD ⟨z j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩
    rw [hD₀] at this
    exact this
  refine ⟨D, hDz, fun x => ?_⟩
  have hAdjoinLe : Algebra.adjoin k (Set.range z) ≤ E.toSubalgebra :=
    (IntermediateField.algebra_adjoin_le_adjoin k _).trans hK1
  refine Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.DerivationValuationBound.derivation_mem_of_isSeparable hK1 D x (hsep x x.2) E le_rfl
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.PartialDerivations.derivation_mem_of_mem_algebraAdjoin D hK1 E le_rfl fun y hy => ?_)
  refine Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.PartialDerivations.derivation_mem_of_forall_generator_mem D E.toSubalgebra hAdjoinLe hAdjoinLe ?_ y hy
  rintro _ ⟨j, rfl⟩
  rw [hDz]
  split_ifs
  · exact hc
  · exact E.zero_mem

variable {E : IntermediateField k Ω}

theorem apply_equivFieldRange_symm (Q : E →ₐ[k] Ω) (y : Q.fieldRange) :
    Q ((AlgHom.equivFieldRange Q).symm y) = y := by
  conv_rhs => rw [← (AlgHom.equivFieldRange Q).apply_symm_apply y]
  rfl

theorem equivFieldRange_symm_mk (Q : E →ₐ[k] Ω) (x : E) :
    (AlgHom.equivFieldRange Q).symm ⟨Q x, x, rfl⟩ = x := by
  rw [AlgEquiv.symm_apply_eq]
  rfl

noncomputable def transportDerivation (Q : E →ₐ[k] Ω) (D : Derivation k E Ω) (hD : ∀ x, D x ∈ E) :
    Derivation k Q.fieldRange Ω :=
  Derivation.mk'
    { toFun := fun y => Q ⟨D ((AlgHom.equivFieldRange Q).symm y), hD _⟩
      map_add' := fun y₁ y₂ => by
        rw [← map_add]; congr 1; apply Subtype.ext; simp [map_add]
      map_smul' := fun c y => by
        rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext; simp [map_smul] }
    (fun y₁ y₂ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul]
      have h1 := apply_equivFieldRange_symm Q y₁
      have h2 := apply_equivFieldRange_symm Q y₂
      set x₁ := (AlgHom.equivFieldRange Q).symm y₁
      set x₂ := (AlgHom.equivFieldRange Q).symm y₂
      have e : (⟨D (x₁ * x₂), hD _⟩ : E) = x₁ * ⟨D x₂, hD _⟩ + x₂ * ⟨D x₁, hD _⟩ := by
        apply Subtype.ext
        show D (x₁ * x₂) = _
        rw [D.leibniz]
        simp [Algebra.smul_def]
      rw [e, map_add, map_mul, map_mul, h1, h2]
      simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
      rfl)

theorem transportDerivation_apply (Q : E →ₐ[k] Ω) (D : Derivation k E Ω) (hD : ∀ x, D x ∈ E) (x : E)
    (y : Q.fieldRange) (hy : (y : Ω) = Q x) : transportDerivation Q D hD y = Q ⟨D x, hD x⟩ := by
  have : y = ⟨Q x, x, rfl⟩ := Subtype.ext hy
  subst this
  show Q ⟨D ((AlgHom.equivFieldRange Q).symm ⟨Q x, x, rfl⟩), hD _⟩ = _
  rw [equivFieldRange_symm_mk]

end DerivationTransport
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
