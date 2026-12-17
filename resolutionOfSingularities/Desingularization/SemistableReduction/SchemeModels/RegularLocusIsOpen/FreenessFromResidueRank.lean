import Mathlib
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
open IsLocalRing TensorProduct Module

universe u
namespace Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen

variable {B : Type u} [CommRing B] [IsLocalRing B] [IsDomain B]

theorem free_of_finrank_residueField_le (K : Type u) [Field K] [Algebra B K] [IsFractionRing B K]
    (M : Type u) [AddCommGroup M] [Module B M] [Module.Finite B M]
    (h : finrank (ResidueField B) (ResidueField B ⊗[B] M) ≤ finrank K (K ⊗[B] M)) :
    Module.Free B M := by
  classical
  let b := Module.finBasis (ResidueField B) (ResidueField B ⊗[B] M)
  have hs : Function.Surjective (TensorProduct.mk B (ResidueField B) M 1) :=
    TensorProduct.mk_surjective B M (ResidueField B) IsLocalRing.residue_surjective
  choose f hf using fun i => hs (b i)
  have hspan : Submodule.span B (Set.range f) = ⊤ :=
    IsLocalRing.span_eq_top_of_tmul_eq_basis f b hf
  let g : Fin (finrank (ResidueField B) (ResidueField B ⊗[B] M)) → K ⊗[B] M :=
    fun i => (1 : K) ⊗ₜ[B] f i
  have hgspan : Submodule.span K (Set.range g) = ⊤ := by
    have hbc := Submodule.baseChange_span (R := B) K (Set.range f)
    rw [hspan, Submodule.baseChange_top, ← Set.range_comp] at hbc
    exact hbc.symm
  have hcard : Fintype.card (Fin (finrank (ResidueField B) (ResidueField B ⊗[B] M))) =
      finrank K (K ⊗[B] M) := by
    rw [Fintype.card_fin]
    refine le_antisymm h ?_
    have hle := finrank_range_le_card (R := K) g
    unfold Set.finrank at hle
    rw [hgspan, finrank_top, Fintype.card_fin] at hle
    exact hle
  have hliK : LinearIndependent K g :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hgspan.ge hcard
  have hinj : Function.Injective fun r : B => r • (1 : K) := by
    intro x y hxy
    apply IsFractionRing.injective B K
    simpa [Algebra.smul_def] using hxy
  have hliB : LinearIndependent B g := hliK.restrict_scalars hinj
  have hli : LinearIndependent B f :=
    LinearIndependent.of_comp (TensorProduct.mk B K M 1) hliB
  exact Module.Free.of_basis (Basis.mk hli hspan.ge)

end Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen
