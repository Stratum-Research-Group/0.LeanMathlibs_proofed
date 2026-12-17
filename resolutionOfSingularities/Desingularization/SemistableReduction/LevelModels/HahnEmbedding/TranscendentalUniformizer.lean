import Desingularization.SemistableReduction.LevelModels.SpreadingOut.ValuedGround
open Cardinal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings.HahnEmbedding
open Desingularization.SemistableReduction.LevelSubrings
variable {kk : Type u} [Field kk]

theorem transcendental_uniformizer [IsAlgClosed kk] (g : ValuedGround kk) : Transcendental kk g.π := by
  intro h
  have hm := minpoly.monic h.isIntegral
  have hd := IsAlgClosed.degree_eq_one_of_irreducible kk (minpoly.irreducible h.isIntegral)
  have hnd : (minpoly kk g.π).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hd
  have he := minpoly.aeval kk g.π
  rw [hm.eq_X_add_C hnd] at he
  simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C] at he
  have hπ : g.π = algebraMap kk g.Eb (-(minpoly kk g.π).coeff 0) := by
    rw [map_neg]; exact eq_neg_of_add_eq_zero_left he
  have hc0 : -(minpoly kk g.π).coeff 0 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hπ; exact g.π_ne hπ
  have h1 := g.triv _ hc0
  rw [← hπ] at h1
  exact absurd g.π_lt (by rw [h1]; exact lt_irrefl 1)

theorem isAlgebraic_over_adjoin_uniformizer (g : ValuedGround kk) :
    Algebra.IsAlgebraic (IntermediateField.adjoin kk ({g.π} : Set g.Eb)) g.Eb := by
  set F := IntermediateField.adjoin kk ({g.π} : Set g.Eb)
  let M : IntermediateField F g.Eb := IntermediateField.adjoin F (g.E₀ : Set g.Eb)
  haveI hM : Algebra.IsAlgebraic F M :=
    IntermediateField.isAlgebraic_adjoin fun x hx => (g.tr1 x hx).isIntegral
  have hle : g.E₀.toSubalgebra ≤ (M.restrictScalars kk).toSubalgebra := fun x hx =>
    IntermediateField.subset_adjoin F _ hx
  refine ⟨fun x => ?_⟩
  have hx : IsAlgebraic M x := IsAlgebraic.tower_top_of_subalgebra_le hle (g.algc x)
  exact hx.restrictScalars F

theorem trdeg_carrier_eq_one (kk : Type u) [Field kk] [IsAlgClosed kk] (g : ValuedGround kk) : Algebra.trdeg kk g.Eb = 1 := by
  have hA := isAlgebraic_over_adjoin_uniformizer g
  rw [IntermediateField.isAlgebraic_adjoin_iff_top] at hA
  have hi : AlgebraicIndependent kk (fun _ : PUnit.{u+1} => g.π) :=
    algebraicIndependent_unique_type_iff.mpr (transcendental_uniformizer g)
  have hB : IsTranscendenceBasis kk (fun _ : PUnit.{u+1} => g.π) := by
    rw [hi.isTranscendenceBasis_iff_isAlgebraic, Set.range_const]; exact hA
  rw [← hB.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Fintype.card_punit, Nat.cast_one]

end Desingularization.SemistableReduction.LevelSubrings.HahnEmbedding
