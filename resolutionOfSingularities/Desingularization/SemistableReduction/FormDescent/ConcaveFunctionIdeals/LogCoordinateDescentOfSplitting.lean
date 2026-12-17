import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ResidueTranscendenceBasisDescent
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.NonunitsSpanVertices
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.GroundReduction
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.TranscendenceDegreeFormField
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

theorem logCoordDescends_of_split (hS : IntegersSplitOverLevelIntegers.{u}) (hD : LinearIndepOverFieldFormOfLevelField.{u}) : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LogCoordDescends.{u} := by
  intro p _ kk _ _ _ g K _ _ L R _ hV hP C he hy hW ht
  choose e₀ he₀ using he
  choose y' hy' using hy
  choose W' hW' using hW
  have he0 : ∀ a, e₀ a ≠ 0 := fun a h => (C.e a).ne_zero (by rw [← he₀, h, map_zero])
  let e' : Fin C.r → L.FormFieldˣ := fun a => Units.mk0 (e₀ a) (he0 a)
  let t' : Fin C.m → Fin C.r → L.Eˣ := fun s a =>
    Units.mk0 ⟨C.t s a, ht s a⟩ (fun h => (C.t s a).ne_zero (congrArg Subtype.val h))
  have hM := exists_submodule_coe_eq_nonunitsIn C
  have hres := isResidueTranscendenceBasis_restrictSubalgebra L hM hV hW' C.res
  have hWR : ∀ i, W' i ∈ L.restrictSubalgebra R := fun i => by
    have := (hres.1 (MvPolynomial.X i) ⟨fun m => ?_, Finsupp.single i 1, ?_⟩).1
    · rwa [MvPolynomial.aeval_X] at this
    · classical
      rw [MvPolynomial.coeff_X']; split_ifs <;> simp
    · simp
  have ht' : ∀ s i, ((t' s i : L.E) : g.Eb) = C.t s i := fun s i => rfl
  refine ⟨{ r := C.r, c := C.c, d := C.d, m := C.m, e := e', t := t', y := y', W := W'
            hor := fun h => absurd h (zero_lt_numVertices_of_isVertical C hV).ne'
            sharp := fun q hq h0 hq' => C.sharp ((q.1 : g.Eb), q.2) ((mem_polytopeMonoid_iff_coe L ht' q).1 hq) (by simpa using h0)
              (by simpa using (mem_polytopeMonoid_iff_coe L ht' _).1 hq')
            maxl := nonunitsIn_restrictSubalgebra_eq_span_terms_union_range C hS hD L hV hP e' t' y' he₀ ht' hy'
            res := hres
            sep := exists_simpleRoot_poly_restrictSubalgebra L hM hV hW' hWR C.sep
            dim := (trdeg_formField_eq_trdeg_valuedField L).trans C.dim
            bdry := ⟨L.subfieldUniformizer, fun h => L.ne (congrArg Subtype.val h), L.lt, ?_⟩ },
    rfl, rfl, rfl, rfl, fun i => he₀ i, fun s i => rfl, hy', hW'⟩
  show radical (L.restrictSubalgebra R) (span (L.restrictSubalgebra R) {L.uniformizerForm}) = radical (L.restrictSubalgebra R) {L.uniformizerForm}
  unfold radical span
  rw [Submodule.span_eq]

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
