import Desingularization.SemistableReduction.EquivariantFamilies.CoordinateSubstitution
import Desingularization.SemistableReduction.EquivariantFamilies.GaussTupleTranscendenceDegree
import Desingularization.SemistableReduction.EquivariantFamilies.UnitMonomialResidues
import Desingularization.SemistableReduction.EquivariantFamilies.StartFamilyGoodRadius
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.CoordinateSubstitution

universe u

theorem exists_chart_shift_fixing_adjoined_tuple : ExistsChartShiftFixingAdjoinedTuple.{u} := by
  intro k κ _ _ _ _ _ p _ _ hinf K₀ jT T hK₀ hTG hT0 hLocalMonomialization0 K hKeq hValuedFunctionField hLocalMonomialization hFull hPos
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  obtain ⟨hBig, -⟩ := largeAndComplete k κ p hinf
  have hw : ImmediateExtensions.IsTrivialOnBase k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) := fun c hc => by
    ext; simp [hBig.triv c hc]
  have htriv : ∀ c : k, ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (hBig.triv c hc).le
  have hE0 : HasLocalMonomialization (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K₀ := by
    have := hLocalMonomialization0 K₀.val
    rwa [IntermediateField.fieldRange_val] at this
  obtain ⟨A, hA, -⟩ := Desingularization.SemistableReduction.LocalMonomialization.exists_isAffineModel_forall_mem hw K₀ hK₀ ∅ (by simp)
  obtain ⟨C₀, -, -⟩ := hE0 A hA ∅ (by simp)
  obtain ⟨θ, G, hstd⟩ := (Charts.TrivialOnBase.chartHasMonicStandardPresentation_of_isTrivialOnBase hw K₀ C₀).2
  have hu : ∀ o, Sum.elim C₀.x T o ≠ 0 := by
    rintro (i | m)
    · exact C₀.valIndep.1 i
    · exact hT0 m
  let S : Finset (Fin C₀.r ⊕ Fin jT → ℤ) := Finset.univ.image fun i => Pi.single (Sum.inl i) 1
  have hS : ∀ a ∈ S, normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (laurentMonomial (Sum.elim C₀.x T) a) < 1 := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    rw [laurentMonomial_single]; exact (C₀.x_mem i).2
  obtain ⟨r', c', b, hrc, hVI, hlt, heq1, hpos, -, hmon⟩ :=
    Charts.TrivialOnBase.perronMultiplicative (Ω := Desingularization.AbsorbingWords.RealHahnSeries κ) (w := normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) _ (Sum.elim C₀.x T) hu S hS
  let D : ValuationMonomialBasis C₀.x T := ⟨r', c', b, by simpa using hrc, hVI, hlt, heq1,
    fun i j => hpos _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩) j, hmon⟩
  have hAppendResIndep : Desingularization.AlgebraicIndependentResidues k (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Fin.append C₀.W D.unitMonomial) := algebraicIndependentResidues_append_unitMonomial htriv C₀ hT0 hTG D hu
  have hK : Algebra.EssFiniteType k K := hValuedFunctionField.1
  have hAbh := ImmediateExtensions.HenselizationPropositions.abhyankarInequality hw
  have hKK₀ : ∀ y ∈ K₀, y ∈ K := fun y hy => by rw [hKeq]; exact (le_sup_left : K₀ ≤ adjoinTuple K₀ T) hy
  have huL : ∀ o, Sum.elim C₀.x T o ∈ K := by
    rintro (i | m)
    · exact hKK₀ _ (localRing_le_toSubalgebra C₀ (C₀.x_mem i).1)
    · rw [hKeq]; exact (le_sup_right : adjoin k (range T) ≤ adjoinTuple K₀ T) (subset_adjoin k _ ⟨m, rfl⟩)
  have hx''K : ∀ j, D.adjustedMonomial j ∈ K := fun j => D.adjustedMonomial_mem hu huL j
  have hζK : ∀ l, D.unitMonomial l ∈ K := fun l => D.unitMonomial_mem hu huL l
  have hW'K : ∀ l, Fin.append C₀.W D.unitMonomial l ∈ K := fun l => by
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · rw [Fin.append_left]; exact hKK₀ _ (localRing_le_toSubalgebra C₀ (C₀.W_mem l))
    · rw [Fin.append_right]; exact hζK l
  have le1 : D.r' ≤ Desingularization.rationalRank (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) :=
    le_ratRank_of_valIndep hw hAbh hK hx''K (D.multiplicativelyIndependentValues_adjustedMonomial hu)
  have le2 : C₀.s + D.c' ≤ Desingularization.residueTrdeg k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) := le_resTrdeg_of_resIndep hw hAbh hK hW'K hAppendResIndep
  obtain ⟨htr, hrs⟩ := trdeg_adjoinTuple_and_rank_add_residueTrdeg_of_isGaussTuple hw K₀ hK₀ jT T hTG hT0
  rw [← hKeq] at htr hrs
  have hr0 := C₀.r_eq
  have hs0 := C₀.s_eq
  have hd0 := C₀.dim_eq
  have hrc' := D.hrc
  have hrat : D.r' = Desingularization.rationalRank (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) := by omega
  have hres : C₀.s + D.c' = Desingularization.residueTrdeg k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) := by omega
  have hdim : ((D.r' + C₀.c + (C₀.s + D.c') : ℕ) : Cardinal.{u}) = Algebra.trdeg k K := by
    rw [htr, ← hd0]
    have : D.r' + C₀.c + (C₀.s + D.c') = C₀.r + C₀.c + C₀.s + jT := by omega
    rw [this]; push_cast; ring
  have hKadj := eq_adjoin_insert_transformedCoordinates C₀ D hu hstd K hKeq
  have hx'' : ∀ j, normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (D.adjustedMonomial j) < 1 := fun j => by
    rw [normValuation_apply, ← NNReal.coe_lt_coe]; simpa using D.norm_adjustedMonomial_lt_one hu j
  obtain ⟨C, -, ⟨hr, hc, hCx, -⟩, ⟨hs, hCW⟩⟩ := Charts.TrivialOnBase.chartOfStandardPresentation_of_isTrivialOnBase hw K D.r' C₀.c (C₀.s + D.c') D.adjustedMonomial C₀.y
    (Fin.append C₀.W D.unitMonomial) θ (G.map (coordinateSubstitution C₀ D).toRingHom) hKadj hx'' (fun j => (C₀.y_mem j).2)
    (D.multiplicativelyIndependentValues_adjustedMonomial hu) hAppendResIndep (monic_map_coordinateSubstitution C₀ D hu hstd) (eval_map_coordinateSubstitution_eq_zero C₀ D hu hstd) (normValuation_derivative_eval_map_substitution_eq_one C₀ D hu hstd)
    hrat hres hdim
  have hc0 : 0 < C.c := by
    rw [hc]
    by_contra h0
    have h0' : C₀.c = 0 := by omega
    have := hPos
    unfold HasPosCorank at this
    rw [← hdim, ← hrat, ← hres, h0'] at this
    have : D.r' + (C₀.s + D.c') < D.r' + 0 + (C₀.s + D.c') := by exact_mod_cast this
    omega
  refine ⟨C, ⟨0, hc0⟩, fun P Q b hP hb hsh hsg i f hf => ?_⟩
  have hQx : ∀ j, Q ⟨D.adjustedMonomial j, hx''K j⟩ = P ⟨D.adjustedMonomial j, hx''K j⟩ := fun j => by
    have := hsh.2 (Sum.inl (Fin.cast hr.symm j)) ⟨D.adjustedMonomial j, hx''K j⟩ (by simp [MonomialChart.coordinates, hCx])
    simpa using this
  have hQζ : ∀ l, Q ⟨D.unitMonomial l, hζK l⟩ = P ⟨D.unitMonomial l, hζK l⟩ := fun l => by
    have := hsh.2 (Sum.inr (Sum.inr (Fin.cast hs.symm (Fin.natAdd C₀.s l)))) ⟨D.unitMonomial l, hζK l⟩
      (by simp [MonomialChart.coordinates, hCW, Fin.append_right])
    simpa using this
  have hfe : f = (∏ j, (⟨D.adjustedMonomial j, hx''K j⟩ : K) ^ D.b.repr (Pi.single (Sum.inr i) 1) (Sum.inl j)) *
      ∏ l, (⟨D.unitMonomial l, hζK l⟩ : K) ^ (D.b.repr (Pi.single (Sum.inr i) 1) (Sum.inr l) +
        D.absUnitExponentSum * ∑ j, D.b.repr (Pi.single (Sum.inr i) 1) (Sum.inl j)) := by
    apply Subtype.ext
    rw [hf, D.T_eq_prod_adjustedMonomial hu i]
    simp only [IntermediateField.coe_mul, IntermediateField.coe_prod]
    congr 1
  rw [hfe]
  simp only [map_mul, map_prod, map_zpow₀, hQx, hQζ]

end Desingularization.SemistableReduction.EquivariantActions
