import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.EquivariantFamilies.MonomialRefinement
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.MonomialRefinement
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_perronBasisData {K : IntermediateField k Ω} (C₀ : MonomialChart (normValuation Ω) K) {jT : ℕ} (T : Fin jT → Ω)
    (hT0 : ∀ i, T i ≠ 0) (hT1 : ∀ i, normValuation Ω (T i) < 1) (Φ : Finset (Fin C₀.r ⊕ Fin jT → ℤ)) :
    ∃ D : PerronBasisData C₀.x T, (∀ m j, 0 < D.b.repr (Pi.single (Sum.inr m) 1) (Sum.inl j)) ∧
      (∀ γ ∈ Φ, normValuation Ω (laurentMonomial (Sum.elim C₀.x T) γ) < 1 → ∀ j, 0 < D.b.repr γ (Sum.inl j)) ∧
      ∀ γ, normValuation Ω (laurentMonomial (Sum.elim C₀.x T) γ) = 1 → ∀ j, D.b.repr γ (Sum.inl j) = 0 := by
  classical
  have hu : ∀ o, Sum.elim C₀.x T o ≠ 0 := by
    rintro (i | m)
    · exact C₀.valIndep.1 i
    · exact hT0 m
  obtain ⟨S, hS, hxS, hTS, hΦS⟩ : ∃ S : Finset (Fin C₀.r ⊕ Fin jT → ℤ),
      (∀ a ∈ S, normValuation Ω (laurentMonomial (Sum.elim C₀.x T) a) < 1) ∧ (∀ i, Pi.single (Sum.inl i) 1 ∈ S) ∧
      (∀ m, Pi.single (Sum.inr m) 1 ∈ S) ∧
      ∀ γ ∈ Φ, normValuation Ω (laurentMonomial (Sum.elim C₀.x T) γ) < 1 → γ ∈ S := by
    refine ⟨(Finset.univ.image fun i => Pi.single (Sum.inl i) 1) ∪
      (Finset.univ.image fun m => Pi.single (Sum.inr m) 1) ∪
      Φ.filter (fun γ => normValuation Ω (laurentMonomial (Sum.elim C₀.x T) γ) < 1), fun a ha => ?_, fun i => ?_, fun m => ?_,
      fun γ hγ h1 => ?_⟩
    · rcases Finset.mem_union.1 ha with ha | ha
      · rcases Finset.mem_union.1 ha with ha | ha
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
          rw [laurentMonomial_single]; exact (C₀.x_mem i).2
        · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 ha
          rw [laurentMonomial_single]; exact hT1 m
      · exact (Finset.mem_filter.1 ha).2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ m)))
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hγ, h1⟩)
  obtain ⟨r', c', b, hrc, hVI, hlt, heq1, hpos, hz, hmon⟩ :=
    Charts.TrivialOnBase.perronMultiplicative (Ω := Ω) (w := normValuation Ω) _ (Sum.elim C₀.x T) hu S hS
  exact ⟨⟨r', c', b, by simpa using hrc, hVI, hlt, heq1, fun i j => hpos _ (hxS i) j, hmon⟩,
    fun m j => hpos _ (hTS m) j, fun γ hγ h1 j => hpos _ (hΦS γ hγ h1) j, hz⟩

set_option maxHeartbeats 800000 in
theorem exists_isMonomialRefinement [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω))
    (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1)
    {K : IntermediateField k Ω} (C₀ : MonomialChart (normValuation Ω) K) (A₂ : Subalgebra k Ω) (hA₂ : IsAffineModel (normValuation Ω) K A₂)
    (hC₀ : (C₀.R : Set Ω) = localizationSetAtCenter (normValuation Ω) A₂) {jT : ℕ} (T : Fin jT → Ω) (hT0 : ∀ i, T i ≠ 0)
    (hT1 : ∀ i, normValuation Ω (T i) < 1) (hG : IsGaussTuple (normValuation Ω) K.val T (fun i => ‖T i‖₊))
    (K' : IntermediateField k Ω) (hK' : K' = adjoinTuple K T) (Φ : Finset (Fin C₀.r ⊕ Fin jT → ℤ)) :
    ∃ C : MonomialChart (normValuation Ω) K', IsMonomialRefinement C₀ A₂ T Φ C := by
  subst hK'
  have hK : Algebra.EssFiniteType k K := hA₂.essFiniteType
  obtain ⟨θ, G, hstd⟩ := (Charts.TrivialOnBase.chartHasMonicStandardPresentation_of_isTrivialOnBase hw K C₀).2
  have hu : ∀ o, Sum.elim C₀.x T o ≠ 0 := by
    rintro (i | m)
    · exact C₀.valIndep.1 i
    · exact hT0 m
  obtain ⟨D, hTpos, hΦ, hz⟩ := exists_perronBasisData C₀ T hT0 hT1 Φ
  have hAppendResIndep : Desingularization.AlgebraicIndependentResidues k (normValuation Ω) (Fin.append C₀.W D.unitMonomial) := algebraicIndependentResidues_append_unitMonomial htriv C₀ hT0 hG D hu
  have hK' : Algebra.EssFiniteType k (adjoinTuple K T) := essFiniteType_sup_adjoin_of_finite hK (range T) (finite_range T)
  have hAbh := ImmediateExtensions.HenselizationPropositions.abhyankarInequality hw
  have hKK₀ : ∀ y ∈ K, y ∈ adjoinTuple K T := fun y hy => (le_sup_left : K ≤ adjoinTuple K T) hy
  have huL : ∀ o, Sum.elim C₀.x T o ∈ adjoinTuple K T := by
    rintro (i | m)
    · exact hKK₀ _ (TranslatedPoint.mem_of_mem_localRing C₀ (C₀.x_mem i).1)
    · exact (le_sup_right : adjoin k (range T) ≤ adjoinTuple K T) (subset_adjoin k _ ⟨m, rfl⟩)
  have hx''K : ∀ j, D.shiftedSmallMonomial j ∈ adjoinTuple K T := fun j => D.shiftedSmallMonomial_mem hu huL j
  have hζK : ∀ l, D.unitMonomial l ∈ adjoinTuple K T := fun l => D.unitMonomial_mem hu huL l
  have hW'K : ∀ l, Fin.append C₀.W D.unitMonomial l ∈ adjoinTuple K T := fun l => by
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · rw [Fin.append_left]; exact hKK₀ _ (TranslatedPoint.mem_of_mem_localRing C₀ (C₀.W_mem l))
    · rw [Fin.append_right]; exact hζK l
  have le1 : D.r' ≤ Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) (adjoinTuple K T)) :=
    le_ratRank_of_valIndep hw hAbh hK' hx''K (D.multiplicativelyIndependentValues_shiftedSmallMonomial hu)
  have le2 : C₀.s + D.c' ≤ Desingularization.residueTrdeg k (Desingularization.restrict (normValuation Ω) (adjoinTuple K T)) := le_resTrdeg_of_resIndep hw hAbh hK' hW'K hAppendResIndep
  obtain ⟨htr, hrs⟩ := trdeg_adjoinTuple_and_rank_add_residueTrdeg_of_isGaussTuple hw K hK jT T hG hT0
  have hr0 := C₀.r_eq
  have hs0 := C₀.s_eq
  have hd0 := C₀.dim_eq
  have hrc' := D.hrc
  have hrat : D.r' = Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) (adjoinTuple K T)) := by omega
  have hres : C₀.s + D.c' = Desingularization.residueTrdeg k (Desingularization.restrict (normValuation Ω) (adjoinTuple K T)) := by omega
  have hdim : ((D.r' + C₀.c + (C₀.s + D.c') : ℕ) : Cardinal.{u}) = Algebra.trdeg k (adjoinTuple K T) := by
    rw [htr, ← hd0]
    have : D.r' + C₀.c + (C₀.s + D.c') = C₀.r + C₀.c + C₀.s + jT := by omega
    rw [this]; push_cast; ring
  have hKadj := eq_adjoin_insert_refinedCoordinates C₀ D hu hstd (adjoinTuple K T) rfl
  have hx'' : ∀ j, normValuation Ω (D.shiftedSmallMonomial j) < 1 := fun j => by
    show ‖D.shiftedSmallMonomial j‖₊ < 1
    rw [← NNReal.coe_lt_coe]; simpa using D.norm_shiftedSmallMonomial_lt_one hu j
  obtain ⟨C, hCR, hxy, -⟩ := Charts.TrivialOnBase.chartOfStandardPresentation_of_isTrivialOnBase hw (adjoinTuple K T) D.r' C₀.c (C₀.s + D.c') D.shiftedSmallMonomial C₀.y
    (Fin.append C₀.W D.unitMonomial) θ (G.map (monomialSubstitution C₀ D).toRingHom) hKadj hx'' (fun j => (C₀.y_mem j).2)
    (D.multiplicativelyIndependentValues_shiftedSmallMonomial hu) hAppendResIndep (map_monomialSubstitution_monic C₀ D hu hstd) (eval_mapped_monomialSubstitution_eq_zero C₀ D hu hstd) (normValuation_derivative_eval_mapped_eq_one C₀ D hu hstd)
    hrat hres hdim
  exact ⟨C, isMonomialRefinement_of_perronBasisData C₀ A₂ hA₂ hC₀ D hu C hCR hxy hTpos hstd Φ hΦ hz⟩

end Desingularization.SemistableReduction.EquivariantActions.MonomialRefinement
