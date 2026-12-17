import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LogBlowupOfToricResolution
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations

variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

@[reducible] def algebraOfBaseField (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] : Algebra kk K :=
  ((algebraMap g.Eb K).comp (algebraMap kk g.Eb)).toAlgebra

theorem transcendental_uniformizer [IsAlgClosed kk] (L : DiscretelyValuedSubfield g) : Transcendental kk L.ϖ := by
  intro h
  haveI : Algebra.IsAlgebraic kk (IntermediateField.adjoin kk {L.ϖ}) :=
    IntermediateField.isAlgebraic_adjoin_simple h.isIntegral
  have hb := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (IntermediateField.adjoin kk {L.ϖ})
  have hm : L.ϖ ∈ (⊥ : IntermediateField kk g.Eb) := hb ▸ IntermediateField.mem_adjoin_simple_self kk L.ϖ
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hm
  have hc0 : c ≠ 0 := fun e => L.ne (by rw [← hc, e, map_zero])
  have := g.triv c hc0
  rw [hc] at this
  exact absurd L.lt (by rw [this]; exact lt_irrefl _)

theorem isTranscendenceBasis_of_trdeg_le [IsAlgClosed kk] (L : FunctionFieldForm g K) {d : ℕ} (W : Fin d → L.formField)
    (hind : AlgebraicIndependent g.Eb (L.incl ∘ W)) (htr : Algebra.trdeg kk L.formField ≤ (d + 1 : ℕ)) :
    IsTranscendenceBasis g.Eb (L.incl ∘ W) := by
  letI := algebraOfBaseField g K
  haveI : IsScalarTower kk g.Eb K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ι : L.formField →ₐ[kk] K := { L.incl with commutes' := L.compat }
  have h1 : AlgebraicIndependent kk (fun _ : Unit => L.ϖ) := algebraicIndependent_unique_type_iff.2 (transcendental_uniformizer L.toDiscretelyValuedSubfield)
  have h2 := h1.sumElim_comp hind
  have h3 : AlgebraicIndependent kk (Sum.elim W (fun _ : Unit => L.formUniformizer)) := by
    apply AlgebraicIndependent.of_comp ι
    convert h2 using 1
    ext (i | i)
    · rfl
    · exact L.embedding_formUniformizer_eq_uniformizer
  have h4 : IsTranscendenceBasis kk (Sum.elim W (fun _ : Unit => L.formUniformizer)) :=
    h3.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simpa using htr)
  have h5 := h4.isAlgebraic
  rw [hind.isTranscendenceBasis_iff_isAlgebraic]
  set S := Algebra.adjoin g.Eb (Set.range (L.incl ∘ W)) with hS
  set T := Algebra.adjoin kk (Set.range (Sum.elim W (fun _ : Unit => L.formUniformizer))) with hT
  have hTS : ∀ t ∈ T, L.incl t ∈ S := by
    intro t ht
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨(i | i), rfl⟩
      · exact Algebra.subset_adjoin ⟨i, rfl⟩
      · show L.incl L.formUniformizer ∈ S
        rw [L.embedding_formUniformizer_eq_uniformizer]; exact S.algebraMap_mem _
    | algebraMap r => rw [L.compat]; exact S.algebraMap_mem _
    | add x y _ _ a b => rw [map_add]; exact S.add_mem a b
    | mul x y _ _ a b => rw [map_mul]; exact S.mul_mem a b
  let f : T →+* S :=
    { toFun := fun t => ⟨L.incl t, hTS t t.2⟩
      map_one' := Subtype.ext (map_one L.incl)
      map_mul' := fun a b => Subtype.ext (map_mul L.incl (a : L.formField) (b : L.formField))
      map_zero' := Subtype.ext (map_zero L.incl)
      map_add' := fun a b => Subtype.ext (map_add L.incl (a : L.formField) (b : L.formField)) }
  have hy : ∀ y : L.formField, IsAlgebraic S (L.incl y) := fun y =>
    (h5.isAlgebraic y).ringHom_of_comp_eq f L.incl
      (fun a b e => Subtype.ext (L.incl.injective (congrArg Subtype.val e))) (by ext; rfl)
  constructor
  intro x
  obtain ⟨n, c, f', rfl⟩ := L.gen x
  change _ ∈ Subalgebra.algebraicClosure S K
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_ (hy _)
  exact isAlgebraic_algebraMap (⟨algebraMap g.Eb K (c i), S.algebraMap_mem _⟩ : S)

end Desingularization.SemistableReduction.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations
