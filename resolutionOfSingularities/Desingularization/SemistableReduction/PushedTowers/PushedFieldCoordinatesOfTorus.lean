import Desingularization.SemistableReduction.PushedTowers.PushedFieldCoordinates
import Desingularization.SemistableReduction.StableCharts.TorusFamilies
import Desingularization.SemistableReduction.StableCharts.GaussTupleSwap
import Desingularization.SemistableReduction.StableCharts.FieldRangeRationalRank
import Desingularization.SemistableReduction.StableCharts.AppendSingleIndependence
import Desingularization.SemistableReduction.StableCharts.AdjoinTupleAppend
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
namespace BaseFieldRestriction
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isGaussTuple_of_le {L L' : IntermediateField k Ω} (h : L ≤ L') {M : ℕ} {x : Fin M → Ω} {r : Fin M → ℝ≥0}
    (hx : IsGaussTuple (normValuation Ω) L'.val x r) : IsGaussTuple (normValuation Ω) L.val x r := by
  refine ⟨hx.1, fun q d => ?_⟩
  have := hx.2 (q.map (IntermediateField.inclusion h : L →+* L')) d
  rwa [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at this

theorem mem_map_comap_of_map_mem {L : IntermediateField k Ω} (Q : L →ₐ[k] Ω) (M : IntermediateField k Ω) {y : Ω} (hy : y ∈ L)
    (hQ : Q ⟨y, hy⟩ ∈ M) : y ∈ (M.comap Q).map L.val :=
  ⟨⟨y, hy⟩, hQ, rfl⟩

theorem fieldRange_le_of_le_map_comap {L : IntermediateField k Ω} (Q : L →ₐ[k] Ω) (M : IntermediateField k Ω)
    (h : L ≤ (M.comap Q).map L.val) : Q.fieldRange ≤ M := by
  intro y hy
  obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
  obtain ⟨x', hx', hxx⟩ := h x.2
  have e : x' = x := Subtype.ext hxx
  subst e
  exact hx'

section
variable {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
  {FF : Fin n → IsometricFamily (adjoinTuple K₀ T) a} {p nA : ℕ} {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) (adjoinTuple K₀ T)) Ω 1}
  {X : ChartTowerData p (adjoinTuple K₀ T) a FF ℓA}

theorem le_adjoinTuple_parameter (Y : PushedValuation X) : K₀ ≤ adjoinTuple (adjoinTuple K₀ T) ![Y.u] := le_sup_left.trans le_sup_left

theorem coordinate_mem_adjoinTuple_parameter (Y : PushedValuation X) (i : Fin j) : T i ∈ adjoinTuple (adjoinTuple K₀ T) ![Y.u] :=
  (le_sup_left : adjoinTuple K₀ T ≤ adjoinTuple (adjoinTuple K₀ T) ![Y.u]) (ChartCast.mem_adjoinTuple K₀ T i)

theorem parameter_mem_adjoinTuple (Y : PushedValuation X) : Y.u ∈ adjoinTuple (adjoinTuple K₀ T) ![Y.u] := ChartCast.mem_adjoinTuple _ ![Y.u] 0

noncomputable def restrictToBaseField (Y : PushedValuation X) : K₀ →ₐ[k] Ω := Y.Q.comp (inclusion (le_adjoinTuple_parameter Y))

noncomputable def imageCoordinatesAppendU (Y : PushedValuation X) : Fin (j + 1) → Ω := Fin.append (fun i => Y.Q ⟨T i, coordinate_mem_adjoinTuple_parameter Y i⟩) ![Y.u]

theorem imageCoordinatesAppendU_castAdd (Y : PushedValuation X) (i : Fin j) : imageCoordinatesAppendU Y (Fin.castAdd 1 i) = Y.Q ⟨T i, coordinate_mem_adjoinTuple_parameter Y i⟩ := by
  simp [imageCoordinatesAppendU]

theorem imageCoordinatesAppendU_last (Y : PushedValuation X) : imageCoordinatesAppendU Y (Fin.natAdd j 0) = Y.u := by
  simp [imageCoordinatesAppendU]

theorem adjoin_imageCoordinatesAppendU_eq_fieldRange (Y : PushedValuation X) : adjoinTuple (restrictToBaseField Y).fieldRange (imageCoordinatesAppendU Y) = Y.Q.fieldRange := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rintro y hy
      obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
      exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
    · rw [adjoin_le_iff]
      rintro y ⟨i, rfl⟩
      refine Fin.addCases (fun i₁ => ?_) (fun i₁ => ?_) i
      · rw [imageCoordinatesAppendU_castAdd]; exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
      · have e : i₁ = 0 := Subsingleton.elim _ _
        subst e
        rw [imageCoordinatesAppendU_last]
        exact AlgHom.mem_fieldRange.2 ⟨⟨Y.u, parameter_mem_adjoinTuple Y⟩, Y.Q_u _ rfl⟩
  · apply fieldRange_le_of_le_map_comap
    refine sup_le (sup_le ?_ ?_) ?_
    · intro y hy
      refine mem_map_comap_of_map_mem _ _ (le_adjoinTuple_parameter Y hy) ?_
      exact (le_sup_left : (restrictToBaseField Y).fieldRange ≤ adjoinTuple (restrictToBaseField Y).fieldRange (imageCoordinatesAppendU Y))
        (AlgHom.mem_fieldRange.2 ⟨⟨y, hy⟩, rfl⟩)
    · rw [adjoin_le_iff]
      rintro y ⟨i, rfl⟩
      refine mem_map_comap_of_map_mem _ _ (coordinate_mem_adjoinTuple_parameter Y i) ?_
      rw [← imageCoordinatesAppendU_castAdd]
      exact ChartCast.mem_adjoinTuple _ _ _
    · rw [adjoin_le_iff]
      rintro y ⟨i, rfl⟩
      have e : i = 0 := Subsingleton.elim _ _
      subst e
      refine mem_map_comap_of_map_mem _ _ (parameter_mem_adjoinTuple Y) ?_
      rw [Y.Q_u _ rfl, ← imageCoordinatesAppendU_last Y]
      exact ChartCast.mem_adjoinTuple _ _ _

theorem essFiniteType_restrictToBaseField_fieldRange (Y : PushedValuation X) (h : Algebra.EssFiniteType k K₀) : Algebra.EssFiniteType k (restrictToBaseField Y).fieldRange :=
  Algebra.EssFiniteType.of_surjective (PushedEmbedding.toFieldRange (restrictToBaseField Y)) (PushedEmbedding.toFieldRange_surjective (restrictToBaseField Y))

theorem essFiniteType_embedding_fieldRange (Y : PushedValuation X) (h : Algebra.EssFiniteType k (adjoinTuple K₀ T)) : Algebra.EssFiniteType k Y.Q.fieldRange :=
  have := PushedEmbedding.essFiniteType_adjoinTuple h ![Y.u]
  Algebra.EssFiniteType.of_surjective (PushedEmbedding.toFieldRange Y.Q) (PushedEmbedding.toFieldRange_surjective Y.Q)

theorem hasLocalMonomializationAtAllEmbeddings_fieldRange (Y : PushedValuation X) (h : HasLocalMonomializationAtAllEmbeddings (normValuation Ω) K₀) : HasLocalMonomializationAtAllEmbeddings (normValuation Ω) (restrictToBaseField Y).fieldRange := by
  intro Q'
  have e : (Q'.comp (PushedEmbedding.toFieldRange (restrictToBaseField Y))).fieldRange = Q'.fieldRange := by
    ext y
    simp only [AlgHom.mem_fieldRange, AlgHom.comp_apply]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨x', rfl⟩ := PushedEmbedding.toFieldRange_surjective (restrictToBaseField Y) x
      exact ⟨x', rfl⟩
  rw [← e]; exact h _

theorem isGaussTuple_parameter (Y : PushedValuation X) : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) a).val ![Y.u] ![Y.ru] :=
  GaussTorusAction.isGaussTuple_of_append Y.gauss

theorem transcendental_parameter (Y : PushedValuation X) : Transcendental (adjoinTuple K₀ T) Y.u := by
  have hG : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val ![Y.u] ![Y.ru] := isGaussTuple_of_le le_sup_left (isGaussTuple_parameter Y)
  have := JacobianBound.algebraicIndependent_of_isGaussTuple (R := adjoinTuple K₀ T) (adjoinTuple K₀ T) (fun z => z.2) Subtype.val_injective hG
    (fun i => by rw [Subsingleton.elim i 0]; exact Y.ru_pos)
  simpa using this.transcendental 0

theorem algebraicIndependent_imageCoordinatesAppendU (Y : PushedValuation X) (hT : AlgebraicIndependent K₀ T) :
    AlgebraicIndependent (restrictToBaseField Y).fieldRange (imageCoordinatesAppendU Y) := by
  let L := adjoinTuple (adjoinTuple K₀ T) ![Y.u]
  let _ : Algebra K₀ L := (inclusion (le_adjoinTuple_parameter Y)).toRingHom.toAlgebra
  let x : Fin (j + 1) → L := Fin.append (fun i => ⟨T i, coordinate_mem_adjoinTuple_parameter Y i⟩) ![⟨Y.u, parameter_mem_adjoinTuple Y⟩]
  have h0 : AlgebraicIndependent K₀ (Fin.append T ![Y.u]) := FlowStabilizationCorankSucc.AdjoinCorank.algebraicIndependent_append_single K₀ hT (transcendental_parameter Y)
  let v : L →ₐ[K₀] Ω := { (L.val : L →+* Ω) with commutes' := fun _ => rfl }
  have hv : (v ∘ x) = Fin.append T ![Y.u] := by
    funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Function.comp_apply, x, Fin.append_left]; rfl
    · rw [Subsingleton.elim i 0]
      simp only [Function.comp_apply, x, Fin.append_right, Matrix.cons_val_zero]; rfl
  have h1 : AlgebraicIndependent K₀ x := by
    refine AlgebraicIndependent.of_comp v ?_
    rw [hv]; exact h0
  have h2 := h1.ringHom_of_comp_eq (f := (PushedEmbedding.toFieldRange (restrictToBaseField Y) : K₀ →+* (restrictToBaseField Y).fieldRange)) (g := (Y.Q : L →+* Ω))
    (PushedEmbedding.toFieldRange_surjective (restrictToBaseField Y)) (Y.Q : L →+* Ω).injective (RingHom.ext fun _ => rfl)
  have e : (Y.Q : L →+* Ω) ∘ x = imageCoordinatesAppendU Y := by
    funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [x, imageCoordinatesAppendU]
    · rw [Subsingleton.elim i 0]
      simp only [Function.comp_apply, x, imageCoordinatesAppendU, Fin.append_right]
      exact Y.Q_u _ rfl
  rw [← e]; exact h2

theorem isRankOneFunctionFieldValuation_restrict_embedding (hB : LargeField k Ω) (Y : PushedValuation X) (h : Algebra.EssFiniteType k (adjoinTuple K₀ T)) :
    Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) Y.Q.fieldRange) := by
  have hu := (MonomialElements.nnnorm_parameter_and_nnnorm_pushVariables Y).1
  refine ChartCast.isRankOneFunctionFieldValuation_restrict hB (essFiniteType_embedding_fieldRange Y h) (AlgHom.mem_fieldRange.2 ⟨⟨Y.u, parameter_mem_adjoinTuple Y⟩, Y.Q_u _ rfl⟩) ?_ ?_
  · rw [hu]; exact ne_of_gt Y.ru_pos
  · rw [hu]; exact ne_of_lt Y.ru_lt

theorem exists_algHom_adjoin_extending {L : IntermediateField k Ω} {M : ℕ} {b : Fin M → Ω} (Q : L →ₐ[k] Ω)
    (i1 : Function.Injective (MvPolynomial.eval₂Hom (L.val : L →+* Ω) b))
    (i2 : Function.Injective (MvPolynomial.eval₂Hom (Q : L →+* Ω) b)) :
    ∃ Qa : adjoinTuple L b →ₐ[k] Ω, (∀ (f : L) (f' : adjoinTuple L b), (f : Ω) = f' → Qa f' = Q f) ∧
      (∀ i (f' : adjoinTuple L b), (f' : Ω) = b i → Qa f' = b i) := by
  obtain ⟨Qa, h1, h2⟩ := PushedEmbedding.exists_algHom_adjoinTuple_extend Q i1 i2
  refine ⟨Qa, fun f f' e => ?_, fun i f' e => ?_⟩
  · have : f' = IntermediateField.inclusion le_sup_left f := Subtype.ext e.symm
    rw [this, h1]
  · have : f' = ⟨b i, PushedEmbedding.mem_adjoinTuple L b i⟩ := Subtype.ext e
    rw [this, h2]

theorem exists_extension_embedding_adjoin_gauss (Y : PushedValuation X) (ha : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1) :
    ∃ Qa : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a →ₐ[k] Ω,
      (∀ (f : adjoinTuple (adjoinTuple K₀ T) ![Y.u]) (f' : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a), (f : Ω) = f' → Qa f' = Y.Q f) ∧
      (∀ i (f' : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a), (f' : Ω) = a i → Qa f' = a i) := by
  have hpos : ∀ i : Fin N, (0 : ℝ≥0) < (1 : Fin N → ℝ≥0) i := fun i => by rw [Pi.one_apply]; exact one_pos
  have g1 : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) ![Y.u]).val a 1 := MonomialElements.isGaussTuple_adjoinTuple_swap ha (isGaussTuple_parameter Y)
  have g2 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val a 1 := MonomialElements.isGaussTuple_of_append_left Y.gauss₁
  have i1 := PushedEmbedding.eval₂Hom_injective_of_isGaussTuple g1 hpos
  have i2 := PushedEmbedding.eval₂Hom_injective_of_isGaussTuple_fieldRange Y.Q g2 hpos
  exact exists_algHom_adjoin_extending Y.Q i1 i2

theorem exists_toAlgEquiv_fixes_base_scales_coordinate_of_isTorus (Y : PushedValuation X) (ha : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1) (i : Fin j) (t : Fin n)
    (ht : (FF t).IsTorus K₀ T i) : ∃ l : Fin N, (∀ f ∈ (restrictToBaseField Y).fieldRange, (Y.FF₁ t).g f = f) ∧
      ∀ i', (Y.FF₁ t).g (imageCoordinatesAppendU Y i') = if i' = Fin.castAdd 1 i then imageCoordinatesAppendU Y i' * (1 + a l) else imageCoordinatesAppendU Y i' := by
  obtain ⟨Qa, hQa1, hQa2⟩ := exists_extension_embedding_adjoin_gauss Y ha
  obtain ⟨l, hfix, hT⟩ := ht
  have key := fun (f : adjoinTuple (adjoinTuple K₀ T) ![Y.u]) (h : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a) (hf : (f : Ω) ∈ adjoinTuple K₀ T)
    (hh : (FF t).g f = h) => Y.ind' Qa hQa1 hQa2 t f h hf hh
  refine ⟨l, fun f hf => ?_, fun i' => ?_⟩
  · obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hf
    have hx : ((inclusion (le_adjoinTuple_parameter Y) x : adjoinTuple (adjoinTuple K₀ T) ![Y.u]) : Ω) ∈ adjoinTuple K₀ T := (le_sup_left : K₀ ≤ adjoinTuple K₀ T) x.2
    have := key (inclusion (le_adjoinTuple_parameter Y) x) (inclusion le_sup_left (inclusion (le_adjoinTuple_parameter Y) x)) hx (hfix _ x.2)
    rw [hQa1 _ _ rfl] at this
    exact this
  · refine Fin.addCases (fun i₁ => ?_) (fun i₁ => ?_) i'
    · rw [imageCoordinatesAppendU_castAdd]
      have hTi : ((⟨T i₁, coordinate_mem_adjoinTuple_parameter Y i₁⟩ : adjoinTuple (adjoinTuple K₀ T) ![Y.u]) : Ω) ∈ adjoinTuple K₀ T := ChartCast.mem_adjoinTuple K₀ T i₁
      have hg := hT i₁
      by_cases hi : i₁ = i
      · subst hi
        rw [if_pos rfl] at hg
        rw [if_pos rfl]
        let h : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a :=
          inclusion le_sup_left (⟨T i₁, coordinate_mem_adjoinTuple_parameter Y i₁⟩ : adjoinTuple (adjoinTuple K₀ T) ![Y.u]) * (1 + ⟨a l, PushedEmbedding.mem_adjoinTuple _ a l⟩)
        have := key ⟨T i₁, coordinate_mem_adjoinTuple_parameter Y i₁⟩ h hTi hg
        rw [this]
        simp only [h, map_mul, map_add, map_one]
        rw [hQa1 ⟨T i₁, coordinate_mem_adjoinTuple_parameter Y i₁⟩ _ rfl, hQa2 l _ rfl]
      · have hne : Fin.castAdd 1 i₁ ≠ Fin.castAdd 1 i := fun e => hi (Fin.castAdd_injective _ _ e)
        rw [if_neg hi] at hg
        rw [if_neg hne]
        have := key ⟨T i₁, coordinate_mem_adjoinTuple_parameter Y i₁⟩ (inclusion le_sup_left ⟨T i₁, coordinate_mem_adjoinTuple_parameter Y i₁⟩) hTi hg
        rw [this, hQa1 ⟨T i₁, coordinate_mem_adjoinTuple_parameter Y i₁⟩ _ rfl]
    · rw [Subsingleton.elim i₁ 0, imageCoordinatesAppendU_last]
      have hne : Fin.natAdd j (0 : Fin 1) ≠ Fin.castAdd 1 i := by
        intro e
        have h1 := congrArg Fin.val e
        have h2 := i.isLt
        simp at h1
        omega
      rw [if_neg hne]
      exact Y.families_apply_generator_eq.1 t

theorem hasLocalMonomialization_embedding_fieldRange (hTorELU : TorusInvariantGaussAndLocalMonomialization k Ω) (Y : PushedValuation X) (hS : FlowStabilizationCorankSucc.InductionDatumCondition K₀ T a)
    (hT' : ∀ i : Fin j, ∃ (t : Fin n) (l : Fin N), (∀ f ∈ (restrictToBaseField Y).fieldRange, (Y.FF₁ t).g f = f) ∧
      ∀ i', (Y.FF₁ t).g (imageCoordinatesAppendU Y i') = if i' = Fin.castAdd 1 i then imageCoordinatesAppendU Y i' * (1 + a l) else imageCoordinatesAppendU Y i') :
    HasLocalMonomialization (normValuation Ω) Y.Q.fieldRange := by
  have hr := adjoin_imageCoordinatesAppendU_eq_fieldRange Y
  have hG : IsGaussTuple (normValuation Ω) (adjoinTuple (restrictToBaseField Y).fieldRange (imageCoordinatesAppendU Y)).val (Fin.append a Y.c) 1 := by
    rw [hr]; exact Y.gauss₁
  have htor : ∀ i, ∃ Φ : IsometricFamily (adjoinTuple (restrictToBaseField Y).fieldRange (imageCoordinatesAppendU Y)) (Fin.append a Y.c),
      Φ.IsTorus (restrictToBaseField Y).fieldRange (imageCoordinatesAppendU Y) i := by
    intro i
    refine Fin.addCases (fun i₁ => ?_) (fun i₁ => ?_) i
    · obtain ⟨t, l, h1, h2⟩ := hT' i₁
      refine ⟨ChartCast.FamilyCast.cast hr.symm (Y.FF₁ t), Fin.castAdd X.e l, h1, fun i' => ?_⟩
      rw [Fin.append_left]; exact h2 i'
    · rw [Subsingleton.elim i₁ 0]
      obtain ⟨hτ1, l, hτ2⟩ := Y.τ_eq
      refine ⟨ChartCast.FamilyCast.cast hr.symm Y.τ, l, fun f hf => ?_, fun i' => ?_⟩
      · obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hf
        exact hτ1 (inclusion (le_adjoinTuple_parameter Y) x) ((le_sup_left : K₀ ≤ adjoinTuple K₀ T) x.2)
      · refine Fin.addCases (fun i₂ => ?_) (fun i₂ => ?_) i'
        · have hne : Fin.castAdd 1 i₂ ≠ Fin.natAdd j (0 : Fin 1) := by
            intro e
            have h1 := congrArg Fin.val e
            have h2 := i₂.isLt
            simp at h1
            omega
          rw [if_neg hne, imageCoordinatesAppendU_castAdd]
          exact hτ1 ⟨T i₂, coordinate_mem_adjoinTuple_parameter Y i₂⟩ (ChartCast.mem_adjoinTuple K₀ T i₂)
        · rw [Subsingleton.elim i₂ 0, if_pos rfl, imageCoordinatesAppendU_last]
          exact hτ2
  have := (hTorELU (restrictToBaseField Y).fieldRange (j + 1) (imageCoordinatesAppendU Y) (N + X.e) (Fin.append a Y.c) (essFiniteType_restrictToBaseField_fieldRange Y hS.1)
    (algebraicIndependent_imageCoordinatesAppendU Y hS.2.1) hG htor).2 (ChartCast.hasLocalMonomialization_of_allEmbeddings (hasLocalMonomializationAtAllEmbeddings_fieldRange Y hS.2.2.1))
  rwa [hr] at this

end
end BaseFieldRestriction

open Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum.BaseFieldRestriction in
theorem pushedFieldCoordinatesAndTori_of_torusInvariant {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (hTorELU : TorusInvariantGaussAndLocalMonomialization k Ω) : PushedFieldCoordinatesAndTori k Ω := by
  intro _ _ _ hB K₀ j T N a n St hS p nA ℓA X Y
  have hT' : ∀ i : Fin j, ∃ (t : Fin n) (l : Fin N), (∀ f ∈ (restrictToBaseField Y).fieldRange, (Y.FF₁ t).g f = f) ∧
      ∀ i', (Y.FF₁ t).g (imageCoordinatesAppendU Y i') = if i' = Fin.castAdd 1 i then imageCoordinatesAppendU Y i' * (1 + a l) else imageCoordinatesAppendU Y i' := fun i => by
    obtain ⟨t, ht⟩ := St.tori i
    obtain ⟨l, hl⟩ := exists_toAlgEquiv_fixes_base_scales_coordinate_of_isTorus Y hS.2.2.2.2.2.2 i t ht
    exact ⟨t, l, hl⟩
  refine ⟨le_adjoinTuple_parameter Y, imageCoordinatesAppendU Y, fun i f hf => ?_, imageCoordinatesAppendU_last Y, adjoin_imageCoordinatesAppendU_eq_fieldRange Y, essFiniteType_restrictToBaseField_fieldRange Y hS.1, algebraicIndependent_imageCoordinatesAppendU Y hS.2.1,
    hasLocalMonomializationAtAllEmbeddings_fieldRange Y hS.2.2.1, isRankOneFunctionFieldValuation_restrict_embedding hB Y hS.2.2.2.1.1, hasLocalMonomialization_embedding_fieldRange hTorELU Y hS hT', hT'⟩
  rw [imageCoordinatesAppendU_castAdd]
  congr 1
  exact Subtype.ext hf.symm

end Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
