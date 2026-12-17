import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.TransportedSeriesDatum
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerLevels
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleSwap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EmbeddingFieldRangeRank
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TranscendentalAppend
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinParams
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace BaseEmbedding
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isGaussTuple_of_le {L L' : IntermediateField k Ω} (h : L ≤ L') {M : ℕ} {x : Fin M → Ω} {r : Fin M → ℝ≥0}
    (hx : IsGaussTuple (normValuation Ω) L'.val x r) : IsGaussTuple (normValuation Ω) L.val x r := by
  refine ⟨hx.1, fun q d => ?_⟩
  have := hx.2 (q.map (IntermediateField.inclusion h : L →+* L')) d
  rwa [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at this

theorem mem_map_comap_of_apply_mem {L : IntermediateField k Ω} (Q : L →ₐ[k] Ω) (M : IntermediateField k Ω) {y : Ω} (hy : y ∈ L)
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
  {FF : Fin n → ParameterFamily (adjoinParams K₀ T) a} {p nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) (adjoinParams K₀ T)) Ω 1}
  {X : ChartTower p (adjoinParams K₀ T) a FF ℓA}

theorem le_adjoinParams_var (Y : PushedValuationData X) : K₀ ≤ adjoinParams (adjoinParams K₀ T) ![Y.u] := le_sup_left.trans le_sup_left

theorem param_mem_adjoinParams (Y : PushedValuationData X) (i : Fin j) : T i ∈ adjoinParams (adjoinParams K₀ T) ![Y.u] :=
  (le_sup_left : adjoinParams K₀ T ≤ adjoinParams (adjoinParams K₀ T) ![Y.u]) (CastChart.apply_mem_adjoinParams K₀ T i)

theorem var_mem_adjoinParams (Y : PushedValuationData X) : Y.u ∈ adjoinParams (adjoinParams K₀ T) ![Y.u] := CastChart.apply_mem_adjoinParams _ ![Y.u] 0

noncomputable def baseEmbedding (Y : PushedValuationData X) : K₀ →ₐ[k] Ω := Y.Q.comp (inclusion (le_adjoinParams_var Y))

noncomputable def mappedCoordinatesAppendParam (Y : PushedValuationData X) : Fin (j + 1) → Ω := Fin.append (fun i => Y.Q ⟨T i, param_mem_adjoinParams Y i⟩) ![Y.u]

theorem mappedCoordinatesAppendParam_castAdd (Y : PushedValuationData X) (i : Fin j) : mappedCoordinatesAppendParam Y (Fin.castAdd 1 i) = Y.Q ⟨T i, param_mem_adjoinParams Y i⟩ := by
  simp [mappedCoordinatesAppendParam]

theorem mappedCoordinatesAppendParam_last (Y : PushedValuationData X) : mappedCoordinatesAppendParam Y (Fin.natAdd j 0) = Y.u := by
  simp [mappedCoordinatesAppendParam]

theorem adjoinParams_baseEmbedding_fieldRange_eq (Y : PushedValuationData X) : adjoinParams (baseEmbedding Y).fieldRange (mappedCoordinatesAppendParam Y) = Y.Q.fieldRange := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rintro y hy
      obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
      exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
    · rw [adjoin_le_iff]
      rintro y ⟨i, rfl⟩
      refine Fin.addCases (fun i₁ => ?_) (fun i₁ => ?_) i
      · rw [mappedCoordinatesAppendParam_castAdd]; exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
      · have e : i₁ = 0 := Subsingleton.elim _ _
        subst e
        rw [mappedCoordinatesAppendParam_last]
        exact AlgHom.mem_fieldRange.2 ⟨⟨Y.u, var_mem_adjoinParams Y⟩, Y.Q_u _ rfl⟩
  · apply fieldRange_le_of_le_map_comap
    refine sup_le (sup_le ?_ ?_) ?_
    · intro y hy
      refine mem_map_comap_of_apply_mem _ _ (le_adjoinParams_var Y hy) ?_
      exact (le_sup_left : (baseEmbedding Y).fieldRange ≤ adjoinParams (baseEmbedding Y).fieldRange (mappedCoordinatesAppendParam Y))
        (AlgHom.mem_fieldRange.2 ⟨⟨y, hy⟩, rfl⟩)
    · rw [adjoin_le_iff]
      rintro y ⟨i, rfl⟩
      refine mem_map_comap_of_apply_mem _ _ (param_mem_adjoinParams Y i) ?_
      rw [← mappedCoordinatesAppendParam_castAdd]
      exact CastChart.apply_mem_adjoinParams _ _ _
    · rw [adjoin_le_iff]
      rintro y ⟨i, rfl⟩
      have e : i = 0 := Subsingleton.elim _ _
      subst e
      refine mem_map_comap_of_apply_mem _ _ (var_mem_adjoinParams Y) ?_
      rw [Y.Q_u _ rfl, ← mappedCoordinatesAppendParam_last Y]
      exact CastChart.apply_mem_adjoinParams _ _ _

theorem essFiniteType_baseEmbedding_fieldRange (Y : PushedValuationData X) (h : Algebra.EssFiniteType k K₀) : Algebra.EssFiniteType k (baseEmbedding Y).fieldRange :=
  Algebra.EssFiniteType.of_surjective (PushedEmbedding.fieldRangeRestrict (baseEmbedding Y)) (PushedEmbedding.fieldRangeRestrict_surjective (baseEmbedding Y))

theorem essFiniteType_embedding_fieldRange (Y : PushedValuationData X) (h : Algebra.EssFiniteType k (adjoinParams K₀ T)) : Algebra.EssFiniteType k Y.Q.fieldRange :=
  have := PushedEmbedding.essFiniteType_adjoinParams h ![Y.u]
  Algebra.EssFiniteType.of_surjective (PushedEmbedding.fieldRangeRestrict Y.Q) (PushedEmbedding.fieldRangeRestrict_surjective Y.Q)

theorem hasMonomialLocalUniformizationEverywhere_baseEmbedding (Y : PushedValuationData X) (h : HasMonomialLocalUniformizationEverywhere (normValuation Ω) K₀) : HasMonomialLocalUniformizationEverywhere (normValuation Ω) (baseEmbedding Y).fieldRange := by
  intro Q'
  have e : (Q'.comp (PushedEmbedding.fieldRangeRestrict (baseEmbedding Y))).fieldRange = Q'.fieldRange := by
    ext y
    simp only [AlgHom.mem_fieldRange, AlgHom.comp_apply]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨x', rfl⟩ := PushedEmbedding.fieldRangeRestrict_surjective (baseEmbedding Y) x
      exact ⟨x', rfl⟩
  rw [← e]; exact h _

theorem isGaussTuple_var (Y : PushedValuationData X) : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K₀ T) a).val ![Y.u] ![Y.ru] :=
  GaussTorus.isGaussTuple_of_append_left Y.gauss

theorem transcendental_var (Y : PushedValuationData X) : Transcendental (adjoinParams K₀ T) Y.u := by
  have hG : IsGaussTuple (normValuation Ω) (adjoinParams K₀ T).val ![Y.u] ![Y.ru] := isGaussTuple_of_le le_sup_left (isGaussTuple_var Y)
  have := JacobianBound.algebraicIndependent_of_isGaussTuple (R := adjoinParams K₀ T) (adjoinParams K₀ T) (fun z => z.2) Subtype.val_injective hG
    (fun i => by rw [Subsingleton.elim i 0]; exact Y.ru_pos)
  simpa using this.transcendental 0

theorem algebraicIndependent_mappedCoordinatesAppendParam (Y : PushedValuationData X) (hT : AlgebraicIndependent K₀ T) :
    AlgebraicIndependent (baseEmbedding Y).fieldRange (mappedCoordinatesAppendParam Y) := by
  let L := adjoinParams (adjoinParams K₀ T) ![Y.u]
  let _ : Algebra K₀ L := (inclusion (le_adjoinParams_var Y)).toRingHom.toAlgebra
  let x : Fin (j + 1) → L := Fin.append (fun i => ⟨T i, param_mem_adjoinParams Y i⟩) ![⟨Y.u, var_mem_adjoinParams Y⟩]
  have h0 : AlgebraicIndependent K₀ (Fin.append T ![Y.u]) := StabilizingGaussExtensionCorankSucc.AdjoinTranscendental.algebraicIndependent_append_of_transcendental K₀ hT (transcendental_var Y)
  let v : L →ₐ[K₀] Ω := { (L.val : L →+* Ω) with commutes' := fun _ => rfl }
  have hv : (v ∘ x) = Fin.append T ![Y.u] := by
    funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Function.comp_apply, x, Fin.append_left]; rfl
    · rw [Subsingleton.elim i 0]
      simp only [Function.comp_apply, x, Fin.append_right, Matrix.cons_val_zero]; rfl
  have h1 : AlgebraicIndependent K₀ x := by
    refine AlgebraicIndependent.of_comp v ?_
    rw [hv]; exact h0
  have h2 := h1.ringHom_of_comp_eq (f := (PushedEmbedding.fieldRangeRestrict (baseEmbedding Y) : K₀ →+* (baseEmbedding Y).fieldRange)) (g := (Y.Q : L →+* Ω))
    (PushedEmbedding.fieldRangeRestrict_surjective (baseEmbedding Y)) (Y.Q : L →+* Ω).injective (RingHom.ext fun _ => rfl)
  have e : (Y.Q : L →+* Ω) ∘ x = mappedCoordinatesAppendParam Y := by
    funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [x, mappedCoordinatesAppendParam]
    · rw [Subsingleton.elim i 0]
      simp only [Function.comp_apply, x, mappedCoordinatesAppendParam, Fin.append_right]
      exact Y.Q_u _ rfl
  rw [← e]; exact h2

theorem isRankOneValuedFunctionField_restrictValuation_fieldRange (hB : IsLargeExtension k Ω) (Y : PushedValuationData X) (h : Algebra.EssFiniteType k (adjoinParams K₀ T)) :
    IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) Y.Q.fieldRange) := by
  have hu := (MonomialElements.nnnorm_distinguishedVar_and_letterVar Y).1
  refine CastChart.isRankOneValuedFunctionField_restrictValuation hB (essFiniteType_embedding_fieldRange Y h) (AlgHom.mem_fieldRange.2 ⟨⟨Y.u, var_mem_adjoinParams Y⟩, Y.Q_u _ rfl⟩) ?_ ?_
  · rw [hu]; exact ne_of_gt Y.ru_pos
  · rw [hu]; exact ne_of_lt Y.ru_lt

theorem exists_algHom_extension_to_adjoin_of_injective {L : IntermediateField k Ω} {M : ℕ} {b : Fin M → Ω} (Q : L →ₐ[k] Ω)
    (i1 : Function.Injective (MvPolynomial.eval₂Hom (L.val : L →+* Ω) b))
    (i2 : Function.Injective (MvPolynomial.eval₂Hom (Q : L →+* Ω) b)) :
    ∃ Qa : adjoinParams L b →ₐ[k] Ω, (∀ (f : L) (f' : adjoinParams L b), (f : Ω) = f' → Qa f' = Q f) ∧
      (∀ i (f' : adjoinParams L b), (f' : Ω) = b i → Qa f' = b i) := by
  obtain ⟨Qa, h1, h2⟩ := PushedEmbedding.exists_algHom_adjoinParams_extend Q i1 i2
  refine ⟨Qa, fun f f' e => ?_, fun i f' e => ?_⟩
  · have : f' = IntermediateField.inclusion le_sup_left f := Subtype.ext e.symm
    rw [this, h1]
  · have : f' = ⟨b i, PushedEmbedding.mem_adjoinParams L b i⟩ := Subtype.ext e
    rw [this, h2]

theorem exists_embedding_extension_to_adjoin (Y : PushedValuationData X) (ha : IsGaussTuple (normValuation Ω) (adjoinParams K₀ T).val a 1) :
    ∃ Qa : adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) a →ₐ[k] Ω,
      (∀ (f : adjoinParams (adjoinParams K₀ T) ![Y.u]) (f' : adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) a), (f : Ω) = f' → Qa f' = Y.Q f) ∧
      (∀ i (f' : adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) a), (f' : Ω) = a i → Qa f' = a i) := by
  have hpos : ∀ i : Fin N, (0 : ℝ≥0) < (1 : Fin N → ℝ≥0) i := fun i => by rw [Pi.one_apply]; exact one_pos
  have g1 : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K₀ T) ![Y.u]).val a 1 := MonomialElements.isGaussTuple_adjoinParams_swap ha (isGaussTuple_var Y)
  have g2 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val a 1 := MonomialElements.isGaussTuple_of_append Y.gauss₁
  have i1 := PushedEmbedding.eval₂Hom_injective_of_isGaussTuple g1 hpos
  have i2 := PushedEmbedding.eval₂Hom_injective_of_isGaussTuple_fieldRange Y.Q g2 hpos
  exact exists_algHom_extension_to_adjoin_of_injective Y.Q i1 i2

theorem exists_aut_eq_torus_of_isTorusAction (Y : PushedValuationData X) (ha : IsGaussTuple (normValuation Ω) (adjoinParams K₀ T).val a 1) (i : Fin j) (t : Fin n)
    (ht : (FF t).IsTorusAction K₀ T i) : ∃ l : Fin N, (∀ f ∈ (baseEmbedding Y).fieldRange, (Y.FF₁ t).g f = f) ∧
      ∀ i', (Y.FF₁ t).g (mappedCoordinatesAppendParam Y i') = if i' = Fin.castAdd 1 i then mappedCoordinatesAppendParam Y i' * (1 + a l) else mappedCoordinatesAppendParam Y i' := by
  obtain ⟨Qa, hQa1, hQa2⟩ := exists_embedding_extension_to_adjoin Y ha
  obtain ⟨l, hfix, hT⟩ := ht
  have key := fun (f : adjoinParams (adjoinParams K₀ T) ![Y.u]) (h : adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) a) (hf : (f : Ω) ∈ adjoinParams K₀ T)
    (hh : (FF t).g f = h) => Y.ind' Qa hQa1 hQa2 t f h hf hh
  refine ⟨l, fun f hf => ?_, fun i' => ?_⟩
  · obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hf
    have hx : ((inclusion (le_adjoinParams_var Y) x : adjoinParams (adjoinParams K₀ T) ![Y.u]) : Ω) ∈ adjoinParams K₀ T := (le_sup_left : K₀ ≤ adjoinParams K₀ T) x.2
    have := key (inclusion (le_adjoinParams_var Y) x) (inclusion le_sup_left (inclusion (le_adjoinParams_var Y) x)) hx (hfix _ x.2)
    rw [hQa1 _ _ rfl] at this
    exact this
  · refine Fin.addCases (fun i₁ => ?_) (fun i₁ => ?_) i'
    · rw [mappedCoordinatesAppendParam_castAdd]
      have hTi : ((⟨T i₁, param_mem_adjoinParams Y i₁⟩ : adjoinParams (adjoinParams K₀ T) ![Y.u]) : Ω) ∈ adjoinParams K₀ T := CastChart.apply_mem_adjoinParams K₀ T i₁
      have hg := hT i₁
      by_cases hi : i₁ = i
      · subst hi
        rw [if_pos rfl] at hg
        rw [if_pos rfl]
        let h : adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) a :=
          inclusion le_sup_left (⟨T i₁, param_mem_adjoinParams Y i₁⟩ : adjoinParams (adjoinParams K₀ T) ![Y.u]) * (1 + ⟨a l, PushedEmbedding.mem_adjoinParams _ a l⟩)
        have := key ⟨T i₁, param_mem_adjoinParams Y i₁⟩ h hTi hg
        rw [this]
        simp only [h, map_mul, map_add, map_one]
        rw [hQa1 ⟨T i₁, param_mem_adjoinParams Y i₁⟩ _ rfl, hQa2 l _ rfl]
      · have hne : Fin.castAdd 1 i₁ ≠ Fin.castAdd 1 i := fun e => hi (Fin.castAdd_injective _ _ e)
        rw [if_neg hi] at hg
        rw [if_neg hne]
        have := key ⟨T i₁, param_mem_adjoinParams Y i₁⟩ (inclusion le_sup_left ⟨T i₁, param_mem_adjoinParams Y i₁⟩) hTi hg
        rw [this, hQa1 ⟨T i₁, param_mem_adjoinParams Y i₁⟩ _ rfl]
    · rw [Subsingleton.elim i₁ 0, mappedCoordinatesAppendParam_last]
      have hne : Fin.natAdd j (0 : Fin 1) ≠ Fin.castAdd 1 i := by
        intro e
        have h1 := congrArg Fin.val e
        have h2 := i.isLt
        simp at h1
        omega
      rw [if_neg hne]
      exact Y.pushedFamily_apply_pushedVar.1 t

theorem hasMonomialLocalUniformization_fieldRange_embedding (hTorELU : TorusInvariantValuationIsGauss k Ω) (Y : PushedValuationData X) (hS : StabilizingGaussExtensionCorankSucc.InductionDatumHypotheses K₀ T a)
    (hT' : ∀ i : Fin j, ∃ (t : Fin n) (l : Fin N), (∀ f ∈ (baseEmbedding Y).fieldRange, (Y.FF₁ t).g f = f) ∧
      ∀ i', (Y.FF₁ t).g (mappedCoordinatesAppendParam Y i') = if i' = Fin.castAdd 1 i then mappedCoordinatesAppendParam Y i' * (1 + a l) else mappedCoordinatesAppendParam Y i') :
    HasMonomialLocalUniformization (normValuation Ω) Y.Q.fieldRange := by
  have hr := adjoinParams_baseEmbedding_fieldRange_eq Y
  have hG : IsGaussTuple (normValuation Ω) (adjoinParams (baseEmbedding Y).fieldRange (mappedCoordinatesAppendParam Y)).val (Fin.append a Y.c) 1 := by
    rw [hr]; exact Y.gauss₁
  have htor : ∀ i, ∃ Φ : ParameterFamily (adjoinParams (baseEmbedding Y).fieldRange (mappedCoordinatesAppendParam Y)) (Fin.append a Y.c),
      Φ.IsTorusAction (baseEmbedding Y).fieldRange (mappedCoordinatesAppendParam Y) i := by
    intro i
    refine Fin.addCases (fun i₁ => ?_) (fun i₁ => ?_) i
    · obtain ⟨t, l, h1, h2⟩ := hT' i₁
      refine ⟨CastChart.CastFamily.castField hr.symm (Y.FF₁ t), Fin.castAdd X.e l, h1, fun i' => ?_⟩
      rw [Fin.append_left]; exact h2 i'
    · rw [Subsingleton.elim i₁ 0]
      obtain ⟨hτ1, l, hτ2⟩ := Y.τ_eq
      refine ⟨CastChart.CastFamily.castField hr.symm Y.τ, l, fun f hf => ?_, fun i' => ?_⟩
      · obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hf
        exact hτ1 (inclusion (le_adjoinParams_var Y) x) ((le_sup_left : K₀ ≤ adjoinParams K₀ T) x.2)
      · refine Fin.addCases (fun i₂ => ?_) (fun i₂ => ?_) i'
        · have hne : Fin.castAdd 1 i₂ ≠ Fin.natAdd j (0 : Fin 1) := by
            intro e
            have h1 := congrArg Fin.val e
            have h2 := i₂.isLt
            simp at h1
            omega
          rw [if_neg hne, mappedCoordinatesAppendParam_castAdd]
          exact hτ1 ⟨T i₂, param_mem_adjoinParams Y i₂⟩ (CastChart.apply_mem_adjoinParams K₀ T i₂)
        · rw [Subsingleton.elim i₂ 0, if_pos rfl, mappedCoordinatesAppendParam_last]
          exact hτ2
  have := (hTorELU (baseEmbedding Y).fieldRange (j + 1) (mappedCoordinatesAppendParam Y) (N + X.e) (Fin.append a Y.c) (essFiniteType_baseEmbedding_fieldRange Y hS.1)
    (algebraicIndependent_mappedCoordinatesAppendParam Y hS.2.1) hG htor).2 (CastChart.extensionProperty_of_forall (hasMonomialLocalUniformizationEverywhere_baseEmbedding Y hS.2.2.1))
  rwa [hr] at this

end
end BaseEmbedding

open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.BaseEmbedding in
theorem imageFieldTorusCoordinates_of_torusInvariantValuationIsGauss {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (hTorELU : TorusInvariantValuationIsGauss k Ω) : ImageFieldTorusCoordinates k Ω := by
  intro _ _ _ hB K₀ j T N a n St hS p nA ℓA X Y
  have hT' : ∀ i : Fin j, ∃ (t : Fin n) (l : Fin N), (∀ f ∈ (baseEmbedding Y).fieldRange, (Y.FF₁ t).g f = f) ∧
      ∀ i', (Y.FF₁ t).g (mappedCoordinatesAppendParam Y i') = if i' = Fin.castAdd 1 i then mappedCoordinatesAppendParam Y i' * (1 + a l) else mappedCoordinatesAppendParam Y i' := fun i => by
    obtain ⟨t, ht⟩ := St.tori i
    obtain ⟨l, hl⟩ := exists_aut_eq_torus_of_isTorusAction Y hS.2.2.2.2.2.2 i t ht
    exact ⟨t, l, hl⟩
  refine ⟨le_adjoinParams_var Y, mappedCoordinatesAppendParam Y, fun i f hf => ?_, mappedCoordinatesAppendParam_last Y, adjoinParams_baseEmbedding_fieldRange_eq Y, essFiniteType_baseEmbedding_fieldRange Y hS.1, algebraicIndependent_mappedCoordinatesAppendParam Y hS.2.1,
    hasMonomialLocalUniformizationEverywhere_baseEmbedding Y hS.2.2.1, isRankOneValuedFunctionField_restrictValuation_fieldRange hB Y hS.2.2.2.1.1, hasMonomialLocalUniformization_fieldRange_embedding hTorELU Y hS hT', hT'⟩
  rw [mappedCoordinatesAppendParam_castAdd]
  congr 1
  exact Subtype.ext hf.symm

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction
