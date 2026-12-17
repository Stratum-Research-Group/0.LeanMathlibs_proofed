import Desingularization.LogResolution.PushedValuations.PushedParameterConditions
import Desingularization.LogResolution.StableChartRefinement.FlowFamilyConstruction
import Desingularization.LogResolution.StableChartRefinement.GaussTupleSwap
import Desingularization.LogResolution.StableChartRefinement.RationalRankOfImage
import Desingularization.LogResolution.StableChartRefinement.AlgebraicIndependentAppend
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.GaussTupleAppend
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.ThickLocalMonomialization
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.TorusActionMonomialization
import Desingularization.LogResolution.StableChartRefinement.MovedGround
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
namespace BaseEmbedding
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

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
  {FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a} {p nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) (adjoinTuple K₀ T)) Ω 1}
  {X : ChartTower p (adjoinTuple K₀ T) a FF ℓA}

theorem le_adjoinTuple_gaussVariable (Y : PushedValuationWithFamilies X) : K₀ ≤ adjoinTuple (adjoinTuple K₀ T) ![Y.u] := le_sup_left.trans le_sup_left

theorem coord_mem_adjoinTuple_gaussVariable (Y : PushedValuationWithFamilies X) (i : Fin j) : T i ∈ adjoinTuple (adjoinTuple K₀ T) ![Y.u] :=
  (le_sup_left : adjoinTuple K₀ T ≤ adjoinTuple (adjoinTuple K₀ T) ![Y.u]) (ChartCast.apply_mem_adjoinTuple K₀ T i)

theorem gaussVariable_mem_adjoinTuple (Y : PushedValuationWithFamilies X) : Y.u ∈ adjoinTuple (adjoinTuple K₀ T) ![Y.u] := ChartCast.apply_mem_adjoinTuple _ ![Y.u] 0

noncomputable def baseEmbedding (Y : PushedValuationWithFamilies X) : K₀ →ₐ[k] Ω := Y.Q.comp (inclusion (le_adjoinTuple_gaussVariable Y))

noncomputable def pushedCoords (Y : PushedValuationWithFamilies X) : Fin (j + 1) → Ω := Fin.append (fun i => Y.Q ⟨T i, coord_mem_adjoinTuple_gaussVariable Y i⟩) ![Y.u]

theorem embeddingCoords_castAdd (Y : PushedValuationWithFamilies X) (i : Fin j) : pushedCoords Y (Fin.castAdd 1 i) = Y.Q ⟨T i, coord_mem_adjoinTuple_gaussVariable Y i⟩ := by
  simp [pushedCoords]

theorem embeddingCoords_natAdd_zero (Y : PushedValuationWithFamilies X) : pushedCoords Y (Fin.natAdd j 0) = Y.u := by
  simp [pushedCoords]

theorem adjoinTuple_embeddingCoords_eq_fieldRange (Y : PushedValuationWithFamilies X) : adjoinTuple (baseEmbedding Y).fieldRange (pushedCoords Y) = Y.Q.fieldRange := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rintro y hy
      obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
      exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
    · rw [adjoin_le_iff]
      rintro y ⟨i, rfl⟩
      refine Fin.addCases (fun i₁ => ?_) (fun i₁ => ?_) i
      · rw [embeddingCoords_castAdd]; exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
      · have e : i₁ = 0 := Subsingleton.elim _ _
        subst e
        rw [embeddingCoords_natAdd_zero]
        exact AlgHom.mem_fieldRange.2 ⟨⟨Y.u, gaussVariable_mem_adjoinTuple Y⟩, Y.Q_u _ rfl⟩
  · apply fieldRange_le_of_le_map_comap
    refine sup_le (sup_le ?_ ?_) ?_
    · intro y hy
      refine mem_map_comap_of_apply_mem _ _ (le_adjoinTuple_gaussVariable Y hy) ?_
      exact (le_sup_left : (baseEmbedding Y).fieldRange ≤ adjoinTuple (baseEmbedding Y).fieldRange (pushedCoords Y))
        (AlgHom.mem_fieldRange.2 ⟨⟨y, hy⟩, rfl⟩)
    · rw [adjoin_le_iff]
      rintro y ⟨i, rfl⟩
      refine mem_map_comap_of_apply_mem _ _ (coord_mem_adjoinTuple_gaussVariable Y i) ?_
      rw [← embeddingCoords_castAdd]
      exact ChartCast.apply_mem_adjoinTuple _ _ _
    · rw [adjoin_le_iff]
      rintro y ⟨i, rfl⟩
      have e : i = 0 := Subsingleton.elim _ _
      subst e
      refine mem_map_comap_of_apply_mem _ _ (gaussVariable_mem_adjoinTuple Y) ?_
      rw [Y.Q_u _ rfl, ← embeddingCoords_natAdd_zero Y]
      exact ChartCast.apply_mem_adjoinTuple _ _ _

theorem movedGround_baseEmbedding (Y : PushedValuationWithFamilies X) (hκ : ∀ c ∈ κg, c ∈ K₀) : movedGround κg (baseEmbedding Y) = Y.pushedGround :=
  (movedGround_congr hκ (fun c hc => le_adjoinTuple_gaussVariable Y (hκ c hc)) (fun f f' _ e => by
    show Y.Q f' = Y.Q (inclusion (le_adjoinTuple_gaussVariable Y) f)
    congr 1; exact Subtype.ext e.symm)).symm

theorem isSmallFiniteTypeOverGround_baseEmbedding (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) (Y : PushedValuationWithFamilies X) (h : IsSmallFiniteTypeOverGround κg K₀) :
    IsSmallFiniteTypeOverGround Y.pushedGround (baseEmbedding Y).fieldRange := by
  rw [← movedGround_baseEmbedding Y h.mem_of_mem_ground]
  refine IsSmallFiniteTypeOverGround.fieldRange hw h (baseEmbedding Y) fun c hc => ?_
  obtain ⟨ρ, hρ, hl⟩ := Y.lnk
  have h1 : ‖baseEmbedding Y c - c‖ ≤ ρ := hl (inclusion (le_adjoinTuple_gaussVariable Y) c) hc
  have h2 := h.norm_le_one _ hc
  have e : baseEmbedding Y c = (baseEmbedding Y c - c) + c := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1.trans hρ.le) h2)

theorem hasLocalMonomializationAtThick_baseEmbedding (Y : PushedValuationWithFamilies X) (hκ : ∀ c ∈ κg, c ∈ K₀) (h : HasLocalMonomializationAtThick κg (normValuation Ω) K₀) :
    HasLocalMonomializationAtThick Y.pushedGround (normValuation Ω) (baseEmbedding Y).fieldRange := by
  intro Q' hT
  have e : (Q'.comp (PushedPoint.toFieldRange (baseEmbedding Y))).fieldRange = Q'.fieldRange := by
    ext y
    simp only [AlgHom.mem_fieldRange, AlgHom.comp_apply]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨x', rfl⟩ := PushedPoint.toFieldRange_surjective (baseEmbedding Y) x
      exact ⟨x', rfl⟩
  have hg : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.movedGround Y.pushedGround Q' = Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.movedGround κg (Q'.comp (PushedPoint.toFieldRange (baseEmbedding Y))) := by
    show movedGround Y.pushedGround Q' = movedGround κg (Q'.comp (PushedPoint.toFieldRange (baseEmbedding Y)))
    rw [← movedGround_baseEmbedding Y hκ]
    exact movedGround_comp (baseEmbedding Y) Q' _ (fun f => AlgHom.mem_fieldRange.2 ⟨f, rfl⟩) (fun f => rfl)
  rw [hg, ← e]
  exact h _ (by rw [e]; exact hT)

theorem isGaussTuple_gaussVariable (Y : PushedValuationWithFamilies X) : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) a).val ![Y.u] ![Y.ru] :=
  Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.GaussTupleAppend.isGaussTuple_of_append Y.gauss

theorem transcendental_gaussVariable (Y : PushedValuationWithFamilies X) : Transcendental (adjoinTuple K₀ T) Y.u := by
  have hG : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val ![Y.u] ![Y.ru] := isGaussTuple_of_le le_sup_left (isGaussTuple_gaussVariable Y)
  have := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.algebraicIndependent_of_isGaussTuple (R := adjoinTuple K₀ T) (adjoinTuple K₀ T) (fun z => z.2) Subtype.val_injective hG
    (fun i => by rw [Subsingleton.elim i 0]; exact Y.ru_pos)
  simpa using this.transcendental 0

theorem algebraicIndependent_embeddingCoords (Y : PushedValuationWithFamilies X) (hT : AlgebraicIndependent K₀ T) :
    AlgebraicIndependent (baseEmbedding Y).fieldRange (pushedCoords Y) := by
  let L := adjoinTuple (adjoinTuple K₀ T) ![Y.u]
  let _ : Algebra K₀ L := (inclusion (le_adjoinTuple_gaussVariable Y)).toRingHom.toAlgebra
  let x : Fin (j + 1) → L := Fin.append (fun i => ⟨T i, coord_mem_adjoinTuple_gaussVariable Y i⟩) ![⟨Y.u, gaussVariable_mem_adjoinTuple Y⟩]
  have h0 : AlgebraicIndependent K₀ (Fin.append T ![Y.u]) := StabilizingChartTheoremCorankSucc.AdjoinedVariable.algebraicIndependent_append_single K₀ hT (transcendental_gaussVariable Y)
  let v : L →ₐ[K₀] Ω := { (L.val : L →+* Ω) with commutes' := fun _ => rfl }
  have hv : (v ∘ x) = Fin.append T ![Y.u] := by
    funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Function.comp_apply, x, Fin.append_left]; rfl
    · rw [Subsingleton.elim i 0]
      simp only [Function.comp_apply, x, Fin.append_right, Matrix.cons_val_zero]; rfl
  have h1 : AlgebraicIndependent K₀ x := by
    refine AlgebraicIndependent.of_comp v ?_
    rw [hv]; exact h0
  have h2 := h1.ringHom_of_comp_eq (f := (PushedPoint.toFieldRange (baseEmbedding Y) : K₀ →+* (baseEmbedding Y).fieldRange)) (g := (Y.Q : L →+* Ω))
    (PushedPoint.toFieldRange_surjective (baseEmbedding Y)) (Y.Q : L →+* Ω).injective (RingHom.ext fun _ => rfl)
  have e : (Y.Q : L →+* Ω) ∘ x = pushedCoords Y := by
    funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [x, pushedCoords]
    · rw [Subsingleton.elim i 0]
      simp only [Function.comp_apply, x, pushedCoords, Fin.append_right]
      exact Y.Q_u _ rfl
  rw [← e]; exact h2

theorem isValuedFunctionFieldOverGround_embedding (_hB : IsLargeHahnField k Ω) (Y : PushedValuationWithFamilies X) (_h : IsSmallFiniteTypeOverGround κg (adjoinTuple K₀ T)) :
    IsValuedFunctionFieldOverGround Y.pushedGround Y.Q.fieldRange := Y.vff

theorem exists_algHom_adjoinTuple_extend_of_injective {L : IntermediateField k Ω} {M : ℕ} {b : Fin M → Ω} (Q : L →ₐ[k] Ω)
    (i1 : Function.Injective (MvPolynomial.eval₂Hom (L.val : L →+* Ω) b))
    (i2 : Function.Injective (MvPolynomial.eval₂Hom (Q : L →+* Ω) b)) :
    ∃ Qa : adjoinTuple L b →ₐ[k] Ω, (∀ (f : L) (f' : adjoinTuple L b), (f : Ω) = f' → Qa f' = Q f) ∧
      (∀ i (f' : adjoinTuple L b), (f' : Ω) = b i → Qa f' = b i) := by
  obtain ⟨Qa, h1, h2⟩ := PushedPoint.exists_extend_algHom_adjoinTuple_of_injective Q i1 i2
  refine ⟨Qa, fun f f' e => ?_, fun i f' e => ?_⟩
  · have : f' = IntermediateField.inclusion le_sup_left f := Subtype.ext e.symm
    rw [this, h1]
  · have : f' = ⟨b i, PushedPoint.mem_adjoinTuple L b i⟩ := Subtype.ext e
    rw [this, h2]

theorem exists_extension_embedding_adjoinTuple (Y : PushedValuationWithFamilies X) (ha : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1) :
    ∃ Qa : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a →ₐ[k] Ω,
      (∀ (f : adjoinTuple (adjoinTuple K₀ T) ![Y.u]) (f' : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a), (f : Ω) = f' → Qa f' = Y.Q f) ∧
      (∀ i (f' : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a), (f' : Ω) = a i → Qa f' = a i) := by
  have hpos : ∀ i : Fin N, (0 : ℝ≥0) < (1 : Fin N → ℝ≥0) i := fun i => by rw [Pi.one_apply]; exact one_pos
  have g1 : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) ![Y.u]).val a 1 := MonomialElements.isGaussTuple_adjoinTuple_swap ha (isGaussTuple_gaussVariable Y)
  have g2 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val a 1 := MonomialElements.isGaussTuple_of_append_left Y.gauss₁
  have i1 := PushedPoint.eval₂Hom_injective_of_isGaussTuple g1 hpos
  have i2 := PushedPoint.eval₂Hom_injective_of_isGaussTuple_fieldRange Y.Q g2 hpos
  exact exists_algHom_adjoinTuple_extend_of_injective Y.Q i1 i2

theorem exists_torusAction_embeddingCoords_of_isTorusAction (Y : PushedValuationWithFamilies X) (ha : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1) (i : Fin j) (t : Fin n)
    (ht : (FF t).IsTorusAction K₀ T i) : ∃ l : Fin N, (∀ f ∈ (baseEmbedding Y).fieldRange, (Y.FF₁ t).g f = f) ∧
      ∀ i', (Y.FF₁ t).g (pushedCoords Y i') = if i' = Fin.castAdd 1 i then pushedCoords Y i' * (1 + a l) else pushedCoords Y i' := by
  obtain ⟨Qa, hQa1, hQa2⟩ := exists_extension_embedding_adjoinTuple Y ha
  obtain ⟨l, hfix, hT⟩ := ht
  have key := fun (f : adjoinTuple (adjoinTuple K₀ T) ![Y.u]) (h : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a) (hf : (f : Ω) ∈ adjoinTuple K₀ T)
    (hh : (FF t).g f = h) => Y.ind' Qa hQa1 hQa2 t f h hf hh
  refine ⟨l, fun f hf => ?_, fun i' => ?_⟩
  · obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hf
    have hx : ((inclusion (le_adjoinTuple_gaussVariable Y) x : adjoinTuple (adjoinTuple K₀ T) ![Y.u]) : Ω) ∈ adjoinTuple K₀ T := (le_sup_left : K₀ ≤ adjoinTuple K₀ T) x.2
    have := key (inclusion (le_adjoinTuple_gaussVariable Y) x) (inclusion le_sup_left (inclusion (le_adjoinTuple_gaussVariable Y) x)) hx (hfix _ x.2)
    rw [hQa1 _ _ rfl] at this
    exact this
  · refine Fin.addCases (fun i₁ => ?_) (fun i₁ => ?_) i'
    · rw [embeddingCoords_castAdd]
      have hTi : ((⟨T i₁, coord_mem_adjoinTuple_gaussVariable Y i₁⟩ : adjoinTuple (adjoinTuple K₀ T) ![Y.u]) : Ω) ∈ adjoinTuple K₀ T := ChartCast.apply_mem_adjoinTuple K₀ T i₁
      have hg := hT i₁
      by_cases hi : i₁ = i
      · subst hi
        rw [if_pos rfl] at hg
        rw [if_pos rfl]
        let h : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a :=
          inclusion le_sup_left (⟨T i₁, coord_mem_adjoinTuple_gaussVariable Y i₁⟩ : adjoinTuple (adjoinTuple K₀ T) ![Y.u]) * (1 + ⟨a l, PushedPoint.mem_adjoinTuple _ a l⟩)
        have := key ⟨T i₁, coord_mem_adjoinTuple_gaussVariable Y i₁⟩ h hTi hg
        rw [this]
        simp only [h, map_mul, map_add, map_one]
        rw [hQa1 ⟨T i₁, coord_mem_adjoinTuple_gaussVariable Y i₁⟩ _ rfl, hQa2 l _ rfl]
      · have hne : Fin.castAdd 1 i₁ ≠ Fin.castAdd 1 i := fun e => hi (Fin.castAdd_injective _ _ e)
        rw [if_neg hi] at hg
        rw [if_neg hne]
        have := key ⟨T i₁, coord_mem_adjoinTuple_gaussVariable Y i₁⟩ (inclusion le_sup_left ⟨T i₁, coord_mem_adjoinTuple_gaussVariable Y i₁⟩) hTi hg
        rw [this, hQa1 ⟨T i₁, coord_mem_adjoinTuple_gaussVariable Y i₁⟩ _ rfl]
    · rw [Subsingleton.elim i₁ 0, embeddingCoords_natAdd_zero]
      have hne : Fin.natAdd j (0 : Fin 1) ≠ Fin.castAdd 1 i := by
        intro e
        have h1 := congrArg Fin.val e
        have h2 := i.isLt
        simp at h1
        omega
      rw [if_neg hne]
      exact Y.pushedFamilies_apply_gaussVariable_eq.1 t

theorem hasLocalMonomialization_embedding_fieldRange [Desingularization.LogResolution.IsPerfectPrimeField k] (hTorELU : TorusInvariantIsGaussExtension k Ω) (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) (Y : PushedValuationWithFamilies X)
    (hS : StabilizingChartTheoremCorankSucc.IsInductionLevel κg K₀ T a)
    (hT' : ∀ i : Fin j, ∃ (t : Fin n) (l : Fin N), (∀ f ∈ (baseEmbedding Y).fieldRange, (Y.FF₁ t).g f = f) ∧
      ∀ i', (Y.FF₁ t).g (pushedCoords Y i') = if i' = Fin.castAdd 1 i then pushedCoords Y i' * (1 + a l) else pushedCoords Y i') :
    HasLocalMonomialization Y.pushedGround (normValuation Ω) Y.Q.fieldRange := by
  have hr := adjoinTuple_embeddingCoords_eq_fieldRange Y
  have hG : IsGaussTuple (normValuation Ω) (adjoinTuple (baseEmbedding Y).fieldRange (pushedCoords Y)).val (Fin.append a Y.c) 1 := by
    rw [hr]; exact Y.gauss₁
  have htor : ∀ i, ∃ Φ : AutomorphismFamily Y.pushedGround (adjoinTuple (baseEmbedding Y).fieldRange (pushedCoords Y)) (Fin.append a Y.c),
      Φ.IsTorusAction (baseEmbedding Y).fieldRange (pushedCoords Y) i := by
    intro i
    refine Fin.addCases (fun i₁ => ?_) (fun i₁ => ?_) i
    · obtain ⟨t, l, h1, h2⟩ := hT' i₁
      refine ⟨ChartCast.FamilyFieldCast.castField hr.symm (Y.FF₁ t), Fin.castAdd X.e l, h1, fun i' => ?_⟩
      rw [Fin.append_left]; exact h2 i'
    · rw [Subsingleton.elim i₁ 0]
      obtain ⟨hτ1, l, hτ2⟩ := Y.τ_eq
      refine ⟨ChartCast.FamilyFieldCast.castField hr.symm Y.τ, l, fun f hf => ?_, fun i' => ?_⟩
      · obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hf
        exact hτ1 (inclusion (le_adjoinTuple_gaussVariable Y) x) ((le_sup_left : K₀ ≤ adjoinTuple K₀ T) x.2)
      · refine Fin.addCases (fun i₂ => ?_) (fun i₂ => ?_) i'
        · have hne : Fin.castAdd 1 i₂ ≠ Fin.natAdd j (0 : Fin 1) := by
            intro e
            have h1 := congrArg Fin.val e
            have h2 := i₂.isLt
            simp at h1
            omega
          rw [if_neg hne, embeddingCoords_castAdd]
          exact hτ1 ⟨T i₂, coord_mem_adjoinTuple_gaussVariable Y i₂⟩ (ChartCast.apply_mem_adjoinTuple K₀ T i₂)
        · rw [Subsingleton.elim i₂ 0, if_pos rfl, embeddingCoords_natAdd_zero]
          exact hτ2
  have hfull : IsFull (normValuation Ω) (adjoinTuple (baseEmbedding Y).fieldRange (pushedCoords Y)) := by rw [hr]; exact Y.full
  have := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.hasLocalMonomialization_adjoinTuple_of_torusActions hTorELU (isSmallFiniteTypeOverGround_baseEmbedding hw Y hS.1) (algebraicIndependent_embeddingCoords Y hS.2.1) hG htor
    (hasLocalMonomializationAtThick_baseEmbedding Y hS.1.mem_of_mem_ground hS.2.2.1) hfull
  rwa [hr] at this

end
end BaseEmbedding

open Desingularization.LogResolution.PushedBall.PushedRefinement.BaseEmbedding in
theorem existsPushedBaseCoordinates_of_torusInvariant {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (hTorELU : TorusInvariantIsGaussExtension k Ω) : ExistsPushedBaseCoordinates k Ω := by
  intro κg _ _ _ hB K₀ j T N a n St hS p nA ℓA X Y
  have hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1 := fun c hc => by
    have h2 : ‖algebraMap k Ω c‖₊ = 1 := StabilizingChartTheoremCorankSucc.AdjoinedVariable.normValuation_algebraMap_eq_one_of_isLargeHahnField hB c hc
    exact congrArg (fun x : ℝ≥0 => (x : ℝ)) h2
  have hT' : ∀ i : Fin j, ∃ (t : Fin n) (l : Fin N), (∀ f ∈ (baseEmbedding Y).fieldRange, (Y.FF₁ t).g f = f) ∧
      ∀ i', (Y.FF₁ t).g (pushedCoords Y i') = if i' = Fin.castAdd 1 i then pushedCoords Y i' * (1 + a l) else pushedCoords Y i' := fun i => by
    obtain ⟨t, ht⟩ := St.tori i
    obtain ⟨l, hl⟩ := exists_torusAction_embeddingCoords_of_isTorusAction Y hS.2.2.2.2.2.2 i t ht
    exact ⟨t, l, hl⟩
  refine ⟨le_adjoinTuple_gaussVariable Y, pushedCoords Y, fun i f hf => ?_, embeddingCoords_natAdd_zero Y, adjoinTuple_embeddingCoords_eq_fieldRange Y, isSmallFiniteTypeOverGround_baseEmbedding hw Y hS.1, algebraicIndependent_embeddingCoords Y hS.2.1,
    hasLocalMonomializationAtThick_baseEmbedding Y hS.1.mem_of_mem_ground hS.2.2.1, isValuedFunctionFieldOverGround_embedding hB Y hS.2.2.2.1.1, hasLocalMonomialization_embedding_fieldRange hTorELU hw Y hS hT', hT'⟩
  rw [embeddingCoords_castAdd]
  congr 1
  exact Subtype.ext hf.symm

end Desingularization.LogResolution.PushedBall.PushedRefinement
