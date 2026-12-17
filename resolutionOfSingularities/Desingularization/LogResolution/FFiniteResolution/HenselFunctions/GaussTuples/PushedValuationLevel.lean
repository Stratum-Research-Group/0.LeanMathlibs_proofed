import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.GaussTupleAdjoin
import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartCast Desingularization.LogResolution.PushedBall.PushedRefinement
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

set_option maxHeartbeats 1600000 in
theorem existsLevelAtPushedValuation_of_existsTransportedFormalFlow (h1 : ExistsPushedBaseCoordinates k Ω) (h2 : ExistsTorusOfPushedParameter k Ω) (h3 : ExistsTransportedFormalFlow k Ω) (hFE : FamiliesExtend k Ω)
    (hFlowExtendsToGaussExtension : FlowExtendsToGaussExtension k Ω) (hAx : FormalFlowRadiusProperties k Ω) : ExistsLevelAtPushedValuation k Ω := by
  intro κg _ _ _ hB K₀ j T N a n St hS p nA ℓA X Y lA hSg hlaw γ hγ hwit M₀ hM₀
  classical
  obtain ⟨hK₀, T₀, hT₀T, hT₀u, hadj, hEFT', hAI', hELU', hVFFQ, hELUQ, htorT⟩ := h1 κg hB St hS X Y
  choose A₁ hA₁G hA₁cap hA₁pos hA₁lt hA₁co hA₁Sg hA₁u using
    fun i => h3 κg hB X Y (St.Ax (lA i)) (St.axG _) hELUQ (hSg _) (hlaw _) γ hγ (hwit i)
  have hrb : ∀ i, 0 < (A₁ i).radius ∧ (A₁ i).radius < 1 := fun i =>
    ⟨hA₁pos i, (min_le_left _ _).trans_lt (A₁ i).cap_lt⟩
  have hEK : IsSmallFiniteTypeOverGround κg (adjoinTuple K₀ T) := hS.2.2.2.1.1
  have hEL : IsSmallFiniteTypeOverGround (Desingularization.LogResolution.PushedBall.movedGround κg Y.Q) Y.Q.fieldRange := hVFFQ.1
  have hN : 0 < N := hS.2.2.2.2.2.1
  have hN' : 0 < N + X.e := Nat.lt_add_right _ hN
  have htrM := AdjoinGaussTuple.isSmall_sup_adjoinTuple hM₀ hEK.2 hEL.2 a (Fin.append ![Y.u] (Fin.append Y.s' Y.c))
  obtain ⟨b, hb⟩ := hB.gauss _ htrM nA (fun i => (A₁ i).radius) (fun i => (hrb i).1)
  have hMle : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ≤
      (M₀ ⊔ adjoinTuple (adjoinTuple (adjoinTuple K₀ T) a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange :
        IntermediateField k Ω) := le_sup_right.trans le_sup_left
  have hac : ∀ i, Fin.append a Y.c i ∈ (M₀ ⊔ adjoinTuple (adjoinTuple (adjoinTuple K₀ T) a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔
      Y.Q.fieldRange : IntermediateField k Ω) := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact hMle (mem_adjoinTuple_of_mem _ _ (apply_mem_adjoinTuple _ a i))
    · rw [Fin.append_right]
      have := apply_mem_adjoinTuple (adjoinTuple (adjoinTuple K₀ T) a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.natAdd 1 (Fin.natAdd X.e i))
      simp only [Fin.append_right] at this
      exact hMle this
  have hbL : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val b (fun i => (A₁ i).radius) := MonomialElements.isGaussTuple_of_le le_sup_right hb
  have hbLa : IsGaussTuple (normValuation Ω) (adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)).val b (fun i => (A₁ i).radius) :=
    MonomialElements.isGaussTuple_of_le (adjoinTuple_le le_sup_right hac) hb
  have hala : adjoinTuple Y.Q.fieldRange a ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) :=
    adjoinTuple_le le_sup_left (fun i => by simpa using apply_mem_adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) (Fin.castAdd X.e i))
  obtain ⟨hE1, -⟩ := hFE _ hB Y.Q.fieldRange (N + X.e) (Fin.append a Y.c) hEL Y.gauss₁
  obtain ⟨hGacb, hext, -⟩ := hE1 nA b (fun i => (A₁ i).radius) (fun i => (hrb i).1) hbLa
  choose Ext hExt using hext
  obtain ⟨hEa, -⟩ := hFE _ hB Y.Q.fieldRange N a hEL (MonomialElements.isGaussTuple_of_append_left Y.gauss₁)
  obtain ⟨hGab, -, htorA⟩ := hEa nA b (fun i => (A₁ i).radius) (fun i => (hrb i).1) (MonomialElements.isGaussTuple_of_le hala hbLa)
  choose τB hτB using fun i => htorA i hN
  have hw := normValuation_algebraMap_eq_one hB
  have hTw := isSmallFiniteTypeOverGround_adjoinTuple_of_isGaussTuple hw nA Y.Q.fieldRange b (fun i => (A₁ i).radius) (fun i => (hrb i).1.ne') hbL hEL hELUQ
  obtain ⟨-, hcl2⟩ := hFE _ hB (adjoinTuple Y.Q.fieldRange b) N a hTw.1 hGab
  choose τB' hτB' using fun i => hcl2 X.e Y.c hGacb (τB i)
  obtain ⟨Φu, lu, hΦugrp, hΦufix, hΦuu⟩ := h2 κg hB hEK hN X Y
  choose A' hA' using fun i => hFlowExtendsToGaussExtension Y.pushedGround hB Y.Q.fieldRange (A₁ i) nA b (fun i => (A₁ i).radius)
    (fun i => ⟨(hrb i).1, (hrb i).2.le⟩) hbL
  set K₀' := (Y.Q.comp (inclusion hK₀)).fieldRange with hK₀'
  clear_value K₀'
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : Fin (j + 1 + nA) → Ω, T₁ = Fin.append T₀ b := ⟨_, rfl⟩
  have hT' : adjoinTuple K₀' T₁ = adjoinTuple Y.Q.fieldRange b := by rw [hT₁, ← adjoinTuple_adjoinTuple, hadj]
  have hT₁l : ∀ i, T₁ (Fin.castAdd nA i) = T₀ i := fun i => by rw [hT₁, Fin.append_left]
  have hT₁r : ∀ i, T₁ (Fin.natAdd (j + 1) i) = b i := fun i => by rw [hT₁, Fin.append_right]
  have hbF : ∀ i, b i ∈ adjoinTuple Y.Q.fieldRange b := fun i => apply_mem_adjoinTuple _ b i
  have hnb : ∀ i, ‖b i‖₊ = (A₁ i).radius := fun i => hb.1 i
  have hfixb : ∀ l i (f : adjoinTuple Y.Q.fieldRange b), (f : Ω) = b i → (A' l).τ f = PowerSeries.C f :=
    fun l i f hf => (hA' l).1.2.2 f ⟨i, hf.symm⟩
  have hzth : ∀ l, ‖b l‖₊ ≤ (A' l).radius := fun l => le_of_eq (by rw [(hA' l).2.1, hnb])
  have hAxF : ∀ l, ∃ Φ : AutomorphismFamily (Desingularization.LogResolution.PushedBall.movedGround κg Y.Q) (adjoinTuple Y.Q.fieldRange b) (Fin.append a Y.c),
      IsFlowFamily (A' l) (b l) ⟨0, hN'⟩ Φ ∧ Φ.HasGroupLaw := fun l =>
    exists_isFlowFamily hB hAx (A' l) ((hA' l).2.2.2.2.1 _ (hA₁G l)) (hEL.2.adjoinTuple b) (Fin.append a Y.c) ⟨0, hN'⟩ hGacb (b l) (hbF l)
      (fun f hf => hfixb l l f hf) (hzth l)
  choose axF haxF using hAxF
  obtain ⟨FFall, hF1, hF2, hF3, hFamilyAppendRight, hF5⟩ : ∃ FFall : Fin (n + 2 + nA + nA) → AutomorphismFamily (Desingularization.LogResolution.PushedBall.movedGround κg Y.Q) (adjoinTuple Y.Q.fieldRange b) (Fin.append a Y.c),
      (∀ t, FFall (Fin.castAdd nA (Fin.castAdd nA (Fin.castAdd 2 t))) = Ext (Y.FF₁ t)) ∧
      FFall (Fin.castAdd nA (Fin.castAdd nA (Fin.natAdd n 0))) = Ext Y.Θp ∧
      FFall (Fin.castAdd nA (Fin.castAdd nA (Fin.natAdd n 1))) = Ext Φu ∧
      (∀ i, FFall (Fin.castAdd nA (Fin.natAdd (n + 2) i)) = τB' i) ∧
      (∀ l, FFall (Fin.natAdd (n + 2 + nA) l) = axF l) :=
    ⟨Fin.append (Fin.append (Fin.append (fun t => Ext (Y.FF₁ t)) ![Ext Y.Θp, Ext Φu]) τB') axF,
      fun t => by simp, by simp, by simp, fun i => by simp, fun l => by simp⟩
  have hLhens : ∀ f ∈ Y.Q.fieldRange, f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver (Desingularization.LogResolution.PushedBall.movedGround κg Y.Q) (normValuation Ω) (adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) := fun f hf =>
    Desingularization.LogResolution.PushedBall.mem_henselizationOver (mem_adjoinTuple_of_mem _ _ hf)
  have hExtL : ∀ Φ, ∀ f ∈ Y.Q.fieldRange, (Ext Φ).g f = Φ.g f := fun Φ f hf => (hExt Φ).1 f (hLhens f hf)
  have hτBag : ∀ i, ∀ f ∈ adjoinTuple Y.Q.fieldRange b, (τB' i).g f = (τB i).g f := fun i f hf =>
    (hτB' i).1 f (Desingularization.LogResolution.PushedBall.mem_henselizationOver (mem_adjoinTuple_of_mem _ a hf))
  have hgrp : ∀ t, (FFall t).HasGroupLaw := by
    intro t
    refine Fin.addCases (fun t => ?_) (fun l => ?_) t
    · refine Fin.addCases (fun t => ?_) (fun i => ?_) t
      · refine Fin.addCases (fun t => ?_) (fun i => ?_) t
        · rw [hF1]; exact (hExt _).2.2.1 (Y.grp.1 t)
        · rcases StabilizingChartTheoremCorankSucc.fin_two_eq_zero_or_one i with rfl | rfl
          · rw [hF2]; exact (hExt _).2.2.1 Y.grp.2.1
          · rw [hF3]; exact (hExt _).2.2.1 hΦugrp
      · rw [hFamilyAppendRight]; exact (hτB' i).2.1 (hτB i).2
    · rw [hF5]; exact (haxF l).2
  have hne : ∀ i : Fin j, Fin.castAdd 1 i ≠ Fin.natAdd j (0 : Fin 1) := fun i h => by
    have := congrArg Fin.val h; simp at this; omega
  have hQL : ∀ f : adjoinTuple (adjoinTuple K₀ T) ![Y.u], Y.Q f ∈ Y.Q.fieldRange := fun f => AlgHom.mem_fieldRange.2 ⟨f, rfl⟩
  have huL : Y.u ∈ Y.Q.fieldRange := by
    have hu : Y.u ∈ adjoinTuple (adjoinTuple K₀ T) ![Y.u] := by simpa using apply_mem_adjoinTuple (adjoinTuple K₀ T) ![Y.u] 0
    have h := hQL ⟨Y.u, hu⟩
    rwa [Y.Q_u ⟨Y.u, hu⟩ rfl] at h
  have hQc : ∀ f ∈ (Y.Q.comp (inclusion (le_sup_left : adjoinTuple K₀ T ≤ adjoinTuple (adjoinTuple K₀ T) ![Y.u]))).fieldRange,
      f ∈ Y.Q.fieldRange := fun f hf => by
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 hf
    exact hQL _
  have hTMemQRange : ∀ i, T₀ (Fin.castAdd 1 i) ∈ (Y.Q.comp (inclusion
      (le_sup_left : adjoinTuple K₀ T ≤ adjoinTuple (adjoinTuple K₀ T) ![Y.u]))).fieldRange := fun i =>
    AlgHom.mem_fieldRange.2 ⟨⟨T i, StabilizingChartTheoremCorankSucc.apply_mem_adjoinTuple K₀ T i⟩,
      (hT₀T i (inclusion le_sup_left ⟨T i, StabilizingChartTheoremCorankSucc.apply_mem_adjoinTuple K₀ T i⟩) rfl).symm⟩
  have hK₀fix : ∀ f ∈ K₀', Φu.g f = f := by
    intro f hf
    rw [hK₀'] at hf
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 hf
    exact hΦufix _ (AlgHom.mem_fieldRange.2 ⟨⟨y, mem_adjoinTuple_of_mem K₀ T y.2⟩, rfl⟩)
  have htori : ∀ i, ∃ t, (FFall t).IsTorusAction K₀' T₁ i := by
    rw [hT₁]
    intro i
    refine Fin.addCases (fun i0 => ?_) (fun i0 => ?_) i
    · refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i0
      · obtain ⟨t, l, hK, hTt⟩ := htorT i1
        refine ⟨Fin.castAdd nA (Fin.castAdd nA (Fin.castAdd 2 t)), ?_⟩
        rw [hF1]
        exact isTorus_append_left _ (Y.FF₁ t).g ⟨Fin.castAdd X.e l, hK, fun i' => by rw [Fin.append_left]; exact hTt i'⟩
          (fun f hf => hExtL _ f (hadj ▸ hf)) (fun i => (hExt _).2.1 i)
      · obtain rfl : i2 = 0 := Subsingleton.elim _ _
        refine ⟨Fin.castAdd nA (Fin.castAdd nA (Fin.natAdd n 1)), ?_⟩
        rw [hF3]
        refine isTorus_append_left _ Φu.g ⟨Fin.castAdd X.e lu, hK₀fix, fun i' => ?_⟩
          (fun f hf => hExtL _ f (hadj ▸ hf)) (fun i => (hExt _).2.1 i)
        refine Fin.addCases (fun i3 => ?_) (fun i3 => ?_) i'
        · rw [if_neg (hne i3)]; exact hΦufix _ (hTMemQRange i3)
        · obtain rfl : i3 = 0 := Subsingleton.elim _ _
          rw [if_pos rfl, Fin.append_left, hT₀u]; exact hΦuu
    · obtain ⟨l, hLfix, hbsc⟩ := (hτB i0).1
      refine ⟨Fin.castAdd nA (Fin.natAdd (n + 2) i0), ?_⟩
      rw [hFamilyAppendRight]
      refine isTorus_append_right _ i0 ⟨Fin.castAdd X.e l, fun f hf => ?_, fun i' => ?_⟩
      · rw [hτBag i0 f (mem_adjoinTuple_of_mem _ b (hadj ▸ hf))]; exact hLfix f (hadj ▸ hf)
      · rw [hτBag i0 _ (apply_mem_adjoinTuple _ b i'), hbsc i', Fin.append_left]
  have hisAx : ∀ l, IsFlowFamily (A' l) (T₁ (Fin.natAdd (j + 1) l)) ⟨0, hN'⟩ (FFall (Fin.natAdd (n + 2 + nA) l)) :=
    fun l => by rw [hF5, hT₁r]; exact (haxF l).1
  have hvn : ∀ l, ‖T₁ (Fin.natAdd (j + 1) l)‖₊ = (A' l).radius := fun l => by rw [hT₁r, hnb, (hA' l).2.1]
  have hfv : ∀ l, ∀ i ∈ Set.range (Fin.natAdd (j + 1) : Fin nA → Fin (j + 1 + nA)),
      ∀ f : adjoinTuple Y.Q.fieldRange b, (f : Ω) = T₁ i → (A' l).τ f = PowerSeries.C f := by
    rintro l _ ⟨i, rfl⟩ f hf
    exact hfixb l i f (by rw [hf, hT₁r])
  have hsemi : ∀ t, ∀ i ∈ Set.range (Fin.natAdd (j + 1) : Fin nA → Fin (j + 1 + nA)), (FFall t).IsSemiInvariant (T₁ i) := by
    rintro t _ ⟨i, rfl⟩
    rw [hT₁r]
    refine Fin.addCases (fun t => ?_) (fun l => ?_) t
    · refine Fin.addCases (fun t => ?_) (fun i0 => ?_) t
      · refine Fin.addCases (fun t => ?_) (fun i1 => ?_) t
        · rw [hF1]; exact semi_of_toAlgEquiv_apply_eq_self _ ((hExt _).2.1 i)
        · rcases StabilizingChartTheoremCorankSucc.fin_two_eq_zero_or_one i1 with rfl | rfl
          · rw [hF2]; exact semi_of_toAlgEquiv_apply_eq_self _ ((hExt _).2.1 i)
          · rw [hF3]; exact semi_of_toAlgEquiv_apply_eq_self _ ((hExt _).2.1 i)
      · rw [hFamilyAppendRight]
        obtain ⟨l, -, hbsc⟩ := (hτB i0).1
        show ∃ χ ∈ adjoin k (Set.range (Fin.append a Y.c)), (τB' i0).g (b i) = b i * χ
        rw [hτBag i0 _ (apply_mem_adjoinTuple _ b i), hbsc i]
        split_ifs
        · exact ⟨1 + Fin.append a Y.c (Fin.castAdd X.e l), add_mem (one_mem _) (subset_adjoin k _ ⟨_, rfl⟩),
            by rw [Fin.append_left]⟩
        · exact ⟨1, one_mem _, (mul_one _).symm⟩
    · rw [hF5]
      refine semi_of_toAlgEquiv_apply_eq_self _ (toAlgEquiv_apply_eq_of_isFlowFamily (f := ⟨b i, hbF i⟩) (haxF l).1 ?_ (hfixb l i _ rfl))
      show b i ∈ ((A' l).Sg : Set Ω)
      rw [(hA' l).2.2.2.1]
      exact MonomialElements.le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k (Set.range b) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
  obtain ⟨St₁, em, hSFF, hSAx, hSfr, hSV⟩ := AdjoinGaussTuple.exists_flowConfiguration_of_eq_adjoinTuple hT' FFall hgrp htori A'
    (fun l => Fin.natAdd (j + 1) l) (fun l => Fin.natAdd (n + 2 + nA) l) (fun _ => (⟨0, hN'⟩ : Fin (N + X.e)))
    hisAx hvn (Set.range (Fin.natAdd (j + 1) : Fin nA → Fin (j + 1 + nA))) (fun l => ⟨l, rfl⟩) hfv hsemi
    (fun l => (hA' l).2.2.2.2.1 _ (hA₁G l))
  have hEFb : IsSmallFiniteTypeOverGround Y.pushedGround (adjoinTuple K₀' T₁) := by rw [hT']; exact hTw.1
  have hFullb : IsFull (normValuation Ω) (adjoinTuple K₀' T₁) := by rw [hT']; exact hTw.2.2 Y.full
  have huMem : Y.u ∈ adjoinTuple K₀' T₁ := by
    have := apply_mem_adjoinTuple K₀' T₁ (Fin.castAdd nA (Fin.natAdd j 0))
    rwa [hT₁l, hT₀u] at this
  have hun : ‖Y.u‖₊ = Y.ru := (MonomialElements.nnnorm_gaussVariable_and_scaledParams Y).1
  have hValuedFunctionFieldOverGround : IsValuedFunctionFieldOverGround Y.pushedGround (adjoinTuple K₀' T₁) :=
    of_mem_of_nnnorm_lt_one hB hEFb huMem (by rw [hun]; exact Y.ru_pos.ne') (by rw [hun]; exact Y.ru_lt)
  have hAIT : AlgebraicIndependent K₀' T₁ := by
    rw [hT₁]; exact AdjoinGaussTuple.algebraicIndependent_append_of_isGaussTuple hadj hAI' hbL (fun i => (hrb i).1)
  have hGa' : IsGaussTuple (normValuation Ω) (adjoinTuple K₀' T₁).val (Fin.append a Y.c) 1 := by rw [hT']; exact hGacb
  have hSH : StabilizingChartTheoremCorankSucc.IsInductionLevel Y.pushedGround K₀' T₁ (Fin.append a Y.c) :=
    ⟨hEFT', hAIT, hELU', hValuedFunctionFieldOverGround, hFullb, hN', hGa'⟩
  have hcor : corank (Desingularization.LogResolution.PushedBall.movedGround κg Y.Q) (adjoinTuple Y.Q.fieldRange b) = corank (Desingularization.LogResolution.PushedBall.movedGround κg Y.Q) Y.Q.fieldRange :=
    AdjoinGaussTuple.corank_adjoinTuple_of_isGaussTuple hB nA Y.Q.fieldRange b _ (fun i => (hrb i).1.ne') hbL hEL hELUQ
  have hcor' : corank Y.pushedGround (adjoinTuple K₀' T₁) < corank κg (adjoinTuple K₀ T) := by
    rw [hT', hcor]; exact Y.cor_lt
  refine ⟨b, fun i => (A₁ i).radius, K₀', T₁, n + 2 + nA + nA, St₁, em, hrb, hb, ⟨hK₀, hK₀'⟩,
    fun i f hf => by rw [hT₁l]; exact hT₀T i f hf, by rw [hT₁l]; exact hT₀u, hT₁r, hT', hSH, hcor',
    ⟨fun t => Fin.castAdd nA (Fin.castAdd nA (Fin.castAdd 2 t)), fun t => ⟨fun f hf => ?_, fun i => ?_⟩⟩,
    ⟨Fin.castAdd nA (Fin.castAdd nA (Fin.natAdd n 0)), fun f hf => ?_, fun i => ?_⟩,
    ⟨Fin.castAdd nA (Fin.castAdd nA (Fin.natAdd n 1)), lu, fun f hf => ?_, ?_, fun i => ?_⟩,
    fun i => ?_, fun i' => ?_, hSfr, hSV⟩
  · rw [hSFF, hF1]; exact (hExt _).1 f (Desingularization.LogResolution.PushedBall.mem_henselizationOver hf)
  · rw [hSFF, hF1]; exact (hExt _).2.1 i
  · rw [hSFF, hF2]; exact (hExt _).1 f (Desingularization.LogResolution.PushedBall.mem_henselizationOver hf)
  · rw [hSFF, hF2]; exact (hExt _).2.1 i
  · rw [hSFF, hF3, hExtL _ f (hQc f hf)]; exact hΦufix f hf
  · rw [hSFF, hF3, hExtL _ _ huL]; exact hΦuu
  · rw [hSFF, hF3]; exact (hExt _).2.1 i
  · obtain ⟨l, hLfix, hbsc⟩ := (hτB i).1
    refine ⟨Fin.castAdd nA (Fin.natAdd (n + 2) i), l, fun f hf => ?_, ?_, fun i' hi' => ?_⟩
    · rw [hSFF, hFamilyAppendRight, hτBag i f (mem_adjoinTuple_of_mem _ b hf)]; exact hLfix f hf
    · rw [hSFF, hFamilyAppendRight, hτBag i _ (apply_mem_adjoinTuple _ b i), hbsc i, if_pos rfl]
    · rw [hSFF, hFamilyAppendRight, hτBag i _ (apply_mem_adjoinTuple _ b i'), hbsc i', if_neg hi']
  · obtain ⟨hv, hcap, hth, hSg', hco, hτ⟩ := hSAx i'
    refine ⟨hv, by rw [hcap, (hA' _).1.1, hA₁cap], ?_, ?_, fun f₀ f g f' e hf hg hf' => ?_, ?_, fun f' hf' => ?_⟩
    · show (A₁ (em i')).radius = _
      rw [hth, (hA' _).2.1]
    · rw [hth, (hA' _).2.1]; exact hA₁lt _
    · have e1 := hco e (inclusion le_sup_left (⟨Y.Q f, hQL f⟩ : Y.Q.fieldRange)) f'
        (by rw [coe_inclusion]; exact hf'.symm)
      rw [e1, (hA' _).1.2.1]
      exact hA₁co _ f₀ f g _ e hf hg rfl
    · rw [hSg', (hA' _).2.2.2.1]
      exact AdjoinGaussTuple.centerSubalgebra_sup_adjoin_range_eq _ Y.u b _ (hA₁Sg _)
    · have key : ∃ f₁ : adjoinTuple Y.Q.fieldRange b, (f₁ : Ω) = f' ∧ (A' (em i')).τ f₁ = PowerSeries.C f₁ := by
        rcases hf' with hu | hb'
        · refine ⟨inclusion le_sup_left (⟨Y.u, huL⟩ : Y.Q.fieldRange), by rw [coe_inclusion]; exact hu.symm, ?_⟩
          exact StabilizingChartTheoremCorankSucc.expansion_inclusion_eq_C_of_isExtensionTo (hA' _).1 _ (hA₁u _ _ rfl)
        · exact ⟨⟨f', hT' ▸ f'.2⟩, rfl, (hA' _).1.2.2 _ hb'⟩
      obtain ⟨f₁, hf₁, hτ₁⟩ := key
      exact hτ f₁ f' hf₁ hτ₁

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
