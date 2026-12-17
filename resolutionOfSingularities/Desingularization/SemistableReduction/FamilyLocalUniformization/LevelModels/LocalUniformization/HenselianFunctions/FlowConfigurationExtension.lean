import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.CoordinateRingCast
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.adjoinParams_le_adjoinParams_append (K₀ : IntermediateField k Ω) {j m : ℕ} (T : Fin j → Ω) (u : Fin m → Ω) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T u) :=
  le_sup_left.trans (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.adjoinParams_adjoinParams K₀ T u).le

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.mem_adjoinParams (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) (i : Fin j) : T i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T :=
  (le_sup_right : adjoin k (Set.range T) ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.exists_flowConfiguration_adjoin_singleton {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (St : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowConfiguration K₀ j T N a n) (u₀ : Ω) (FF' : Fin (n + 2) → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) a)
    (Ax'' : Fin St.m → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])))
    (grp : ∀ t, (FF' t).HasGroupLaw) (tori : ∀ i, ∃ t, (FF' t).IsTorusAction K₀ (Fin.append T ![u₀]) i)
    (isAx : ∀ l, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsFlowFamily (Ax'' l) (Fin.append T ![u₀] (Fin.castAdd 1 (St.var l))) (St.par l)
      (FF' (Fin.castAdd 2 (St.fam l))))
    (var_norm : ∀ l, ‖Fin.append T ![u₀] (Fin.castAdd 1 (St.var l))‖₊ = (Ax'' l).radius)
    (fix_vars : ∀ l, ∀ i ∈ Fin.castAdd 1 '' St.V ∪ {Fin.natAdd j 0}, ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀]),
      (f : Ω) = Fin.append T ![u₀] i → (Ax'' l).τ f = PowerSeries.C f)
    (semi : ∀ t, ∀ i ∈ Fin.castAdd 1 '' St.V ∪ {Fin.natAdd j 0}, (FF' t).IsSemiInvariant (Fin.append T ![u₀] i))
    (frozen_tight : ∀ l, St.markedTight l → (Ax'' l).IsTightAt (Ax'' l).radius) :
    ∃ (St' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowConfiguration K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2)) (ι : Fin St.m → Fin St'.m),
      St'.family = FF' ∧ (∀ l, St'.Ax (ι l) = Ax'' l ∧ St'.var (ι l) = Fin.castAdd 1 (St.var l) ∧
        (St'.markedTight (ι l) ↔ St.markedTight l)) ∧ St'.V = Fin.castAdd 1 '' St.V ∪ {Fin.natAdd j 0} :=
  ⟨{ family := FF'
     grp := grp
     tori := tori
     m := St.m
     Ax := Ax''
     var := fun l => Fin.castAdd 1 (St.var l)
     fam := fun l => Fin.castAdd 2 (St.fam l)
     par := St.par
     isAx := isAx
     var_norm := var_norm
     V := Fin.castAdd 1 '' St.V ∪ {Fin.natAdd j 0}
     var_mem := fun l => Set.mem_union_left _ ⟨St.var l, St.var_mem l, rfl⟩
     toPowerSeries_adjoinedVar_eq_C := fix_vars
     semi := semi
     markedTight := St.markedTight
     isTightAt_radius_of_markedTight := frozen_tight }, id, rfl, fun _ => ⟨rfl, rfl, Iff.rfl⟩, rfl⟩

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.fin_two_eq_zero_or_one : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.exists_flowConfiguration_extension_of_isGaussTuple (hFamExt : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FamiliesExtendToGaussExtensions k Ω) (hAxisExt : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowExtendsToGaussExtension k Ω) (hAxisFacts : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlowRadiusProperties k Ω)
    [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω)
    {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (St : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowConfiguration K₀ j T N a n) (hN : 0 < N) (ha : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T).val a 1)
    (hE : Algebra.EssFiniteType k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T)) {u₀ : Ω} {r₀ : ℝ≥0} (hr0 : 0 < r₀) (hr1 : r₀ < 1)
    (hGu : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a).val ![u₀] ![r₀])
    (Φ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![u₀]) a) (hΦgrp : Φ.HasGroupLaw) (hΦu : Φ.g u₀ = u₀) (hΦT : ∀ i, Φ.g (T i) = T i) :
    ∃ (St' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowConfiguration K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2)) (ι : Fin St.m → Fin St'.m),
      St'.family (Fin.natAdd n 0) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.adjoinParams_adjoinParams K₀ T ![u₀]) Φ ∧
      (∀ t, (∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T, (St'.family (Fin.castAdd 2 t)).g f = (St.family t).g f) ∧
        (St'.family (Fin.castAdd 2 t)).g u₀ = u₀) ∧
      (∀ l, St'.var (ι l) = Fin.castAdd 1 (St.var l) ∧ (St'.markedTight (ι l) ↔ St.markedTight l) ∧
        (St.Ax l).IsExtendedBy (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.adjoinParams_le_adjoinParams_append K₀ T ![u₀]) (Set.range ![u₀]) (St'.Ax (ι l)) ∧
        (St'.Ax (ι l)).radius = (St.Ax l).radius ∧
        ((St'.Ax (ι l)).Sg : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) ((St.Ax l).Sg ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range ![u₀]))) ∧
      (∀ i ∈ St'.V, (∃ i₀ ∈ St.V, i = Fin.castAdd 1 i₀) ∨ i = Fin.natAdd j 0) ∧
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])).val a 1 := by
  classical
  have heq : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![u₀] = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀]) := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.adjoinParams_adjoinParams K₀ T ![u₀]
  have hLa : (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a := le_sup_left
  have hGuL : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T).val ![u₀] ![r₀] := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isGaussTuple_of_le hLa hGu
  obtain ⟨hext, -⟩ := hFamExt hB (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) N a hE ha
  obtain ⟨haL', hΦext, htori⟩ := hext 1 ![u₀] ![r₀] (fun i => by fin_cases i; simpa using hr0) hGu
  choose FFx hFFx using fun t => hΦext (St.family t)
  obtain ⟨τ, hτ, hτgrp⟩ := htori 0 hN
  have hr : ∀ i, 0 < (![r₀] : Fin 1 → ℝ≥0) i ∧ (![r₀] : Fin 1 → ℝ≥0) i ≤ 1 := fun i => by
    fin_cases i; exact ⟨hr0, hr1.le⟩
  choose Ax' hAx' using fun l => hAxisExt hB (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) (St.Ax l) 1 ![u₀] ![r₀] hr hGuL
  have hTL : ∀ i, T i ∈ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.mem_adjoinParams K₀ T
  have hK₀L : K₀ ≤ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) := le_sup_left
  have hagree : ∀ t, ∀ f ∈ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T), (FFx t).g f = (St.family t).g f := fun t f hf =>
    (hFFx t).1 f (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.mem_henselization_of_mem (hLa hf))
  have hfixu : ∀ t, (FFx t).g u₀ = u₀ := fun t => by simpa using (hFFx t).2.1 0
  obtain ⟨lτ, hKτ, hτu⟩ := hτ
  have hτu0 : τ.g u₀ = u₀ * (1 + a lτ) := by simpa using hτu 0
  obtain ⟨FF', hFFRestrict, hFF_Φ, hFF_τ⟩ : ∃ FF' : Fin (n + 2) → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) a,
      (∀ t, FF' (Fin.castAdd 2 t) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast heq (FFx t)) ∧ FF' (Fin.natAdd n 0) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast heq Φ ∧
        FF' (Fin.natAdd n 1) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast heq τ :=
    ⟨Fin.addCases (fun t => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast heq (FFx t)) (fun i => ![Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast heq Φ, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast heq τ] i),
      fun t => by simp, by simp, by simp⟩
  have hnorm : ∀ l, ‖T (St.var l)‖ < 1 := fun l => by
    have h1 := St.var_norm l
    have h2 : (St.Ax l).radius ≤ (St.Ax l).cap := min_le_left _ _
    have h3 := (St.Ax l).cap_lt
    have : ‖T (St.var l)‖₊ < 1 := h1 ▸ lt_of_le_of_lt h2 h3
    exact_mod_cast this
  have hne : ∀ i : Fin j, Fin.natAdd j (0 : Fin 1) ≠ Fin.castAdd 1 i := fun i h => by
    have := congrArg Fin.val h; simp at this; omega
  obtain ⟨Ax'', hAx''⟩ : ∃ Ax'' : Fin St.m → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])),
      ∀ l, Ax'' l = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast heq (Ax' l) := ⟨_, fun _ => rfl⟩
  have hgrp : ∀ t, (FF' t).HasGroupLaw := by
    intro t
    refine Fin.addCases (fun t => ?_) (fun i => ?_) t
    · rw [hFFRestrict]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast_hasGroupLaw _ _ ((hFFx t).2.2.1 (St.grp t))
    · rcases (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.fin_two_eq_zero_or_one i) with rfl | rfl
      · rw [hFF_Φ]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast_hasGroupLaw _ _ hΦgrp
      · rw [hFF_τ]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast_hasGroupLaw _ _ hτgrp
  have htori : ∀ i, ∃ t, (FF' t).IsTorusAction K₀ (Fin.append T ![u₀]) i := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain ⟨t, l, hK₀, hT⟩ := St.tori i
      refine ⟨Fin.castAdd 2 t, l, fun f hf => ?_, fun i' => ?_⟩
      · rw [hFFRestrict, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast_aut, hagree t f (hK₀L hf)]; exact hK₀ f hf
      · rw [hFFRestrict, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast_aut]
        refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i'
        · rw [Fin.append_left, hagree t _ (hTL i'), hT i']
          simp only [Fin.castAdd_inj]
        · obtain rfl : i' = 0 := Subsingleton.elim _ _
          simp only [Fin.append_right]
          rw [if_neg (hne i)]
          simpa using hfixu t
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      refine ⟨Fin.natAdd n 1, lτ, fun f hf => ?_, fun i' => ?_⟩
      · rw [hFF_τ, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast_aut]; exact hKτ f (hK₀L hf)
      · rw [hFF_τ, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast_aut]
        refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i'
        · rw [Fin.append_left, hKτ _ (hTL i'), if_neg (hne i').symm]
        · obtain rfl : i' = 0 := Subsingleton.elim _ _
          simp only [Fin.append_right]
          simpa using hτu0
  have hisAx : ∀ l, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsFlowFamily (Ax'' l) (Fin.append T ![u₀] (Fin.castAdd 1 (St.var l))) (St.par l)
      (FF' (Fin.castAdd 2 (St.fam l))) := by
    intro l
    rw [Fin.append_left, hFFRestrict, hAx'', Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.isFlowFamily_axisCast_iff]
    exact (hAx' l).2.2.2.2.2 N a (T (St.var l)) (St.par l) (St.family (St.fam l)) (FFx (St.fam l)) haL'
      (St.isAx l) ⟨⟨_, hTL _⟩, rfl⟩ (hnorm l) (hFFx _).1 (hFFx _).2.1
  have hvn : ∀ l, ‖Fin.append T ![u₀] (Fin.castAdd 1 (St.var l))‖₊ = (Ax'' l).radius := by
    intro l
    rw [Fin.append_left, hAx'', Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_radius, (hAx' l).2.1]
    exact St.var_norm l
  have hfix : ∀ l, ∀ i ∈ Fin.castAdd 1 '' St.V ∪ {Fin.natAdd j 0}, ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀]),
      (f : Ω) = Fin.append T ![u₀] i → (Ax'' l).τ f = PowerSeries.C f := by
    intro l i hi f hf
    rw [hAx'']
    rcases hi with ⟨i₀, hi₀, rfl⟩ | hi
    · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_toPowerSeries_eq_C_iff heq (Ax' l) (inclusion le_sup_left ⟨T i₀, hTL i₀⟩) f (by simp [hf])]
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.toPowerSeries_inclusion_eq_C_of_isExtendedBy (hAx' l).1 ⟨T i₀, hTL i₀⟩ (St.toPowerSeries_adjoinedVar_eq_C l i₀ hi₀ _ rfl)
    · rw [Set.mem_singleton_iff] at hi
      subst hi
      have hu : u₀ ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![u₀] :=
        (le_sup_right : adjoin k (Set.range ![u₀]) ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![u₀])
          (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_toPowerSeries_eq_C_iff heq (Ax' l) ⟨u₀, hu⟩ f (by simp [hf])]
      exact (hAx' l).1.2.2 ⟨u₀, hu⟩ ⟨0, rfl⟩
  have hsemi : ∀ t, ∀ i ∈ Fin.castAdd 1 '' St.V ∪ {Fin.natAdd j 0},
      (FF' t).IsSemiInvariant (Fin.append T ![u₀] i) := by
    intro t i hi
    have hone : (1 : Ω) ∈ adjoin k (Set.range a) := IntermediateField.one_mem _
    refine Fin.addCases (fun t => ?_) (fun t => ?_) t
    · rw [hFFRestrict]
      rcases hi with ⟨i₀, hi₀, rfl⟩ | hi
      · obtain ⟨χ, hχ, h⟩ := St.semi t i₀ hi₀
        exact ⟨χ, hχ, by rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast_aut, Fin.append_left, hagree t _ (hTL i₀)]; exact h⟩
      · rw [Set.mem_singleton_iff] at hi; subst hi
        exact ⟨1, hone, by simpa using hfixu t⟩
    · rcases (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.fin_two_eq_zero_or_one t) with rfl | rfl
      · rw [hFF_Φ]
        rcases hi with ⟨i₀, hi₀, rfl⟩ | hi
        · exact ⟨1, hone, by simpa using hΦT i₀⟩
        · rw [Set.mem_singleton_iff] at hi; subst hi
          exact ⟨1, hone, by simpa using hΦu⟩
      · rw [hFF_τ]
        rcases hi with ⟨i₀, hi₀, rfl⟩ | hi
        · exact ⟨1, hone, by simpa using hKτ _ (hTL i₀)⟩
        · rw [Set.mem_singleton_iff] at hi; subst hi
          refine ⟨1 + a lτ, IntermediateField.add_mem _ hone
            (IntermediateField.subset_adjoin k _ ⟨lτ, rfl⟩), ?_⟩
          simpa using hτu0
  have hfrz : ∀ l, St.markedTight l → (Ax'' l).IsTightAt (Ax'' l).radius := by
    intro l h
    rw [hAx'', Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.isTightAt_axisCast_iff, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_radius, (hAx' l).2.1]
    exact ((hAx' l).2.2.2.2.1 _ (hAxisFacts hB (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) (St.Ax l)).1).2 (St.isTightAt_radius_of_markedTight l h)
  obtain ⟨St', ι, hSFF, hSAx, hSV⟩ :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.exists_flowConfiguration_adjoin_singleton St u₀ FF' Ax'' hgrp htori hisAx hvn hfix hsemi hfrz
  refine ⟨St', ι, by rw [hSFF, hFF_Φ], fun t => ⟨fun f hf => ?_, ?_⟩, fun l => ?_, ?_, heq ▸ haL'⟩
  · rw [hSFF, hFFRestrict, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast_aut]; exact hagree t f hf
  · rw [hSFF, hFFRestrict, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast_aut]; exact hfixu t
  · obtain ⟨h1, h2, h3⟩ := hSAx l
    refine ⟨h2, h3, ?_, ?_, ?_⟩
    · rw [h1, hAx'']; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.isExtendedBy_axisCast_iff (St.Ax l) heq le_sup_left _ _ _).2 (hAx' l).1
    · rw [h1, hAx'', Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_radius, (hAx' l).2.1]
    · rw [h1, hAx'', Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_axisRing]; exact (hAx' l).2.2.2.1
  · rw [hSV]
    rintro i (⟨i₀, hi₀, rfl⟩ | hi)
    · exact Or.inl ⟨i₀, hi₀, rfl⟩
    · exact Or.inr hi

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
