import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.StabilizingChartAppendGaussVariable
import Desingularization.LogResolution.StableChartRefinement.InductionLevelAppend
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.TorusActionMonomialization
import Desingularization.LogResolution.StableChartRefinement.TranslationSeries
import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraSupAdjoin
import Desingularization.LogResolution.StableChartRefinement.FamilyTransportAlongEq
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
import Desingularization.LogResolution.StableChartRefinement.FormalFlow
import Desingularization.LogResolution.HahnFieldEmbeddings.AdditivePointMap
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleAppend
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
import Desingularization.LogResolution.StableChartRefinement.GroundFieldCorank
import Desingularization.LogResolution.ValuationCharts.LogValues
import Desingularization.LogResolution.StableChartRefinement.ChartTower
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilizingChart
open Desingularization.LogResolution.PushedBall.StabilizingChartTheoremCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

def refl (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) : AutomorphismFamily κg K a where
  g := AlgEquiv.refl
  iso := fun _ => rfl
  apply_param_eq := fun _ => rfl
  hens_eq := by rw [AlgEquiv.coe_refl, Set.image_id]
  linked := ⟨0, zero_lt_one, fun c _ => by simp⟩

@[simp] theorem refl_toAlgEquiv_apply (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) (z : Ω) : (refl (κg := κg) K a).g z = z := rfl

theorem refl_hasGroupLaw (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) : (refl (κg := κg) K a).HasGroupLaw := by
  refine ⟨0, fun i => by simp, fun a' a'' _ Q₁ Q₂ Q₃ h₁ h₂ h₃ => ⟨0, zero_lt_one, fun f => ?_⟩⟩
  obtain ⟨j₁, -, hj₁, -, e₁⟩ := h₁
  obtain ⟨j₂, -, hj₂, -, e₂⟩ := h₂
  obtain ⟨j₃, -, hj₃, -, e₃⟩ := h₃
  have q₁ : Q₁ f = K.val f := by rw [e₁ f, if_pos rfl, refl_toAlgEquiv_apply]; exact hj₁ f
  have q₂ : Q₂ f = K.val f := by rw [e₂ f, if_pos rfl, refl_toAlgEquiv_apply, hj₂ f, q₁]
  have q₃ : Q₃ f = K.val f := by rw [e₃ f, if_pos rfl, refl_toAlgEquiv_apply]; exact hj₃ f
  rw [q₂, q₃, sub_self, norm_zero, zero_mul]

set_option maxHeartbeats 1600000 in
theorem exists_flowConfiguration_append_of_automorphismFamily (hFamExt : FamiliesExtend k Ω) (hAxisExt : FlowExtendsToGaussExtension k Ω) (hAxisFacts : FormalFlowRadiusProperties k Ω)
    [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω)
    {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (St : FlowConfiguration κg K₀ j T N a n) (hN : 0 < N) (ha : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1)
    (hE : IsSmallFiniteTypeOverGround κg (adjoinTuple K₀ T)) {u₀ : Ω} {r₀ : ℝ≥0} (hr0 : 0 < r₀) (hr1 : r₀ < 1)
    (hGu : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) a).val ![u₀] ![r₀])
    (Φ : AutomorphismFamily κg (adjoinTuple (adjoinTuple K₀ T) ![u₀]) a) (hΦgrp : Φ.HasGroupLaw) (hΦu : Φ.g u₀ = u₀) (hΦT : ∀ i, Φ.g (T i) = T i) :
    ∃ (St' : FlowConfiguration κg K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2)) (ι : Fin St.m → Fin St'.m),
      St'.family (Fin.natAdd n 0) = familyOfEq (adjoinTuple_adjoinTuple_eq_append K₀ T ![u₀]) Φ ∧
      (∀ t, (∀ f ∈ adjoinTuple K₀ T, (St'.family (Fin.castAdd 2 t)).g f = (St.family t).g f) ∧
        (St'.family (Fin.castAdd 2 t)).g u₀ = u₀) ∧
      (∀ l, St'.var (ι l) = Fin.castAdd 1 (St.var l) ∧ (St'.rigid (ι l) ↔ St.rigid l) ∧
        (St.Ax l).IsExtensionTo (adjoinTuple_le_adjoinTuple_append K₀ T ![u₀]) (Set.range ![u₀]) (St'.Ax (ι l)) ∧
        (St'.Ax (ι l)).radius = (St.Ax l).radius ∧
        ((St'.Ax (ι l)).Sg : Set Ω) = centerSubalgebra (normValuation Ω) ((St.Ax l).Sg ⊔ Algebra.adjoin k (Set.range ![u₀]))) ∧
      (∀ i ∈ St'.V, (∃ i₀ ∈ St.V, i = Fin.castAdd 1 i₀) ∨ i = Fin.natAdd j 0) ∧
      IsGaussTuple (normValuation Ω) (adjoinTuple K₀ (Fin.append T ![u₀])).val a 1 ∧ St'.V = Fin.castAdd 1 '' St.V ∪ {Fin.natAdd j 0} := by
  classical
  have heq : adjoinTuple (adjoinTuple K₀ T) ![u₀] = adjoinTuple K₀ (Fin.append T ![u₀]) := adjoinTuple_adjoinTuple_eq_append K₀ T ![u₀]
  have hLa : (adjoinTuple K₀ T) ≤ adjoinTuple (adjoinTuple K₀ T) a := le_sup_left
  have hGuL : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val ![u₀] ![r₀] := isGaussTuple_of_le hLa hGu
  obtain ⟨hext, -⟩ := hFamExt κg hB (adjoinTuple K₀ T) N a hE ha
  obtain ⟨haL', hΦext, htori⟩ := hext 1 ![u₀] ![r₀] (fun i => by fin_cases i; simpa using hr0) hGu
  choose FFx hFFx using fun t => hΦext (St.family t)
  obtain ⟨τ, hτ, hτgrp⟩ := htori 0 hN
  have hr : ∀ i, 0 < (![r₀] : Fin 1 → ℝ≥0) i ∧ (![r₀] : Fin 1 → ℝ≥0) i ≤ 1 := fun i => by
    fin_cases i; exact ⟨hr0, hr1.le⟩
  choose Ax' hAx' using fun l => hAxisExt κg hB (adjoinTuple K₀ T) (St.Ax l) 1 ![u₀] ![r₀] hr hGuL
  have hTL : ∀ i, T i ∈ (adjoinTuple K₀ T) := apply_mem_adjoinTuple K₀ T
  have hK₀L : K₀ ≤ (adjoinTuple K₀ T) := le_sup_left
  have hagree : ∀ t, ∀ f ∈ (adjoinTuple K₀ T), (FFx t).g f = (St.family t).g f := fun t f hf =>
    (hFFx t).1 f (mem_henselizationOver_of_mem (hLa hf))
  have hfixu : ∀ t, (FFx t).g u₀ = u₀ := fun t => by simpa using (hFFx t).2.1 0
  obtain ⟨lτ, hKτ, hτu⟩ := hτ
  have hτu0 : τ.g u₀ = u₀ * (1 + a lτ) := by simpa using hτu 0
  obtain ⟨FF', hFFExtends, hFF_Φ, hFF_τ⟩ : ∃ FF' : Fin (n + 2) → AutomorphismFamily κg (adjoinTuple K₀ (Fin.append T ![u₀])) a,
      (∀ t, FF' (Fin.castAdd 2 t) = familyOfEq heq (FFx t)) ∧ FF' (Fin.natAdd n 0) = familyOfEq heq Φ ∧
        FF' (Fin.natAdd n 1) = familyOfEq heq τ :=
    ⟨Fin.addCases (fun t => familyOfEq heq (FFx t)) (fun i => ![familyOfEq heq Φ, familyOfEq heq τ] i),
      fun t => by simp, by simp, by simp⟩
  have hnorm : ∀ l, ‖T (St.var l)‖ < 1 := fun l => by
    have h1 := St.var_norm l
    have h2 : (St.Ax l).radius ≤ (St.Ax l).cap := min_le_left _ _
    have h3 := (St.Ax l).cap_lt
    have : ‖T (St.var l)‖₊ < 1 := h1 ▸ lt_of_le_of_lt h2 h3
    exact_mod_cast this
  have hne : ∀ i : Fin j, Fin.natAdd j (0 : Fin 1) ≠ Fin.castAdd 1 i := fun i h => by
    have := congrArg Fin.val h; simp at this; omega
  obtain ⟨Ax'', hAx''⟩ : ∃ Ax'' : Fin St.m → FormalFlow (adjoinTuple K₀ (Fin.append T ![u₀])),
      ∀ l, Ax'' l = axisOfEq heq (Ax' l) := ⟨_, fun _ => rfl⟩
  have hgrp : ∀ t, (FF' t).HasGroupLaw := by
    intro t
    refine Fin.addCases (fun t => ?_) (fun i => ?_) t
    · rw [hFFExtends]; exact hasGroupLaw_familyOfEq _ _ ((hFFx t).2.2.1 (St.grp t))
    · rcases (fin_two_eq_zero_or_one i) with rfl | rfl
      · rw [hFF_Φ]; exact hasGroupLaw_familyOfEq _ _ hΦgrp
      · rw [hFF_τ]; exact hasGroupLaw_familyOfEq _ _ hτgrp
  have htori : ∀ i, ∃ t, (FF' t).IsTorusAction K₀ (Fin.append T ![u₀]) i := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain ⟨t, l, hK₀, hT⟩ := St.tori i
      refine ⟨Fin.castAdd 2 t, l, fun f hf => ?_, fun i' => ?_⟩
      · rw [hFFExtends, familyOfEq_toAlgEquiv, hagree t f (hK₀L hf)]; exact hK₀ f hf
      · rw [hFFExtends, familyOfEq_toAlgEquiv]
        refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i'
        · rw [Fin.append_left, hagree t _ (hTL i'), hT i']
          simp only [Fin.castAdd_inj]
        · obtain rfl : i' = 0 := Subsingleton.elim _ _
          simp only [Fin.append_right]
          rw [if_neg (hne i)]
          simpa using hfixu t
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      refine ⟨Fin.natAdd n 1, lτ, fun f hf => ?_, fun i' => ?_⟩
      · rw [hFF_τ, familyOfEq_toAlgEquiv]; exact hKτ f (hK₀L hf)
      · rw [hFF_τ, familyOfEq_toAlgEquiv]
        refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i'
        · rw [Fin.append_left, hKτ _ (hTL i'), if_neg (hne i').symm]
        · obtain rfl : i' = 0 := Subsingleton.elim _ _
          simp only [Fin.append_right]
          simpa using hτu0
  have hisAx : ∀ l, IsFlowFamily (Ax'' l) (Fin.append T ![u₀] (Fin.castAdd 1 (St.var l))) (St.par l)
      (FF' (Fin.castAdd 2 (St.fam l))) := by
    intro l
    rw [Fin.append_left, hFFExtends, hAx'', isFlowFamily_axisOfEq_familyOfEq_iff]
    exact (hAx' l).2.2.2.2.2.2 N a (T (St.var l)) (St.par l) (St.family (St.fam l)) (FFx (St.fam l)) haL' (St.isAx l)
      ⟨⟨_, hTL _⟩, rfl⟩ (hnorm l) (hFFx _).1 (hFFx _).2.1
  have hvn : ∀ l, ‖Fin.append T ![u₀] (Fin.castAdd 1 (St.var l))‖₊ = (Ax'' l).radius := by
    intro l
    rw [Fin.append_left, hAx'', radius_axisOfEq, (hAx' l).2.1]
    exact St.var_norm l
  have hfix : ∀ l, ∀ i ∈ Fin.castAdd 1 '' St.V ∪ {Fin.natAdd j 0}, ∀ f : adjoinTuple K₀ (Fin.append T ![u₀]),
      (f : Ω) = Fin.append T ![u₀] i → (Ax'' l).τ f = PowerSeries.C f := by
    intro l i hi f hf
    rw [hAx'']
    rcases hi with ⟨i₀, hi₀, rfl⟩ | hi
    · rw [expansion_axisOfEq_eq_C_iff heq (Ax' l) (inclusion le_sup_left ⟨T i₀, hTL i₀⟩) f (by simp [hf])]
      exact expansion_inclusion_eq_C_of_isExtensionTo (hAx' l).1 ⟨T i₀, hTL i₀⟩ (St.expansion_adjoinedVar_eq_C l i₀ hi₀ _ rfl)
    · rw [Set.mem_singleton_iff] at hi
      subst hi
      have hu : u₀ ∈ adjoinTuple (adjoinTuple K₀ T) ![u₀] :=
        (le_sup_right : adjoin k (Set.range ![u₀]) ≤ adjoinTuple (adjoinTuple K₀ T) ![u₀])
          (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)
      rw [expansion_axisOfEq_eq_C_iff heq (Ax' l) ⟨u₀, hu⟩ f (by simp [hf])]
      exact (hAx' l).1.2.2 ⟨u₀, hu⟩ ⟨0, rfl⟩
  have hsemi : ∀ t, ∀ i ∈ Fin.castAdd 1 '' St.V ∪ {Fin.natAdd j 0}, (FF' t).IsSemiInvariant (Fin.append T ![u₀] i) := by
    intro t i hi
    have hone : (1 : Ω) ∈ adjoin k (Set.range a) := IntermediateField.one_mem _
    refine Fin.addCases (fun t => ?_) (fun t => ?_) t
    · rw [hFFExtends]
      rcases hi with ⟨i₀, hi₀, rfl⟩ | hi
      · obtain ⟨χ, hχ, h⟩ := St.semi t i₀ hi₀
        exact ⟨χ, hχ, by rw [familyOfEq_toAlgEquiv, Fin.append_left, hagree t _ (hTL i₀)]; exact h⟩
      · rw [Set.mem_singleton_iff] at hi; subst hi
        exact ⟨1, hone, by simpa using hfixu t⟩
    · rcases (fin_two_eq_zero_or_one t) with rfl | rfl
      · rw [hFF_Φ]
        rcases hi with ⟨i₀, hi₀, rfl⟩ | hi
        · exact ⟨1, hone, by simpa using hΦT i₀⟩
        · rw [Set.mem_singleton_iff] at hi; subst hi
          exact ⟨1, hone, by simpa using hΦu⟩
      · rw [hFF_τ]
        rcases hi with ⟨i₀, hi₀, rfl⟩ | hi
        · exact ⟨1, hone, by simpa using hKτ _ (hTL i₀)⟩
        · rw [Set.mem_singleton_iff] at hi; subst hi
          refine ⟨1 + a lτ, IntermediateField.add_mem _ hone (IntermediateField.subset_adjoin k _ ⟨lτ, rfl⟩), ?_⟩
          simpa using hτu0
  have hfrz : ∀ l, St.rigid l → (Ax'' l).IsTightAt (Ax'' l).radius := by
    intro l h
    rw [hAx'', isTightAt_axisOfEq_iff, radius_axisOfEq, (hAx' l).2.1]
    exact ((hAx' l).2.2.2.2.2.1 _ (hAxisFacts κg hB (adjoinTuple K₀ T) (St.Ax l) (St.axG l) hE.2).1).2 (St.isTightAt_of_rigid l h)
  have hAxG : ∀ l, (Ax'' l).IsAffineOver κg := by
    have hcG : ∀ {L₁ L₂ : IntermediateField k Ω} (h : L₁ = L₂) (A : FormalFlow L₁), (axisOfEq h A).IsAffineOver κg ↔ A.IsAffineOver κg := by
      intro L₁ L₂ h A; rw [axisOfEq_def]; subst h; rfl
    intro l
    rw [hAx'', hcG]
    exact (hAx' l).2.2.2.2.1 κg (St.axG l)
  obtain ⟨St', ι, hSFF, hSAx, hSV⟩ := exists_flowConfiguration_append_of_axes St u₀ FF' Ax'' hgrp htori hisAx hvn hfix hsemi hfrz hAxG
  refine ⟨St', ι, by rw [hSFF, hFF_Φ], fun t => ⟨fun f hf => ?_, ?_⟩, fun l => ?_, ?_, heq ▸ haL', hSV⟩
  · rw [hSFF, hFFExtends, familyOfEq_toAlgEquiv]; exact hagree t f hf
  · rw [hSFF, hFFExtends, familyOfEq_toAlgEquiv]; exact hfixu t
  · obtain ⟨h1, h2, h3⟩ := hSAx l
    refine ⟨h2, h3, ?_, ?_, ?_⟩
    · rw [h1, hAx'']; exact (isExtensionTo_axisOfEq_iff (St.Ax l) heq le_sup_left _ _ _).2 (hAx' l).1
    · rw [h1, hAx'', radius_axisOfEq, (hAx' l).2.1]
    · rw [h1, hAx'', axisOfEq_localSubalgebra]; exact (hAx' l).2.2.2.1
  · rw [hSV]
    rintro i (⟨i₀, hi₀, rfl⟩ | hi)
    · exact Or.inl ⟨i₀, hi₀, rfl⟩
    · exact Or.inr hi

open Classical in
theorem existsStabilizingChart_of_adjoin_gauss_of_corank_pos (hFamExt : FamiliesExtend k Ω) (hAxisExt : FlowExtendsToGaussExtension k Ω) (hAxisFacts : FormalFlowRadiusProperties k Ω)
    (hTorELU : TorusInvariantIsGaussExtension k Ω) (hTorStab : TorusStability k Ω) [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]
    (hB : IsLargeHahnField k Ω) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (St : FlowConfiguration κg K₀ j T N a n) (hS : IsInductionLevel κg K₀ T a) (hc : 0 < corank κg (adjoinTuple K₀ T))
    {M : IntermediateField k Ω} {g : ℝ≥0} {A : Subalgebra k Ω} {Ψ : Finset Ω}
    (hC : IsInductionInput κg K₀ T a M g A Ψ) {u : Ω} {r : ℝ≥0} (hr0 : 0 < r) (hr1 : r < 1)
    (hGu : IsGaussTuple (normValuation Ω) M.val ![u] ![r]) :
    ∃ St' : FlowConfiguration κg K₀ (j + 1) (Fin.append T ![u]) N a (n + 2),
      St'.V = Fin.castAdd 1 '' St.V ∪ {Fin.natAdd j 0} ∧ IsInductionLevel κg K₀ (Fin.append T ![u]) a ∧
      corank κg (adjoinTuple K₀ (Fin.append T ![u])) = corank κg (adjoinTuple K₀ T) ∧
      IsInductionInput κg K₀ (Fin.append T ![u]) a (M ⊔ k⟮u⟯) g (A ⊔ Algebra.adjoin k {u}) (insert u Ψ) ∧
      (ExistsStabilizingChart k Ω K₀ (j + 1) (Fin.append T ![u]) N a (n + 2) St' (M ⊔ k⟮u⟯) g (A ⊔ Algebra.adjoin k {u})
          (insert u Ψ) → ExistsStabilizingChart k Ω K₀ j T N a n St M g A Ψ) := by
  classical
  obtain ⟨hE, hAI, hHasLocalMonomialization, hV, hF, hN, ha⟩ := hS
  have hInitialLocalMonomialization := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.hasLocalMonomialization_of_torusActions hTorELU hE hAI ha (fun i => by
    obtain ⟨t, ht⟩ := St.tori i
    exact ⟨St.family t, ht⟩) hHasLocalMonomialization hF
  obtain ⟨-, hLocUnifOfBase⟩ := hTorELU κg K₀ j T N a hE hAI ha (fun i => by
    obtain ⟨t, ht⟩ := St.tori i
    exact ⟨St.family t, ht⟩)
  have hExtendsToAdjoin := hLocUnifOfBase hInitialLocalMonomialization
  have hGuA : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) a).val ![u] ![r] := isGaussTuple_of_le hC.1 hGu
  obtain ⟨St', ι, -, hFF, hAx, hVV, ha', hSV⟩ :=
    exists_flowConfiguration_append_of_automorphismFamily hFamExt hAxisExt hAxisFacts hB St hN ha hV.1 hr0 hr1 hGuA (refl _ a) (refl_hasGroupLaw _ a) rfl
      (fun _ => rfl)
  obtain ⟨hS', hcor', hC'⟩ := isInductionLevel_append_and_isInductionInput hB ⟨hE, hAI, hHasLocalMonomialization, hV, hF, hN, ha⟩ hExtendsToAdjoin hc hC hr0 hr1 hGu ha'
  have hu0 : u ≠ 0 := by
    intro h0
    have h1 := hGu.1 0
    simp [h0] at h1
    exact hr0.ne' (by simpa using h1.symm)
  refine ⟨St', hSV, hS', hcor', ⟨hC'.1, hC'.2.1, hC'.2.2.1, hC'.2.2.2.1, fun ψ hψ => ?_⟩,
    existsStabilizingChart_of_append_gaussVariable translationCoeffsUniqueOnAdjoin Desingularization.LogResolution.PushedBall.StabilizingChartTheoremCorankSucc.centerSubalgebraSupAdjoin hTorStab hFamExt hB St hN hr0 hr1 hC.1 hGu St' ι hFF hAx hVV ha'
      hS'.2.2.2.1.1 hV.1 hC.2.2.2.1⟩
  rcases Finset.mem_insert.1 hψ with rfl | hψ
  · exact ⟨mem_adjoinTuple_append_single K₀ T ψ, hu0⟩
  · exact hC'.2.2.2.2 ψ hψ

end StabilizingChart
end Desingularization.LogResolution.PushedBall
