import Foliation.AllRanks.Local.TerminalCase.Statement.ChartAndSaturation

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition Local.Statement Statement Curves.LocalToGlobal GradedData RuleLists TowerCharts Statement.RationalCharts CodimOne.PowerSeries

section GG

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem coeffFieldLogDerivations_comp_equiv {O : Type*} [CommRing O] [Algebra k O] {ι ι' : Type*} (x : ι → O) (e : ι' ≃ ι) :
    CodimOne.PowerSeries.logDerivations k O (x ∘ e) = CodimOne.PowerSeries.logDerivations k O x := by
  ext V
  show (∀ i', V (x (e i')) ∈ Ideal.span {x (e i')}) ↔ ∀ i, V (x i) ∈ Ideal.span {x i}
  exact ⟨fun h i => by simpa using h (e.symm i), fun h i' => h (e i')⟩

theorem foliationOn_congr_of_extendedFoliation_eq {K K' : IntermediateField k E} {F : Submodule K (Derivation k K K)}
    {F' : Submodule K' (Derivation k K' K')} (h : extendedFoliation K F = extendedFoliation K' F') (O : Subalgebra k E) :
    foliationOn K F O = foliationOn K' F' O := by
  ext V
  show (∃ θ ∈ extendedFoliation K F, ∀ s : O, θ (s : E) = ((V s : O) : E)) ↔
    (∃ θ ∈ extendedFoliation K' F', ∀ s : O, θ (s : E) = ((V s : O) : E))
  rw [h]

theorem isFreeStronglyGoodAt_congr_of_extendedFoliation_eq {K K' : IntermediateField k E} {F : Submodule K (Derivation k K K)}
    {F' : Submodule K' (Derivation k K' K')} (h : extendedFoliation K F = extendedFoliation K' F') (O : Subalgebra k E) {ι : Type*}
    (x : ι → O) : IsFreeStronglyGoodAt K F O x ↔ IsFreeStronglyGoodAt K' F' O x := by
  have : logFoliationOn K F O x = logFoliationOn K' F' O x := by unfold logFoliationOn; rw [foliationOn_congr_of_extendedFoliation_eq h]
  unfold IsFreeStronglyGoodAt; rw [this]

theorem isFreeStronglyGoodAt_comp_equiv (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (O : Subalgebra k E)
    {ι ι' : Type*} (x : ι → O) (e : ι' ≃ ι) : IsFreeStronglyGoodAt K F O (x ∘ e) ↔ IsFreeStronglyGoodAt K F O x := by
  have : logFoliationOn K F O (x ∘ e) = logFoliationOn K F O x := by unfold logFoliationOn; rw [coeffFieldLogDerivations_comp_equiv]
  unfold IsFreeStronglyGoodAt; rw [this]

end GG

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem kT_eq_of_compat {S : StrictHenselianSetting k Ω E} {D : UniformizationData k Ω E} (hS : S.IsStandardRings) (hC : SameTowerData S D) : D.residueField = S.residueField := by
  have one_nmem : (1 : S.affineRing) ∉ S.centrePrime := fun h1 => hS.centrePrime_isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have memO : ∀ c : S.affineRing, (c : E) ∈ S.localRing := fun c => by
    rw [← SetLike.mem_coe, hS.localRing_eq]; exact ⟨c, 1, one_nmem, by simp⟩
  have toD : ∀ c : S.affineRing, (c : E) ∈ D.A := fun c => by rw [hC.A_eq]; exact c.2
  apply le_antisymm
  · refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨a, rfl⟩
    have ha : (a : E) ∈ S.affineRing := by rw [← hC.A_eq]; exact a.2
    have hO : (a : E) ∈ S.localRing := memO ⟨a, ha⟩
    rw [hC.ρ_eq a, hS.residueEval_eq_residueMap _ hO]; exact hS.residueMap_mem _ hO
  · intro z hz
    obtain ⟨h, hO, rfl⟩ := hS.residueMap_surj z hz
    have hO' : h ∈ (S.localRing : Set E) := hO
    rw [hS.localRing_eq] at hO'
    obtain ⟨a, b, hb, hab⟩ := hO'
    have hb0 : (b : E) ≠ 0 := by
      intro h0
      apply hb
      have : b = 0 := Subtype.ext h0
      rw [this]; exact Ideal.zero_mem _
    have hbinv : (b : E)⁻¹ ∈ S.localRing := by
      rw [← SetLike.mem_coe, hS.localRing_eq]; exact ⟨1, b, hb, by simp⟩
    have hrb : S.residueMap b ≠ 0 := by
      intro h0
      rcases (hS.residueMap_eq_zero_iff _ (memO b)).mp h0 with h1 | h1
      · exact hb0 h1
      · exact h1 hbinv
    have hmul : S.residueMap a = S.residueMap h * S.residueMap b := by
      rw [← hS.residueMap_mul _ hO _ (memO b), hab, div_mul_cancel₀ _ hb0]
    have hres : S.residueMap h = S.residueMap a / S.residueMap b := by rw [hmul, mul_div_cancel_right₀ _ hrb]
    have ea : D.ρ ⟨a, toD a⟩ = S.residueMap a := (hC.ρ_eq ⟨a, toD a⟩).trans (hS.residueEval_eq_residueMap (a : E) (memO a))
    have eb : D.ρ ⟨b, toD b⟩ = S.residueMap b := (hC.ρ_eq ⟨b, toD b⟩).trans (hS.residueEval_eq_residueMap (b : E) (memO b))
    rw [hres, ← ea, ← eb]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)

theorem finite_kummerGradingGroup (D : UniformizationData k Ω E) (n ρ : ℕ) (hv : D.IsValid n ρ) : Finite (LieAlgebroid.KummerGradingGroup D) := by
  have hc : D.IsValidWithoutDensity n ρ := And.left hv
  obtain ⟨hm, hGO, hnG, -⟩ := hc.isWeakKummerData
  have hOK : D.localRing ≤ D.K.toSubalgebra := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a, b, -, rfl⟩
    exact (div_mem (hc.A_subset_K a.2) (hc.A_subset_K b.2) : (a : E) / (b : E) ∈ D.K)
  have hsing : ∀ i : Fin D.numBoundary, ((Pi.single i (D.rootOrder : ℤ) : Fin D.numBoundary → ℤ)) ∈ LieAlgebroid.rationalExponents D := by
    intro i
    apply AddSubgroup.subset_closure
    show Slicing.laurentMonomial D.n (Pi.single i (D.rootOrder : ℤ)) ∈ D.K
    have : Slicing.laurentMonomial D.n (Pi.single i (D.rootOrder : ℤ)) = D.G i := by
      unfold Slicing.laurentMonomial
      rw [Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ i) h)]
      simp [hnG i]
    rw [this]; exact hOK (hGO i)
  let f : (Fin D.numBoundary → Fin D.rootOrder) → LieAlgebroid.KummerGradingGroup D := fun c => QuotientAddGroup.mk (fun i => ((c i : ℕ) : ℤ))
  haveI : NeZero D.rootOrder := ⟨hm.ne'⟩
  refine Finite.of_surjective f ?_
  intro q
  induction q using QuotientAddGroup.induction_on with
  | H β =>
    refine ⟨fun i => ⟨(β i % (D.rootOrder : ℤ)).toNat, ?_⟩, ?_⟩
    · have h0 := Int.emod_nonneg (β i) (by exact_mod_cast hm.ne' : (D.rootOrder : ℤ) ≠ 0)
      have h1 := Int.emod_lt_of_pos (β i) (by exact_mod_cast hm : (0 : ℤ) < D.rootOrder)
      omega
    · apply (QuotientAddGroup.eq).mpr
      have key : -(fun i => (((⟨(β i % (D.rootOrder : ℤ)).toNat, by
          have h1 := Int.emod_lt_of_pos (β i) (by exact_mod_cast hm : (0 : ℤ) < D.rootOrder)
          have h0 := Int.emod_nonneg (β i) (by exact_mod_cast hm.ne' : (D.rootOrder : ℤ) ≠ 0)
          omega⟩ : Fin D.rootOrder) : ℕ) : ℤ)) + β =
          ∑ i, (β i / (D.rootOrder : ℤ)) • (Pi.single i (D.rootOrder : ℤ) : Fin D.numBoundary → ℤ) := by
        funext j
        simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb])
          (fun h => absurd (Finset.mem_univ j) h)]
        simp only [Pi.single_eq_same]
        have h0 := Int.emod_nonneg (β j) (by exact_mod_cast hm.ne' : (D.rootOrder : ℤ) ≠ 0)
        have e1 := Int.emod_def (β j) (D.rootOrder : ℤ)
        rw [Int.toNat_of_nonneg h0]
        linarith
      rw [key]
      exact AddSubgroup.sum_mem _ (fun i _ => AddSubgroup.zsmul_mem _ (hsing i) _)

theorem l4_T1St_of_l4_TermSexSt_of_l4_D9exSt (hTS : TerminalSettingDataExists (k := k) (Ω := Ω) (E := E)) (hD9 : TerminalChartExists (k := k) (Ω := Ω) (E := E))
    (hP7 : FoliationSaturatedAtChart (k := k) (Ω := Ω) (E := E)) (hL12 : TowerChartIsRationalType (k := k) (Ω := Ω) (E := E)) :
    TerminalCaseConclusion (k := k) (Ω := Ω) (E := E) := by
  intro n ρ D ch hk hok hIm bd hbd T₁ T₂ hT₁ hT₂ hterm
  obtain ⟨S, TS, hC, hTSok, hFE, -⟩ := hTS n ρ D ch hk hok hIm bd hbd T₁ T₂ hT₁ hT₂ hterm
  have hc : D.IsValidWithoutDensity n ρ := And.left hok.isValid
  haveI : Fintype (LieAlgebroid.KummerGradingGroup D) := @Fintype.ofFinite _ (finite_kummerGradingGroup D n ρ hok.isValid)
  have hKT := kT_eq_of_compat hTSok.isStdG.toIsStandardRings hC
  obtain ⟨CS, hCS, hLL⟩ := hD9 S (LieAlgebroid.KummerGradingGroup D) TS hTSok D hC hok.conventions (fun a ha => hc.monomials_not_mem_supportPrime a ha)
    (fun γ hγ => by rw [← hKT]; exact hc.positiveValues_mem_divisibleValueGroup γ hγ) (fun a ha => hc.divisorEquations_mem_supportPrime a ha)
  obtain ⟨mp, hmp, ζ, hζ, hprim⟩ := hCS.exists_primitiveRoot
  have hM : ∀ i, TS.chartExponents CS.completionExponent i ∈ divisibleValueGroup S.residueField := by
    intro i
    unfold TerminalSettingData.chartExponents
    split_ifs
    · rw [two_mul]; exact add_mem hCS.completionExponent_mem_divisibleValueGroup hCS.completionExponent_mem_divisibleValueGroup
    · exact sub_mem hCS.completionExponent_mem_divisibleValueGroup (hTSok.adaptedExponent₂_mem_divisibleValueGroup _)
  obtain ⟨eps, qx, nexp, rh, je, e, P, -, hrat⟩ := hL12 S hTSok.isStdG D hC CS.ruleList hCS.ruleList_spec.1 hLL CS.dynamicRuleConst
    hCS.meetsRules.2.2 CS.chart (TS.chartExponents CS.completionExponent) hM hCS.meetsRules.1 hCS.meetsRules.2.1 mp hmp ⟨ζ, hζ, hprim⟩
  refine ⟨towerChartOfRationalType S D CS.chart (TS.chartExponents CS.completionExponent) eps mp qx nexp rh je e P, hrat, ?_⟩
  have hGG := (hP7 S (LieAlgebroid.KummerGradingGroup D) TS hTSok CS hCS).2
  show IsFreeStronglyGoodAt D.K D.F (S.chartScaledHenselization CS.chart (TS.chartExponents CS.completionExponent))
    (RationalChart.boundary (towerChartOfRationalType S D CS.chart (TS.chartExponents CS.completionExponent) eps mp qx nexp rh je e P))
  have hbdy : RationalChart.boundary (towerChartOfRationalType S D CS.chart (TS.chartExponents CS.completionExponent) eps mp qx nexp rh je e P) =
      chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) ∘ ⇑(Equiv.sumCongr (Equiv.refl (Fin S.frame.valueRank)) (finCongr hC.r'_eq)) := by
    funext x
    cases x <;> rfl
  rw [hbdy]
  exact (isFreeStronglyGoodAt_comp_equiv D.K D.F _ (chartBoundary S CS.chart (TS.chartExponents CS.completionExponent)) _).mpr ((isFreeStronglyGoodAt_congr_of_extendedFoliation_eq hFE.symm _ _).mpr hGG)

end Foliation.AllRanks.Local.TerminalCase
