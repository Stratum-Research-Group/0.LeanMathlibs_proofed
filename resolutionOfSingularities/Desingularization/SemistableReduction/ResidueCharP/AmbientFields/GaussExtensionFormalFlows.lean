import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussExtensionOfFlows
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionReduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace CastChart
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_gaussExtension_valuationChart_of_formalFlows [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] (hp1 : normValuation Ω (p : Ω) < 1)
    (hB : IsLargeExtension k Ω) (hInd : Desingularization.SemistableReduction.LevelIdeals.CorankInduction k Ω) (hAx : FormalFlowRadiusProperties k Ω) (hFE : FamiliesExtendToGaussExtensions k Ω) (hFlowExtendsToGaussExtension : FlowExtendsToGaussExtension k Ω)
    (hDiv : ValuationCharts.DivisorOfMonomialIsMonomial k Ω (normValuation Ω)) (hTorELU : TorusInvariantValuationIsGauss k Ω)
    (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω) (hEssFiniteType : Algebra.EssFiniteType k K₀)
    (hAI : AlgebraicIndependent K₀ T) (hMonomialUniformization : HasMonomialLocalUniformizationEverywhere (normValuation Ω) K₀) (hFull : IsFull (normValuation Ω) (adjoinParams K₀ T))
    (N : ℕ) (a : Fin N → Ω) (hN : 0 < N) (hGa : IsGaussTuple (normValuation Ω) (adjoinParams K₀ T).val a 1)
    (n : ℕ) (FF : Fin n → ParameterFamily (adjoinParams K₀ T) a) (hGrp : ∀ t, (FF t).HasGroupLaw) (hTor : ∀ i, ∃ t, (FF t).IsTorusAction K₀ T i)
    (m : ℕ) (flows : Fin m → FormalFlow (adjoinParams K₀ T)) (g : ℝ≥0) (hg : 1 < g)
    (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hA : IsAffineModel (normValuation Ω) (adjoinParams K₀ T) A) (Ψ : Finset Ω) (hΨ : ∀ ψ ∈ Ψ, ψ ∈ adjoinParams K₀ T ∧ ψ ≠ 0) :
    ∃ (b : Fin (m + 1) → Ω) (r : Fin (m + 1) → ℝ≥0) (A1 : Fin m → FormalFlow (adjoinParams (adjoinParams K₀ T) b))
      (Φ' : Fin n → ParameterFamily (adjoinParams (adjoinParams K₀ T) b) a) (τB : Fin (m + 1) → ParameterFamily (adjoinParams (adjoinParams K₀ T) b) a)
      (s : ℕ) (u' : Fin s → Ω) (c' : Fin s → ℝ≥0) (z : Fin m → Fin (j + (m + 1) + s))
      (C : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K₀ (Fin.append T b)) u'))
      (FF'' : Fin (n + m + (m + 1)) → ParameterFamily (adjoinParams (adjoinParams K₀ (Fin.append T b)) u') a),
      IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K₀ T) a).val b r ∧ (∀ i, 0 < r i ∧ r i < 1) ∧
      (∀ l, r (Fin.castAdd 1 l) = (flows l).radius) ∧
      (∀ l, (flows l).IsExtendedBy le_sup_left (Set.range b) (A1 l) ∧ (A1 l).radius = (flows l).radius) ∧
      (∀ t, (∀ f ∈ henselization (normValuation Ω) (adjoinParams (adjoinParams K₀ T) a), (Φ' t).g f = (FF t).g f) ∧ (∀ i, (Φ' t).g (b i) = b i)) ∧
      (∀ i, (τB i).IsTorusAction (adjoinParams K₀ T) b i) ∧
      Algebra.EssFiniteType k (adjoinParams (adjoinParams K₀ T) b) ∧ IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K₀ T) b).val a 1 ∧
      (∀ i, 0 < c' i ∧ c' i < 1) ∧ IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K₀ (Fin.append T b)) a).val u' c' ∧
      C.HasMonomialDenominatorsOver ((A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range b)) ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range u')) ∧
      (∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ) ∧ (∀ i, C.IsAdaptedMonomial (b i)) ∧ (∀ i, C.IsAdaptedMonomial (u' i)) ∧
      (∀ t, (∀ f ∈ adjoinParams K₀ (Fin.append T b), (FF'' (Fin.castAdd (m + 1) (Fin.castAdd m t))).g f = (Φ' t).g f) ∧
        (∀ i, (FF'' (Fin.castAdd (m + 1) (Fin.castAdd m t))).g (u' i) = u' i) ∧
        IsStableUnder C a (FF'' (Fin.castAdd (m + 1) (Fin.castAdd m t))).g) ∧
      (∀ i, (∀ f ∈ adjoinParams K₀ (Fin.append T b), (FF'' (Fin.natAdd (n + m) i)).g f = (τB i).g f) ∧
        (∀ i', (FF'' (Fin.natAdd (n + m) i)).g (u' i') = u' i') ∧ IsStableUnder C a (FF'' (Fin.natAdd (n + m) i)).g) ∧
      (∀ (Φ : ParameterFamily (adjoinParams (adjoinParams K₀ (Fin.append T b)) u') a) i, Φ.IsTorusAction (adjoinParams K₀ (Fin.append T b)) u' i → IsStableUnder C a Φ.g) ∧
      ∀ l, ‖Fin.append (Fin.append T b) u' (z l)‖₊ ≤ (flows l).cap ∧ ‖Fin.append (Fin.append T b) u' (z l)‖₊ < (flows l).radius * g ∧
        ((∃ l', z l = Fin.castAdd s (Fin.natAdd j (Fin.castAdd 1 l'))) ∨ ∃ i, z l = Fin.natAdd (j + (m + 1)) i) ∧
        ∀ A' : FormalFlow (adjoinParams (adjoinParams K₀ (Fin.append T b)) u'),
          (castExpansionMap (adjoinParams_adjoinParams_eq_append K₀ T b) (A1 l)).IsExtendedBy le_sup_left (Set.range u') A' →
          FlowCoeffsIntegral A' C (Fin.append (Fin.append T b) u' (z l)) ∧
          (‖Fin.append (Fin.append T b) u' (z l)‖₊ < (flows l).cap → HasUnitFlowCoeff A' C (Fin.append (Fin.append T b) u' (z l))) := by
  classical
  obtain ⟨b, r, A1, Φ', τB, hb, hr, hr1, hr2, hA1, hΦ', hτB, hGaKb, hGT', hEFb, hEb, hFb, hEFK, hEK⟩ :=
    exists_gaussExtension_extending_flows_and_families hB hAx hFE hFlowExtendsToGaussExtension hDiv hTorELU K₀ j T hEssFiniteType hAI hMonomialUniformization hFull N a hN hGa n FF hTor m flows
  have hT' : adjoinParams (adjoinParams K₀ T) b = adjoinParams K₀ (Fin.append T b) := adjoinParams_adjoinParams_eq_append K₀ T b
  have hbmem : ∀ i, b i ∈ adjoinParams K₀ (Fin.append T b) := fun i => hT' ▸ apply_mem_adjoinParams (adjoinParams K₀ T) b i
  have hGa' : IsGaussTuple (normValuation Ω) (adjoinParams K₀ (Fin.append T b)).val a 1 := hT' ▸ hGaKb
  have hnb : ∀ i, ‖b i‖₊ = r i := fun i => hb.1 i
  obtain ⟨Axs, hAxs⟩ : ∃ Axs : Fin m → FormalFlow (adjoinParams K₀ (Fin.append T b)), ∀ l, Axs l = castExpansionMap hT' (A1 l) :=
    ⟨_, fun _ => rfl⟩
  have hfixb : ∀ l i (f : adjoinParams K₀ (Fin.append T b)), (f : Ω) = b i →
      (Axs l).τ f = PowerSeries.C f := fun l i f hf => by
    rw [hAxs]; exact castExpansionMap_toPowerSeries_eq_C hT' (A1 l) ⟨b i, apply_mem_adjoinParams _ b i⟩ f hf.symm ((hA1 l).1.2.2 _ ⟨i, rfl⟩)
  have hzth : ∀ l, ‖b (Fin.castAdd 1 l)‖₊ ≤ (Axs l).radius := fun l =>
    le_of_eq (by rw [hAxs, castExpansionMap_radius, (hA1 l).2.1, ← hr1 l, hnb])
  have hAxF : ∀ l, ∃ Φ : ParameterFamily (adjoinParams K₀ (Fin.append T b)) a,
      IsFlowFamily (Axs l) (b (Fin.castAdd 1 l)) ⟨0, hN⟩ Φ ∧ Φ.HasGroupLaw := fun l =>
    exists_isFlowFamily_hasGroupLaw hB hAx (Axs l) a ⟨0, hN⟩ hGa' (b (Fin.castAdd 1 l)) (hbmem _)
      (fun f hf => hfixb l _ f hf) (hzth l)
  choose axF haxF using hAxF
  obtain ⟨FFall, hF1, hF2, hF3⟩ : ∃ FFall : Fin (n + m + (m + 1)) → ParameterFamily (adjoinParams K₀ (Fin.append T b)) a,
      (∀ t, FFall (Fin.castAdd (m + 1) (Fin.castAdd m t)) = CastFamily.castField hT' (Φ' t)) ∧
      (∀ l, FFall (Fin.castAdd (m + 1) (Fin.natAdd n l)) = axF l) ∧
      (∀ i, FFall (Fin.natAdd (n + m) i) = CastFamily.castField hT' (τB i)) :=
    ⟨Fin.append (Fin.append (fun t => CastFamily.castField hT' (Φ' t)) axF) (fun i => CastFamily.castField hT' (τB i)),
      fun t => by simp, fun l => by simp, fun i => by simp⟩
  have hgrp : ∀ t, (FFall t).HasGroupLaw := by
    intro t
    refine Fin.addCases (fun t => ?_) (fun i => ?_) t
    · refine Fin.addCases (fun t => ?_) (fun l => ?_) t
      · rw [hF1]; exact (castField_hasGroupLaw_iff hT' _).2 ((hΦ' t).2.2 (hGrp t))
      · rw [hF2]; exact (haxF l).2
    · rw [hF3]; exact (castField_hasGroupLaw_iff hT' _).2 (hτB i).2
  have htori : ∀ i, ∃ t, (FFall t).IsTorusAction K₀ (Fin.append T b) i := by
    intro i
    refine Fin.addCases (fun i0 => ?_) (fun i0 => ?_) i
    · obtain ⟨t0, ht0⟩ := hTor i0
      refine ⟨Fin.castAdd (m + 1) (Fin.castAdd m t0), ?_⟩
      rw [hF1]
      exact isTorusAction_append_castAdd _ (FF t0).g ht0
        (fun f hf => by rw [CastFamily.castFamily_aut]; exact (hΦ' t0).1 f (mem_henselization_of_mem (normValuation Ω) _ (mem_adjoinParams_of_mem _ a hf)))
        (fun i => by rw [CastFamily.castFamily_aut]; exact (hΦ' t0).2.1 i)
    · exact ⟨Fin.natAdd (n + m) i0, by rw [hF3]; exact isTorusAction_append_natAdd _ i0 ((castField_isTorusAction_iff hT' _ _ _ _).2 (hτB i0).1)⟩
  have hisAx : ∀ l, IsFlowFamily (Axs l) (Fin.append T b (Fin.natAdd j (Fin.castAdd 1 l))) ⟨0, hN⟩
      (FFall (Fin.castAdd (m + 1) (Fin.natAdd n l))) := fun l => by
    rw [hF2]; simpa using (haxF l).1
  have hvn : ∀ l, ‖Fin.append T b (Fin.natAdd j (Fin.castAdd 1 l))‖₊ = (Axs l).radius := fun l => by
    rw [Fin.append_right, hnb, hr1, hAxs, castExpansionMap_radius, (hA1 l).2.1]
  have hfv : ∀ l, ∀ i ∈ Set.range (fun l : Fin m => Fin.natAdd j (Fin.castAdd 1 l)),
      ∀ f : adjoinParams K₀ (Fin.append T b), (f : Ω) = Fin.append T b i → (Axs l).τ f = PowerSeries.C f := by
    rintro l _ ⟨l', rfl⟩ f hf
    exact hfixb l _ f (by simpa using hf)
  have hsemi : ∀ t, ∀ i ∈ Set.range (fun l : Fin m => Fin.natAdd j (Fin.castAdd 1 l)),
      (FFall t).IsSemiInvariant (Fin.append T b i) := by
    rintro t _ ⟨l', rfl⟩
    simp only [Fin.append_right]
    refine Fin.addCases (fun t => ?_) (fun i => ?_) t
    · refine Fin.addCases (fun t => ?_) (fun l => ?_) t
      · rw [hF1]; exact isSemiInvariant_of_aut_eq _ (by rw [CastFamily.castFamily_aut]; exact (hΦ' t).2.1 _)
      · rw [hF2]
        refine isSemiInvariant_of_aut_eq _ (aut_apply_eq_self_of_flow_eq_C (f := ⟨b _, hbmem _⟩) (haxF l).1 ?_ (hfixb l _ _ rfl))
        show b _ ∈ (Axs l).Sg
        rw [hAxs, castExpansionMap_axisRing, (hA1 l).2.2]
        exact MonomialElements.le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range b) ≤ _) (Algebra.subset_adjoin ⟨_, rfl⟩))
    · rw [hF3]
      obtain ⟨l, -, hbb⟩ := (hτB i).1
      show ∃ χ ∈ adjoin k (Set.range a), (CastFamily.castField hT' (τB i)).g (b _) = b _ * χ
      rw [CastFamily.castFamily_aut, hbb]
      split_ifs
      · exact ⟨1 + a l, add_mem (one_mem _) (subset_adjoin k _ ⟨l, rfl⟩), rfl⟩
      · exact ⟨1, one_mem _, (mul_one _).symm⟩
  let St := towerLevelOfComponents FFall hgrp htori m Axs (fun l => Fin.natAdd j (Fin.castAdd 1 l))
    (fun l => Fin.castAdd (m + 1) (Fin.natAdd n l)) (fun _ => ⟨0, hN⟩) hisAx hvn hfv hsemi
  have hpos : ∀ i, 0 < Fin.append (fun i => ‖T i‖₊) r i := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact pos_iff_ne_zero.2 (by simpa using hAI.ne_zero i)
    · rw [Fin.append_right]; exact (hr i).1
  have hAI' : AlgebraicIndependent K₀ (Fin.append T b) :=
    JacobianBound.algebraicIndependent_of_isGaussTuple K₀ (fun z => z.2) Subtype.val_injective hGT' hpos
  have hRankOneFunctionField : IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) (adjoinParams K₀ (Fin.append T b))) :=
    isRankOneValuedFunctionField_restrictValuation hB (hT' ▸ hEFb) (hbmem (Fin.natAdd m 0)) (by rw [hnb, hr2]; norm_num) (by rw [hnb, hr2]; norm_num)
  have hFull' : IsFull (normValuation Ω) (adjoinParams K₀ (Fin.append T b)) := hT' ▸ hFb
  have htrM := trdeg_adjoinParams_lt_of_trdeg_lt (trdeg_finite_of_isFull hFull') a
  have hA' : IsAffineModel (normValuation Ω) (adjoinParams K₀ (Fin.append T b)) (A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range b)) :=
    hT' ▸ isAffineModel_adjoinParams_sup_adjoin hB hA b (fun i => by rw [hnb]; exact (hr i).2.le)
  have hΨ' : ∀ ψ ∈ Ψ ∪ Finset.univ.image b, ψ ∈ adjoinParams K₀ (Fin.append T b) ∧ ψ ≠ 0 := by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with h | h
    · exact ⟨hT' ▸ mem_adjoinParams_of_mem _ b (hΨ ψ h).1, (hΨ ψ h).2⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      refine ⟨hbmem i, fun h0 => ?_⟩
      have := hnb i
      rw [h0, nnnorm_zero] at this
      exact (hr i).1.ne this
  obtain ⟨s, u', c', z, C, FF'', hc, hGu, hDen, hSΨ, hSu, -, hFam, hTorS, hAxes⟩ :=
    hInd p hp1 hB K₀ (j + (m + 1)) (Fin.append T b) hEssFiniteType hAI' hMonomialUniformization hRankOneFunctionField hFull' N a hN hGa' _ St
      (adjoinParams (adjoinParams K₀ (Fin.append T b)) a) le_rfl htrM g hg _ hA' _ hΨ'
  refine ⟨b, r, A1, Φ', τB, s, u', c', z, C, FF'', hb, hr, hr1, fun l => ⟨(hA1 l).1, (hA1 l).2.1⟩,
    fun t => ⟨(hΦ' t).1, (hΦ' t).2.1⟩, fun i => (hτB i).1, hEFb, hGaKb, hc, MonomialElements.isGaussTuple_of_le le_sup_right hGu, hDen,
    fun ψ hψ => hSΨ ψ (Finset.mem_union_left _ hψ),
    fun i => hSΨ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))), hSu,
    fun t => ?_, fun i => ?_, hTorS, fun l => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hFam (Fin.castAdd (m + 1) (Fin.castAdd m t))
    refine ⟨fun f hf => (h1 f hf).trans ?_, h2, h3⟩
    show (FFall _).g f = _
    rw [hF1, CastFamily.castFamily_aut]
  · obtain ⟨h1, h2, h3⟩ := hFam (Fin.natAdd (n + m) i)
    refine ⟨fun f hf => (h1 f hf).trans ?_, h2, h3⟩
    show (FFall _).g f = _
    rw [hF3, CastFamily.castFamily_aut]
  · obtain ⟨h1, h2, -, h4, h5⟩ := hAxes l
    have hcap : (Axs l).cap = (flows l).cap := by rw [hAxs, castExpansionMap_radiusBound, (hA1 l).1.1]
    have hth : (Axs l).radius = (flows l).radius := by rw [hAxs, castExpansionMap_radius, (hA1 l).2.1]
    refine ⟨hcap ▸ h1, hth ▸ h2, ?_, fun A' hA'' => ?_⟩
    · rcases h4 with ⟨_, ⟨l', rfl⟩, hz⟩ | h
      · exact Or.inl ⟨l', hz⟩
      · exact Or.inr h
    · obtain ⟨r1, r2⟩ := h5 A' (by show (Axs l).IsExtendedBy _ _ A'; rw [hAxs]; exact hA'')
      exact ⟨r1, fun h => r2 (hcap ▸ h)⟩

end CastChart
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
