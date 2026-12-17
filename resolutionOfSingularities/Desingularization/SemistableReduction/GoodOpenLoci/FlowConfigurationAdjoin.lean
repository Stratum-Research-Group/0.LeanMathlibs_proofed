import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.GoodOpenLoci.AdjoinGaussVariable
import Desingularization.SemistableReduction.GoodOpenLoci.NormAevalDiv
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace FlowStabilization
open Desingularization.SemistableReduction.FormalFlows.FlowStabilizationCorankSucc

section
variable {k κ : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field κ] [Algebra k κ] [IsAlgClosed κ]

theorem exists_flowConfiguration_adjoin_one_preserving_tuple (hStartM : ExistsStartFamilyGaussOverField.{u}) (hFamExt : FamiliesExtendToGaussExtensions k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hAxisExt : FormalFlowExtendsToGauss k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hAxisFacts : FormalFlowRadiusProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hTorELU : TorusInvariantGaussAndLocalMonomialization k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hTorStab : StableAtOfTorusComposite k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hrk : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ)
    (p : ℕ) [Fact p.Prime] [CharP k p] [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)] (hB : LargeField k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {n : ℕ}
    (St : FormalFlowConfiguration K₀ j T N a n) (hS : InductionDatumCondition K₀ T a) (hc : 0 < corank (adjoinTuple K₀ T))
    {M : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {g : ℝ≥0} {A : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {Ψ : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ)}
    (hC : AmbientDataCondition K₀ T a M g A Ψ) :
    ∃ (u₀ : Desingularization.AbsorbingWords.RealHahnSeries κ) (St' : FormalFlowConfiguration K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2)) (t₀ : Fin (n + 2)) (j₀ : Fin N),
      Nonempty (EquivariantActions.AdditiveActionData (St'.family t₀) j₀) ∧ (∀ i, (St'.family t₀).g (T i) = T i) ∧
      St'.V = Fin.castAdd 1 '' St.V ∪ {Fin.natAdd j 0} ∧ InductionDatumCondition K₀ (Fin.append T ![u₀]) a ∧
      corank (adjoinTuple K₀ (Fin.append T ![u₀])) = corank (adjoinTuple K₀ T) ∧
      ∃ (M' : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (A' : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Ψ' : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ)),
        AmbientDataCondition K₀ (Fin.append T ![u₀]) a M' g A' Ψ' ∧
        (FlowStabilizationConclusion k (Desingularization.AbsorbingWords.RealHahnSeries κ) K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2) St' M' g A' Ψ' →
          FlowStabilizationConclusion k (Desingularization.AbsorbingWords.RealHahnSeries κ) K₀ j T N a n St M g A Ψ) := by
  classical
  obtain ⟨hE, hAI, hHasLocalMonomialization, hV, hF, hN, ha⟩ := hS
  have hInitialLocalMonomialization := FlowStabilizationCorankSucc.hasLocalMonomialization_of_atAllEmbeddings hHasLocalMonomialization
  obtain ⟨hGT, hLocUnifOfBase⟩ := hTorELU K₀ j T N a hE hAI ha (fun i => by
    obtain ⟨t, ht⟩ := St.tori i
    exact ⟨St.family t, ht⟩)
  have hExtendsToAdjoin := hLocUnifOfBase hInitialLocalMonomialization
  have hT0 : ∀ i, T i ≠ 0 := fun i => hAI.ne_zero i
  have hpos := hasPosCorank_of_corank_pos _ hc
  obtain ⟨u₀, r₀, hr0, hr1, hGu, Φ, ⟨sd⟩, hΦgrp, -, hΦu, hΦT⟩ := hStartM k κ p hrk K₀ j T hE hGT hT0 hHasLocalMonomialization
    (adjoinTuple K₀ T) rfl hV hExtendsToAdjoin hF hpos N a ⟨0, hN⟩ ha M hC.1 hC.2.1
  have hGuA : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple (adjoinTuple K₀ T) a).val ![u₀] ![r₀] := MonomialElements.isGaussTuple_of_le hC.1 hGu
  obtain ⟨St', ι, hΦeq, hFF, hAx, hVV, ha', hSV⟩ :=
    exists_configuration_adjoin_gauss_of_family hFamExt hAxisExt hAxisFacts hB St hN ha hV.1 hr0 hr1 hGuA Φ hΦgrp hΦu hΦT
  obtain ⟨hS', hcor', hC'⟩ := inductionDatumCondition_and_corank_append_of_isGaussTuple hB ⟨hE, hAI, hHasLocalMonomialization, hV, hF, hN, ha⟩ hExtendsToAdjoin hc hC hr0 hr1 hGu ha'
  have hu0 : u₀ ≠ 0 := by
    intro h0
    have h1 := hGu.1 0
    simp [h0] at h1
    exact hr0.ne' (by simpa using h1.symm)
  refine ⟨u₀, St', Fin.natAdd n 0, ⟨0, hN⟩, ?_, fun i => by rw [hΦeq, familyOfEq_toAlgEquiv]; exact hΦT i, hSV, hS', hcor', M ⊔ k⟮u₀⟯, A ⊔ Algebra.adjoin k {u₀}, insert u₀ Ψ,
    ⟨hC'.1, hC'.2.1, hC'.2.2.1, hC'.2.2.2.1, fun ψ hψ => ?_⟩,
    flowStabilizationConclusion_of_append_singleton translationCoeffsDeterminedByAdjoin centerSubalgebraSupAdjoin hTorStab hFamExt hB St hN hr0 hr1 hC.1 hGu St' ι hFF hAx hVV ha'
      hS'.2.2.2.1.1⟩
  · rw [hΦeq]; exact nonempty_additiveActionData_of_fieldEq _ Φ sd
  · rcases Finset.mem_insert.1 hψ with rfl | hψ
    · exact ⟨mem_adjoinTuple_append_singleton K₀ T ψ, hu0⟩
    · exact hC'.2.2.2.2 ψ hψ

theorem exists_flowConfiguration_with_invariant_semiInvariant_unit (hStartM : ExistsStartFamilyGaussOverField.{u}) (hFamExt : FamiliesExtendToGaussExtensions k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hAxisExt : FormalFlowExtendsToGauss k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hAxisFacts : FormalFlowRadiusProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hTorELU : TorusInvariantGaussAndLocalMonomialization k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hTorStab : StableAtOfTorusComposite k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hrk : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ)
    (p : ℕ) [Fact p.Prime] [CharP k p] [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)] (hB : LargeField k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {n : ℕ}
    (St : FormalFlowConfiguration K₀ j T N a n) (hS : InductionDatumCondition K₀ T a) (hc : 0 < corank (adjoinTuple K₀ T))
    {M : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {g : ℝ≥0} {A : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {Ψ : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ)}
    (hC : AmbientDataCondition K₀ T a M g A Ψ) :
    ∃ (j' : ℕ) (T' : Fin j' → Desingularization.AbsorbingWords.RealHahnSeries κ) (n' : ℕ) (St' : FormalFlowConfiguration K₀ j' T' N a n') (t₀ : Fin n') (j₀ : Fin N),
      Nonempty (EquivariantActions.AdditiveActionData (St'.family t₀) j₀) ∧
      (∃ ω : adjoinTuple K₀ T', (∀ P : Polynomial k, P ≠ 0 → ‖((Polynomial.aeval ω P : adjoinTuple K₀ T') : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ = 1) ∧
        (∀ t, (St'.family t).MulByParameterField ω) ∧ (St'.family t₀).g ω = ω) ∧
      InductionDatumCondition K₀ T' a ∧ corank (adjoinTuple K₀ T') = corank (adjoinTuple K₀ T) ∧
      ∃ (M' : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (A' : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Ψ' : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ)),
        AmbientDataCondition K₀ T' a M' g A' Ψ' ∧
        (FlowStabilizationConclusion k (Desingularization.AbsorbingWords.RealHahnSeries κ) K₀ j' T' N a n' St' M' g A' Ψ' → FlowStabilizationConclusion k (Desingularization.AbsorbingWords.RealHahnSeries κ) K₀ j T N a n St M g A Ψ) := by
  classical
  have hr0 : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have gauss1 : ∀ L : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ), Algebra.trdeg k L < Cardinal.aleph0 →
      ∃ u : Desingularization.AbsorbingWords.RealHahnSeries κ, IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) L.val ![u] ![1 / 2] := by
    intro L hL
    obtain ⟨b, hb⟩ := hB.gauss L hL 1 (fun _ => 1 / 2) (fun _ => hr0)
    refine ⟨b 0, ?_⟩
    have e1 : (![b 0] : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ) = b := by funext i; fin_cases i; rfl
    have e2 : (![1 / 2] : Fin 1 → ℝ≥0) = fun _ => 1 / 2 := by funext i; fin_cases i; rfl
    rw [e1, e2]; exact hb
  obtain ⟨u₂, hG₂⟩ := gauss1 M hC.2.1
  obtain ⟨St₂, hV₂, hS₂, hcor₂, hC₂, hback₂⟩ :=
    exists_configuration_adjoin_gauss_of_corank_pos hFamExt hAxisExt hAxisFacts hTorELU hTorStab hB St hS hc hC hr0 hr1 hG₂
  obtain ⟨u₁, hG₁⟩ := gauss1 (M ⊔ k⟮u₂⟯) hC₂.2.1
  obtain ⟨St₃, hV₃, hS₃, hcor₃, hC₃, hback₃⟩ :=
    exists_configuration_adjoin_gauss_of_corank_pos hFamExt hAxisExt hAxisFacts hTorELU hTorStab hB St₂ hS₂ (hcor₂ ▸ hc) hC₂ hr0 hr1 hG₁
  obtain ⟨u₀, St', t₀, j₀, hsd, hfix, hV', hS', hcor', M', A', Ψ', hC', hback⟩ :=
    exists_flowConfiguration_adjoin_one_preserving_tuple hStartM hFamExt hAxisExt hAxisFacts hTorELU hTorStab hrk p hB St₃ hS₃
      (by rw [hcor₃, hcor₂]; exact hc) hC₃
  let i₂ : Fin (j + 1 + 1) := Fin.castAdd 1 (Fin.natAdd j 0)
  let i₁ : Fin (j + 1 + 1) := Fin.natAdd (j + 1) 0
  have hT₂ : (Fin.append (Fin.append (Fin.append T ![u₂]) ![u₁]) ![u₀]) (Fin.castAdd 1 i₂) = u₂ := by simp [i₂]
  have hT₁ : (Fin.append (Fin.append (Fin.append T ![u₂]) ![u₁]) ![u₀]) (Fin.castAdd 1 i₁) = u₁ := by simp [i₁]
  have hi₂ : Fin.castAdd 1 i₂ ∈ St'.V := by
    rw [hV']
    refine Or.inl ⟨i₂, ?_, rfl⟩
    rw [hV₃]
    refine Or.inl ⟨Fin.natAdd j 0, ?_, rfl⟩
    rw [hV₂]
    exact Or.inr rfl
  have hi₁ : Fin.castAdd 1 i₁ ∈ St'.V := by
    rw [hV']
    refine Or.inl ⟨i₁, ?_, rfl⟩
    rw [hV₃]
    exact Or.inr rfl
  have hn₂ : ‖u₂‖₊ = 1 / 2 := by simpa [apply_eq_nnnorm] using hG₂.1 0
  have hu₂0 : u₂ ≠ 0 := by rintro rfl; simp at hn₂
  let ω : adjoinTuple K₀ (Fin.append (Fin.append (Fin.append T ![u₂]) ![u₁]) ![u₀]) := ⟨(Fin.append (Fin.append (Fin.append T ![u₂]) ![u₁]) ![u₀]) (Fin.castAdd 1 i₁) / (Fin.append (Fin.append (Fin.append T ![u₂]) ![u₁]) ![u₀]) (Fin.castAdd 1 i₂),
    IntermediateField.div_mem _ (mem_adjoinTuple K₀ _ _) (mem_adjoinTuple K₀ _ _)⟩
  have hω : (ω : Desingularization.AbsorbingWords.RealHahnSeries κ) = u₁ / u₂ := by simp only [ω, hT₁, hT₂]
  refine ⟨j + 1 + 1 + 1, _, n + 2 + 2 + 2, St', t₀, j₀, hsd, ⟨ω, fun P hP => ?_, fun t => ?_, ?_⟩, hS',
    hcor'.trans (hcor₃.trans hcor₂), M', A', Ψ', hC', fun h => hback₂ (hback₃ (hback h))⟩
  · have e : ((Polynomial.aeval ω P : adjoinTuple K₀ (Fin.append (Fin.append (Fin.append T ![u₂]) ![u₁]) ![u₀])) : Desingularization.AbsorbingWords.RealHahnSeries κ) = Polynomial.aeval (ω : Desingularization.AbsorbingWords.RealHahnSeries κ) P :=
      (Polynomial.aeval_algebraMap_apply (Desingularization.AbsorbingWords.RealHahnSeries κ) ω P).symm
    rw [e, hω]
    refine norm_aeval_div_eq_one (fun c hc => hB.triv c hc) hr0 ?_ hn₂ hG₁ P hP
    exact (le_sup_right : k⟮u₂⟯ ≤ M ⊔ k⟮u₂⟯) (IntermediateField.mem_adjoin_simple_self k u₂)
  · exact semi_div _ (St'.semi t _ hi₁) (St'.semi t _ hi₂) (by rw [hT₂]; exact hu₂0)
  · show (St'.family t₀).g (ω : Desingularization.AbsorbingWords.RealHahnSeries κ) = ω
    simp only [ω]
    rw [map_div₀, Fin.append_left, Fin.append_left, hfix, hfix]

end
end FlowStabilization
end Desingularization.SemistableReduction.FormalFlows
