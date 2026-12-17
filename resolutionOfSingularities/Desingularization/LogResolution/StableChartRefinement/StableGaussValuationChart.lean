import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.GaussExtensionOfAdjoinTuple
import Desingularization.LogResolution.ThickLocalUniformization.TwistTaylorSeries
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartCast
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem exists_gaussTuple_valuationChart_isStableAt [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hB : IsLargeHahnField k Ω) (hInd : StabilizingChartTheorem k Ω) (hAx : FormalFlowRadiusProperties k Ω) (hFE : FamiliesExtend k Ω) (hFormalFlowExtendsToGauss : FlowExtendsToGaussExtension k Ω)
    (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω) (hEssFiniteType : IsSmallFiniteTypeOverGround κg K₀)
    (hAI : AlgebraicIndependent K₀ T) (hLocalMonomialization : HasLocalMonomializationAtThick κg (normValuation Ω) K₀) (hFull : IsFull (normValuation Ω) (adjoinTuple K₀ T))
    (N : ℕ) (a : Fin N → Ω) (hN : 0 < N) (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1)
    (n : ℕ) (FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a) (hGrp : ∀ t, (FF t).HasGroupLaw) (hTor : ∀ i, ∃ t, (FF t).IsTorusAction K₀ T i)
    (m : ℕ) (flows : Fin m → FormalFlow (adjoinTuple K₀ T)) (hA0G : ∀ l, (flows l).IsAffineOver κg) (g : ℝ≥0) (hg : 1 < g)
    (A : Subalgebra k Ω) (hA : IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ T) A) (Ψ : Finset Ω) (hΨ : ∀ ψ ∈ Ψ, ψ ∈ adjoinTuple K₀ T ∧ ψ ≠ 0) :
    ∃ (b : Fin (m + 1) → Ω) (r : Fin (m + 1) → ℝ≥0) (A1 : Fin m → FormalFlow (adjoinTuple (adjoinTuple K₀ T) b))
      (Φ' : Fin n → AutomorphismFamily κg (adjoinTuple (adjoinTuple K₀ T) b) a) (τB : Fin (m + 1) → AutomorphismFamily κg (adjoinTuple (adjoinTuple K₀ T) b) a)
      (s : ℕ) (u' : Fin s → Ω) (c' : Fin s → ℝ≥0) (z : Fin m → Fin (j + (m + 1) + s))
      (C : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K₀ (Fin.append T b)) u'))
      (FF'' : Fin (n + m + (m + 1)) → AutomorphismFamily κg (adjoinTuple (adjoinTuple K₀ (Fin.append T b)) u') a),
      IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) a).val b r ∧ (∀ i, 0 < r i ∧ r i < 1) ∧
      (∀ l, r (Fin.castAdd 1 l) = (flows l).radius) ∧
      (∀ l, (flows l).IsExtensionTo le_sup_left (Set.range b) (A1 l) ∧ (A1 l).radius = (flows l).radius) ∧
      (∀ t, (∀ f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) a), (Φ' t).g f = (FF t).g f) ∧ (∀ i, (Φ' t).g (b i) = b i)) ∧
      (∀ i, (τB i).IsTorusAction (adjoinTuple K₀ T) b i) ∧
      IsSmallFiniteTypeOverGround κg (adjoinTuple (adjoinTuple K₀ T) b) ∧ IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) b).val a 1 ∧
      (∀ i, 0 < c' i ∧ c' i < 1) ∧ IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ (Fin.append T b)) a).val u' c' ∧
      C.HasMonomialDenominators ((A ⊔ Algebra.adjoin k (Set.range b)) ⊔ Algebra.adjoin k (Set.range u')) ∧
      (∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ) ∧ (∀ i, C.IsAdaptedMonomial (b i)) ∧ (∀ i, C.IsAdaptedMonomial (u' i)) ∧
      (∀ t, (∀ f ∈ adjoinTuple K₀ (Fin.append T b), (FF'' (Fin.castAdd (m + 1) (Fin.castAdd m t))).g f = (Φ' t).g f) ∧
        (∀ i, (FF'' (Fin.castAdd (m + 1) (Fin.castAdd m t))).g (u' i) = u' i) ∧
        IsStableAt κg C a (FF'' (Fin.castAdd (m + 1) (Fin.castAdd m t))).g) ∧
      (∀ i, (∀ f ∈ adjoinTuple K₀ (Fin.append T b), (FF'' (Fin.natAdd (n + m) i)).g f = (τB i).g f) ∧
        (∀ i', (FF'' (Fin.natAdd (n + m) i)).g (u' i') = u' i') ∧ IsStableAt κg C a (FF'' (Fin.natAdd (n + m) i)).g) ∧
      (∀ (Φ : AutomorphismFamily κg (adjoinTuple (adjoinTuple K₀ (Fin.append T b)) u') a) i, Φ.IsTorusAction (adjoinTuple K₀ (Fin.append T b)) u' i → IsStableAt κg C a Φ.g) ∧
      ∀ l, ‖Fin.append (Fin.append T b) u' (z l)‖₊ ≤ (flows l).cap ∧ ‖Fin.append (Fin.append T b) u' (z l)‖₊ < (flows l).radius * g ∧
        ((∃ l', z l = Fin.castAdd s (Fin.natAdd j (Fin.castAdd 1 l'))) ∨ ∃ i, z l = Fin.natAdd (j + (m + 1)) i) ∧
        ∀ A' : FormalFlow (adjoinTuple (adjoinTuple K₀ (Fin.append T b)) u'),
          (castExpansion (adjoinTuple_adjoinTuple K₀ T b) (A1 l)).IsExtensionTo le_sup_left (Set.range u') A' →
          ScaledCoeffsIntegral A' C (Fin.append (Fin.append T b) u' (z l)) ∧
          (‖Fin.append (Fin.append T b) u' (z l)‖₊ < (flows l).cap → ExistsScaledCoeffUnit A' C (Fin.append (Fin.append T b) u' (z l))) := by
  classical
  obtain ⟨b, r, A1, Φ', τB, hb, hr, hr1, hr2, hA1, hΦ', hτB, hGaKb, hGT', hEFb, hEb, hFb, hEFK, hEK⟩ :=
    exists_gaussExtension_adjoinTuple hB hAx hFE hFormalFlowExtendsToGauss K₀ j T hEssFiniteType hAI hLocalMonomialization hFull N a hN hGa n FF hTor m flows hA0G
  have hT' : adjoinTuple (adjoinTuple K₀ T) b = adjoinTuple K₀ (Fin.append T b) := adjoinTuple_adjoinTuple K₀ T b
  have castG : ∀ {L L' : IntermediateField k Ω} (h : L = L') (A : FormalFlow L), (castExpansion h A).IsAffineOver κg ↔ A.IsAffineOver κg := by
    intro L L' h A; subst h; rfl
  have hSmb : IsSmall (adjoinTuple K₀ (Fin.append T b)) := hT' ▸ hEFb.2
  have hbmem : ∀ i, b i ∈ adjoinTuple K₀ (Fin.append T b) := fun i => hT' ▸ apply_mem_adjoinTuple (adjoinTuple K₀ T) b i
  have hGa' : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ (Fin.append T b)).val a 1 := hT' ▸ hGaKb
  have hnb : ∀ i, ‖b i‖₊ = r i := fun i => hb.1 i
  obtain ⟨Axs, hAxs⟩ : ∃ Axs : Fin m → FormalFlow (adjoinTuple K₀ (Fin.append T b)), ∀ l, Axs l = castExpansion hT' (A1 l) :=
    ⟨_, fun _ => rfl⟩
  have hfixb : ∀ l i (f : adjoinTuple K₀ (Fin.append T b)), (f : Ω) = b i →
      (Axs l).τ f = PowerSeries.C f := fun l i f hf => by
    rw [hAxs]; exact castFlow_expansion_eq_C hT' (A1 l) ⟨b i, apply_mem_adjoinTuple _ b i⟩ f hf.symm ((hA1 l).1.2.2 _ ⟨i, rfl⟩)
  have hzth : ∀ l, ‖b (Fin.castAdd 1 l)‖₊ ≤ (Axs l).radius := fun l =>
    le_of_eq (by rw [hAxs, castFlow_radius, (hA1 l).2.1, ← hr1 l, hnb])
  have hAxF : ∀ l, ∃ Φ : AutomorphismFamily κg (adjoinTuple K₀ (Fin.append T b)) a,
      IsFlowFamily (Axs l) (b (Fin.castAdd 1 l)) ⟨0, hN⟩ Φ ∧ Φ.HasGroupLaw := fun l =>
    exists_isFlowFamily hB hAx (Axs l) (by rw [hAxs]; exact (castG hT' (A1 l)).2 (hA1 l).2.2.2) hSmb a ⟨0, hN⟩ hGa' (b (Fin.castAdd 1 l)) (hbmem _)
      (fun f hf => hfixb l _ f hf) (hzth l)
  choose axF haxF using hAxF
  obtain ⟨FFall, hF1, hF2, hF3⟩ : ∃ FFall : Fin (n + m + (m + 1)) → AutomorphismFamily κg (adjoinTuple K₀ (Fin.append T b)) a,
      (∀ t, FFall (Fin.castAdd (m + 1) (Fin.castAdd m t)) = FamilyFieldCast.castField hT' (Φ' t)) ∧
      (∀ l, FFall (Fin.castAdd (m + 1) (Fin.natAdd n l)) = axF l) ∧
      (∀ i, FFall (Fin.natAdd (n + m) i) = FamilyFieldCast.castField hT' (τB i)) :=
    ⟨Fin.append (Fin.append (fun t => FamilyFieldCast.castField hT' (Φ' t)) axF) (fun i => FamilyFieldCast.castField hT' (τB i)),
      fun t => by simp, fun l => by simp, fun i => by simp⟩
  have hgrp : ∀ t, (FFall t).HasGroupLaw := by
    intro t
    refine Fin.addCases (fun t => ?_) (fun i => ?_) t
    · refine Fin.addCases (fun t => ?_) (fun l => ?_) t
      · rw [hF1]; exact (castField_grp_iff hT' _).2 ((hΦ' t).2.2 (hGrp t))
      · rw [hF2]; exact (haxF l).2
    · rw [hF3]; exact (castField_grp_iff hT' _).2 (hτB i).2
  have htori : ∀ i, ∃ t, (FFall t).IsTorusAction K₀ (Fin.append T b) i := by
    intro i
    refine Fin.addCases (fun i0 => ?_) (fun i0 => ?_) i
    · obtain ⟨t0, ht0⟩ := hTor i0
      refine ⟨Fin.castAdd (m + 1) (Fin.castAdd m t0), ?_⟩
      rw [hF1]
      exact isTorus_append_left _ (FF t0).g ht0
        (fun f hf => by rw [FamilyFieldCast.castField_toAlgEquiv]; exact (hΦ' t0).1 f (Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros.mem_sharpClosure_of_mem (mem_adjoinTuple_of_mem _ a hf)))
        (fun i => by rw [FamilyFieldCast.castField_toAlgEquiv]; exact (hΦ' t0).2.1 i)
    · exact ⟨Fin.natAdd (n + m) i0, by rw [hF3]; exact isTorus_append_right _ i0 ((castField_isTorus_iff hT' _ _ _ _).2 (hτB i0).1)⟩
  have hisAx : ∀ l, IsFlowFamily (Axs l) (Fin.append T b (Fin.natAdd j (Fin.castAdd 1 l))) ⟨0, hN⟩
      (FFall (Fin.castAdd (m + 1) (Fin.natAdd n l))) := fun l => by
    rw [hF2]; simpa using (haxF l).1
  have hvn : ∀ l, ‖Fin.append T b (Fin.natAdd j (Fin.castAdd 1 l))‖₊ = (Axs l).radius := fun l => by
    rw [Fin.append_right, hnb, hr1, hAxs, castFlow_radius, (hA1 l).2.1]
  have hfv : ∀ l, ∀ i ∈ Set.range (fun l : Fin m => Fin.natAdd j (Fin.castAdd 1 l)),
      ∀ f : adjoinTuple K₀ (Fin.append T b), (f : Ω) = Fin.append T b i → (Axs l).τ f = PowerSeries.C f := by
    rintro l _ ⟨l', rfl⟩ f hf
    exact hfixb l _ f (by simpa using hf)
  have hsemi : ∀ t, ∀ i ∈ Set.range (fun l : Fin m => Fin.natAdd j (Fin.castAdd 1 l)),
      (FFall t).IsSemiInvariant (Fin.append T b i) := by
    rintro t _ ⟨l', rfl⟩
    simp only [Fin.append_right]
    refine Fin.addCases (fun t => ?_) (fun i => ?_) t
    · refine Fin.addCases (fun t => ?_) (fun l => ?_) t
      · rw [hF1]; exact semi_of_toAlgEquiv_apply_eq_self _ (by rw [FamilyFieldCast.castField_toAlgEquiv]; exact (hΦ' t).2.1 _)
      · rw [hF2]
        refine semi_of_toAlgEquiv_apply_eq_self _ (toAlgEquiv_apply_eq_of_isFlowFamily (f := ⟨b _, hbmem _⟩) (haxF l).1 ?_ (hfixb l _ _ rfl))
        show b _ ∈ (Axs l).Sg
        rw [hAxs, castFlow_localSubalgebra, (hA1 l).2.2.1]
        exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k (Set.range b) ≤ _) (Algebra.subset_adjoin ⟨_, rfl⟩))
    · rw [hF3]
      obtain ⟨l, -, hbb⟩ := (hτB i).1
      show ∃ χ ∈ adjoin k (Set.range a), (FamilyFieldCast.castField hT' (τB i)).g (b _) = b _ * χ
      rw [FamilyFieldCast.castField_toAlgEquiv, hbb]
      split_ifs
      · exact ⟨1 + a l, add_mem (one_mem _) (subset_adjoin k _ ⟨l, rfl⟩), rfl⟩
      · exact ⟨1, one_mem _, (mul_one _).symm⟩
  let St := mkOfFamiliesAndExpansions FFall hgrp htori m Axs (fun l => Fin.natAdd j (Fin.castAdd 1 l))
    (fun l => Fin.castAdd (m + 1) (Fin.natAdd n l)) (fun _ => ⟨0, hN⟩) hisAx hvn hfv hsemi
    (fun l => by rw [hAxs]; exact (castG hT' (A1 l)).2 (hA1 l).2.2.2)
  have hpos : ∀ i, 0 < Fin.append (fun i => ‖T i‖₊) r i := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact pos_iff_ne_zero.2 (by simpa using hAI.ne_zero i)
    · rw [Fin.append_right]; exact (hr i).1
  have hAI' : AlgebraicIndependent K₀ (Fin.append T b) :=
    Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.algebraicIndependent_of_isGaussTuple K₀ (fun z => z.2) Subtype.val_injective hGT' hpos
  have hRankOneFunctionField : IsValuedFunctionFieldOverGround κg (adjoinTuple K₀ (Fin.append T b)) :=
    of_mem_of_nnnorm_lt_one hB (hT' ▸ hEFb) (hbmem (Fin.natAdd m 0)) (by rw [hnb, hr2]; norm_num) (by rw [hnb, hr2]; norm_num)
  have hFull' : IsFull (normValuation Ω) (adjoinTuple K₀ (Fin.append T b)) := hT' ▸ hFb
  have htrM := trdeg_adjoinTuple_lt hSmb a
  have hA' : IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ (Fin.append T b)) (A ⊔ Algebra.adjoin k (Set.range b)) :=
    hT' ▸ adjoinTuple_sup_adjoin_of_nnnorm_le_one hB hA b (fun i => by rw [hnb]; exact (hr i).2.le)
  have hΨ' : ∀ ψ ∈ Ψ ∪ Finset.univ.image b, ψ ∈ adjoinTuple K₀ (Fin.append T b) ∧ ψ ≠ 0 := by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with h | h
    · exact ⟨hT' ▸ mem_adjoinTuple_of_mem _ b (hΨ ψ h).1, (hΨ ψ h).2⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      refine ⟨hbmem i, fun h0 => ?_⟩
      have := hnb i; rw [h0, nnnorm_zero] at this; exact (hr i).1.ne this
  obtain ⟨s, u', c', z, C, FF'', hc, hGu, hDen, hSΨ, hSu, -, hFam, hTorS, hAxes⟩ :=
    hInd κg p hB K₀ (j + (m + 1)) (Fin.append T b) hEssFiniteType hAI' hLocalMonomialization hRankOneFunctionField hFull' N a hN hGa' _ St
      (adjoinTuple (adjoinTuple K₀ (Fin.append T b)) a) le_rfl htrM g hg _ hA' _ hΨ'
  refine ⟨b, r, A1, Φ', τB, s, u', c', z, C, FF'', hb, hr, hr1, fun l => ⟨(hA1 l).1, (hA1 l).2.1⟩,
    fun t => ⟨(hΦ' t).1, (hΦ' t).2.1⟩, fun i => (hτB i).1, hEFb, hGaKb, hc, Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.isGaussTuple_mono le_sup_right hGu, hDen,
    fun ψ hψ => hSΨ ψ (Finset.mem_union_left _ hψ),
    fun i => hSΨ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))), hSu,
    fun t => ?_, fun i => ?_, hTorS, fun l => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hFam (Fin.castAdd (m + 1) (Fin.castAdd m t))
    refine ⟨fun f hf => (h1 f hf).trans ?_, h2, h3⟩
    show (FFall _).g f = _
    rw [hF1, FamilyFieldCast.castField_toAlgEquiv]
  · obtain ⟨h1, h2, h3⟩ := hFam (Fin.natAdd (n + m) i)
    refine ⟨fun f hf => (h1 f hf).trans ?_, h2, h3⟩
    show (FFall _).g f = _
    rw [hF3, FamilyFieldCast.castField_toAlgEquiv]
  · obtain ⟨h1, h2, -, h4, h5⟩ := hAxes l
    have hcap : (Axs l).cap = (flows l).cap := by rw [hAxs, castFlow_cap, (hA1 l).1.1]
    have hth : (Axs l).radius = (flows l).radius := by rw [hAxs, castFlow_radius, (hA1 l).2.1]
    refine ⟨hcap ▸ h1, hth ▸ h2, ?_, fun A' hA'' => ?_⟩
    · rcases h4 with ⟨_, ⟨l', rfl⟩, hz⟩ | h
      · exact Or.inl ⟨l', hz⟩
      · exact Or.inr h
    · obtain ⟨r1, r2⟩ := h5 A' (by show (Axs l).IsExtensionTo _ _ A'; rw [hAxs]; exact hA'')
      exact ⟨r1, fun h => r2 (hcap ▸ h)⟩

end ChartCast
end Desingularization.LogResolution.PushedBall
