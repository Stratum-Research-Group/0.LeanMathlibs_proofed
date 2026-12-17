import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.StandardCoordinateModel
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.TiltedTransfer
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications

theorem exists_gt_one {f g : ℝ≥0 → ℝ≥0} (hf : Continuous f) (hg : Continuous g) (h1 : f 1 < 1) (h2 : g 1 < 1) :
    ∃ H : ℝ≥0, 1 < H ∧ f H < 1 ∧ g H < 1 := by
  have e1 : ∀ᶠ H in nhds (1 : ℝ≥0), f H < 1 := hf.continuousAt.eventually_lt continuousAt_const h1
  have e2 : ∀ᶠ H in nhds (1 : ℝ≥0), g H < 1 := hg.continuousAt.eventually_lt continuousAt_const h2
  have e3 : ∀ᶠ H in nhdsWithin (1 : ℝ≥0) (Set.Ioi 1), (f H < 1 ∧ g H < 1) ∧ H ∈ Set.Ioi (1 : ℝ≥0) :=
    ((e1.and e2).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨H, h, h'⟩ := e3.exists
  exact ⟨H, h', h.1, h.2⟩

theorem tilt_of_inductionSteps (hNS : UniversalNearSupremum.{u}) (hSS : HasSharpSurjection.{u}) (hT2 : HausdorffProperty.{u}) (hAbhyankarProperty : AbhyankarProperty.{u}) (hEps : ApproximationProperty.{u})
    (hCo : HasCoordinates.{u}) (hB : HasReduction.{u}) (hCh : HasChartReduction.{u}) (hGS : AllHaveGoodSubfield.{u}) (hCmp : HasComparison.{u})
    (hSuff : IsSufficient.{u}) (hHS : HenselizationSandwich.{u}) (hHI : HenselizationInvariant.{u}) : tiltedTransfer.{u} := by
  intro p _ k _ _ Ω _ _ _ w _ hG K hK hth
  have hc : PositiveCharacteristic.IsCompleteValuation w := Tilting.MixedCharValuedField.complete (p := p)
  have hp : w (p : Ω) < 1 := Tilting.MixedCharValuedField.wp_lt
  obtain ⟨n₀, hn₀⟩ := LocalUniformization.localUniformization_compose_finite k K hK.1
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (hn₀.trans_lt (Cardinal.natCast_lt_aleph0))
  obtain ⟨E, hE1, hE2, -⟩ := exists_gt_one (f := fun E => (E ^ goodBasisConstant p n) ^ 2 * w (p : Ω)) (g := fun _ => 0)
    (by fun_prop) (by fun_prop) (by simpa using hp) (by simp)
  obtain ⟨τ, hτ⟩ := hNS p k Ω w hc hG hp K hK hth n hn E hE1
  choose s hs using hSS p k Ω w hG
  obtain ⟨LL, hLL⟩ := hT2 p k Ω w hG K n τ E hK hτ ⟨hE1, hE2⟩ (fun i => s (τ i)) (fun i => hs _)
  obtain ⟨Lf, hLf⟩ := hAbhyankarProperty p k Ω w hG K n τ E hK hτ ⟨hE1, hE2⟩ (fun i => s (τ i)) (fun i => hs _) LL hLL
  obtain ⟨H, hH1, hH2, hH3⟩ := exists_gt_one (f := fun H => ((H ^ 4) ^ goodBasisConstant p n) ^ 2 * w (p : Ω))
    (g := fun H => (H ^ 8) ^ 4 * w (p : Ω)) (by fun_prop) (by fun_prop) (by simpa using hp) (by simpa using hp)
  obtain ⟨Cf, hCf1, hCf2⟩ := hEps p (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (Tilting.tiltMaximalIdeal p w) (Tilting.tiltFieldValuation p w) (TiltOfAlgebraicClosure.tilt_isAlgClosedNontrivialCountableValued hG) Lf hLf.1 hLf.2.1 H⁻¹ (inv_lt_one_of_one_lt₀ hH1)
  have hS1 : ModelWithUniformizer p w (Tilting.tiltFieldValuation p w) (Tilting.untiltField p w) K n H LL Lf Cf :=
    ⟨hK, ⟨E, τ, fun i => s (τ i), hτ, ⟨hE1, hE2⟩, fun i => hs _, hLL⟩, hLf, ⟨⟨one_lt_pow₀ hH1 (by norm_num), hH2⟩, hH3⟩, hCf1, hCf2⟩
  have hcard : Fintype.card Cf.Index = n := by
    have h := Cf.dim_eq
    rw [hLf.2.2.2.2.1, hn] at h
    have h' : Cf.r + Cf.c + Cf.s = n := by exact_mod_cast h
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  let e : Fin n ≃ Cf.Index := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨τ₂, hτ₂⟩ := hCo p k Ω w hG K n H LL Lf Cf hS1 e
  have hgood := hB p k Ω w hG K n H LL Lf Cf hS1 e τ₂ hτ₂
  obtain ⟨θ, K', π, x0, C, hS2⟩ := hCh p k Ω w hG K n H LL Lf Cf hS1 e τ₂ hτ₂ hgood
  let τ₁ : Fin n → valuationRing w (K ⊔ k⟮θ⟯) := fun j => ⟨(τ₂ j : Ω), ⟨(le_sup_left : K ≤ K ⊔ k⟮θ⟯) (τ₂ j).2.1, (τ₂ j).2.2⟩⟩
  let τ' : Fin n → valuationRing w K' := fun j => ⟨(τ₂ j : Ω), ⟨hS2.mem' j, (τ₂ j).2.2⟩⟩
  have hg1 : IsGoodBasis w (H ^ 4) (K ⊔ k⟮θ⟯) τ₁ :=
    hGS p k Ω w hc hG hp K (K ⊔ k⟮θ⟯) n (H ^ 4) τ₂ τ₁ hgood hS2.vff1 hS2.sub (fun _ => rfl)
  have hg' : IsGoodBasis w (H ^ 4) K' τ' :=
    hGS p k Ω w hc hG hp K K' n (H ^ 4) τ₂ τ' hgood hS2.vff' (fun a ha => hS2.sub (hS2.le ha)) (fun _ => rfl)
  obtain ⟨LL', hLL'⟩ := hT2 p k Ω w hG (K ⊔ k⟮θ⟯) n τ₁ (H ^ 4) hS2.vff1 hg1 hS1.eta.1
    (fun i => s (τ₂ i)) (fun i => hs _)
  obtain ⟨KK, hKK⟩ := hT2 p k Ω w hG K' n τ' (H ^ 4) hS2.vff' hg' hS1.eta.1
    (fun i => s (τ₂ i)) (fun i => hs _)
  have heq : KK = LL' := hCmp p k Ω w hG K K' n H LL Lf Cf e τ₂ θ π x0 hS1 hτ₂ hS2
    (fun i => s (τ₂ i)) KK LL' (fun i => hs _) hKK hLL'
  have hsub : ((K ⊔ k⟮θ⟯ : IntermediateField k Ω) : Set Ω) ⊆ henselization w K' :=
    hSuff p k Ω w hG K' (K ⊔ k⟮θ⟯) n (H ^ 4) τ₁ (fun i => s (τ₂ i)) KK LL' hS2.le hg1 hS2.mem'
      (fun i => hs _) hKK hLL' heq
  have hh : henselization w K' = henselization w K :=
    (hHS p k Ω w hc hG hp K' (K ⊔ k⟮θ⟯) hS2.le hsub).symm.trans (hHS p k Ω w hc hG hp K (K ⊔ k⟮θ⟯) le_sup_left hS2.sub)
  obtain ⟨h1, h2⟩ := hHI p k Ω w hc hG hp K' K hh
  exact ⟨K', C, hS2.vff', hh, h1, h2⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications
