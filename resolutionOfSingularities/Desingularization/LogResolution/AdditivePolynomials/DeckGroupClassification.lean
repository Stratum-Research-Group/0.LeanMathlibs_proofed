import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AdditivePolynomials.IsometryFixingGenerators
import Desingularization.LogResolution.SphericallyCompleteFields.ResidueFieldCardinality
import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation

theorem deckGroupActionClassifiesBlock_of_taylorProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hPt : IsometriesPermuteFibersOfSeparatingBasis k p) (hTay : TaylorProperties k p .top) (hTop : WholeLevelProperties k p) (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) :
    DeckGroupActionClassifiesBlock k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hFr hsj Y hsF heF hkap _ hD0 hD F U hU D hDC
  have hP : IsometriesPermuteFibers Y.S hj := hPt K P v G η hFr.vff hFr.thick hv (Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y) n t j hj Y.S Y.T.big
      (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hFr)
  obtain ⟨hT1, hT2, hT3⟩ := hTay K P v G η n t s e' j hj hv hFr hsj Y hsF heF hkap
  obtain ⟨hKj, -, -⟩ := hTop K P v G η n t s e' j hj hv hFr hsj Y hsF heF hkap
  have hFrom := hU.some
  have hK : U.K' = Y.T.K' := hFrom.K'
  have hAA : (U.AA : Set P) = closure (Subring.closure ((Y.T.K' : Set P) ∪ Set.range η) : Set P) :=
    hFrom.AA
  have hcomp := completeSpace_of_descentLevel Y
  have hgdelta : ∀ (δ' : U.AA ≃+* U.AA) (δ₁ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), IsTaylorExpansionOfDeck Y U δ' δ₁ → δ' ∈ D.Γ →
      ∀ (b : Fin n → P) (hb : ∀ m, ‖b m‖ < 1), (∀ m, b (Fin.castLE hj m) = constantCoeff (δ₁ m)) →
      ∃ g : P ≃+* P, (∀ x : P, x ≠ 0 → ‖g x - x‖ < ‖x‖) ∧
        (∀ h : Y.S.M, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h)) ∧ (∀ x : Y.KKj, g x = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.tayj x)) ∧
        ∀ c : U.AA, (c : P) ∈ U.K' → g c = δ' c := by
    intro δ' δ₁ hC hδ' b hb hbc
    obtain ⟨g, hg, hgx⟩ := exists_ringEquiv_eq_evalTsum_taylorCompleted hL Y hb
    refine ⟨g, hg, map_eq_evalTsum_seriesMap Y hT1 hT2 g b hgx, hgx, fun c hc => ?_⟩
    have hcK : (c : P) ∈ Y.KKj := Y.Kj_le (by rw [hKj, ← hK]; exact hc)
    rw [show (c : P) = ((⟨c, hcK⟩ : Y.KKj) : P) from rfl, hgx]
    exact evalTsum_taylorCompleted_eq_of_isTaylorExpansionOfDeck Y U hK hKj hT3 δ' δ₁ hC (fun c hc => (D.base δ' hδ' c hc).1) b hbc c hc _ rfl
  have hGammaRealized : ∀ δ ∈ D.Γ, ∃ (z : Fin (n - j) → P) (b : Fin n → P) (g : P ≃+* P),
      (∀ l, ‖z l‖ ≤ 1) ∧ (∀ m, ‖b m‖ < 1) ∧ (∀ h, Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h)) ∧
      (∀ x : P, x ≠ 0 → ‖g x - x‖ < ‖x‖) ∧ (∀ h : Y.S.M, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h)) ∧
      (∀ x : Y.KKj, g x = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.tayj x)) ∧ ∀ c : U.AA, (c : P) ∈ U.K' → g c = δ⁻¹ c := by
    intro δ hδ
    obtain ⟨δ₁, hdeck, hC, -⟩ := hDC.1 δ⁻¹ (D.Γ.inv_mem hδ)
    have hsame := hD.same δ₁ hdeck 0 (fun m => by simp)
    have e0 : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (δ₁ m)) = fun m => constantCoeff (δ₁ m) :=
      funext fun m => Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation.evalTsum_zero _
    rw [e0] at hsame
    have ha := hsame.1.2.1
    obtain ⟨z, hz, hzQ⟩ := exists_evalTsum_expansion_eq_of_sameBlock Y hsame
    obtain ⟨g, hg, hgη, hgx, hgK⟩ := hgdelta δ⁻¹ δ₁ hC (D.Γ.inv_mem hδ) _ (norm_extend_zero_lt_one hj ha)
      (fun m => extend_zero_castLE hj _ m)
    exact ⟨z, _, g, hz, norm_extend_zero_lt_one hj ha, hzQ, hg, hgη, hgx, hgK⟩
  have mov2 : ∀ δ ∈ D.Γ, ∀ (z : Fin (n - j) → P) (b : Fin n → P) (g : P ≃+* P),
      (∀ h, Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h)) → (∀ x : P, x ≠ 0 → ‖g x - x‖ < ‖x‖) →
      (∀ h : Y.S.M, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h)) → (∀ c : U.AA, (c : P) ∈ U.K' → g c = δ⁻¹ c) →
      ResiduePointMovedBy U Y.Hj δ 0 z := by
    intro δ hδ z b g hzQ hg hgη hgK
    refine residuePointMovedBy_of_ringEquiv U Y.Hj δ z g hg (fun h => (hgη h).trans (hzQ h).symm) (fun c hc => ?_)
      (D.iso δ hδ) (D.fixes_embedding δ hδ)
    rw [hgK _ (D.base δ hδ c hc).1]
    exact congrArg Subtype.val (δ.symm_apply_apply c)
  refine ⟨fun z hz hnear => ?_, fun δ hδ => ?_, fun δ hδ h00 => ?_⟩
  · obtain ⟨b, hb, hQ⟩ := hP.2.2 (Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation.evalAlgHom Y hz) hnear
    have hQ' : ∀ h, Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h) := hQ
    have hsame := sameBlock_of_evalTsum_eq Y hP hz hb hQ'
    obtain ⟨δ₁, ⟨hdeck, hδa⟩, -⟩ := hD.ex 0 _ hsame
    obtain ⟨δ, hδΓ, hC, -⟩ := hDC.2 δ₁ hdeck
    obtain ⟨g, hg, hgη, -, hgK⟩ := hgdelta δ δ₁ hC hδΓ b hb (fun m => by
      rw [show b (Fin.castLE hj m) = Desingularization.NonarchimedeanAnalysis.evalTsum 0 (δ₁ m) from congrFun hδa m, Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation.evalTsum_zero])
    refine ⟨δ⁻¹, D.Γ.inv_mem hδΓ, residuePointMovedBy_of_ringEquiv U Y.Hj δ⁻¹ z g hg (fun h => (hgη h).trans (hQ' h).symm)
      (fun c hc => ?_) (D.iso _ (D.Γ.inv_mem hδΓ)) (D.fixes_embedding _ (D.Γ.inv_mem hδΓ))⟩
    rw [hgK _ (D.base δ⁻¹ (D.Γ.inv_mem hδΓ) c hc).1]
    exact congrArg Subtype.val (δ.apply_symm_apply c)
  · obtain ⟨z, b, g, hz, hb, hzQ, hg, hgη, -, hgK⟩ := hGammaRealized δ hδ
    refine ⟨z, hz, ?_, mov2 δ hδ z b g hzQ hg hgη hgK⟩
    have e : (fun h : Y.S.M => Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h)) = fun h => Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h) := funext hzQ
    rw [e]; exact distLtOne_evalTsum_seriesMap Y hb
  · obtain ⟨z, b, g, hz, hb, hzQ, hg, hgη, hgx, hgK⟩ := hGammaRealized δ hδ
    have hmz := mov2 δ hδ z b g hzQ hg hgη hgK
    have hmov : ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → Y.S.M), (∀ s, c s ∈ Y.Kj) →
        ‖∑ s, c s * η (h s)‖ ≤ 1 → ‖∑ s, c s * (Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex (h s)) - η (h s))‖ < 1 := by
      intro r c h hc hle
      have hcA : ∀ s, c s ∈ U.AA := fun s => by
        rw [← SetLike.mem_coe, hAA]
        exact subset_closure (Subring.subset_closure (Or.inl (by rw [← hKj]; exact hc s)))
      set cc : Fin r → U.AA := fun s => ⟨c s, hcA s⟩
      have hcK : ∀ s, (cc s : P) ∈ U.K' := fun s => by rw [hK, ← hKj]; exact hc s
      have m1 := hmz r cc h hcK hle
      have m2 := h00 r cc h hcK hle
      simp only [evalTsum_zero_expansion] at m1 m2
      have e : ∑ s, c s * (Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex (h s)) - η (h s)) =
          (∑ s, (cc s : P) * Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex (h s)) - ∑ s, (δ (cc s) : P) * η (h s)) -
          (∑ s, (cc s : P) * η (h s) - ∑ s, (δ (cc s) : P) * η (h s)) := by
        simp only [cc, mul_sub, Finset.sum_sub_distrib]; ring
      rw [e]
      have := IsUltrametricDist.norm_add_le_max
        (∑ s, (cc s : P) * Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex (h s)) - ∑ s, (δ (cc s) : P) * η (h s))
        (-(∑ s, (cc s : P) * η (h s) - ∑ s, (δ (cc s) : P) * η (h s)))
      rw [norm_neg, ← sub_eq_add_neg] at this
      exact lt_of_le_of_lt this (max_lt m1 m2)
    have hzs := norm_lt_one_of_norm_sum_mul_evalTsum_sub_lt_one Y hT1 hT2 hT3 hz hmov
    obtain ⟨b₀, hb₀, hb₀0, hb₀Q⟩ := exists_evalTsum_expansion_eq_evalTsum_seriesMap Y hzs
    have hbb : b = b₀ := hP.2.1 b b₀ hb hb₀ fun h => (hzQ h).symm.trans (hb₀Q h)
    have hfixK : ∀ c : U.AA, (c : P) ∈ Y.T.K' → δ c = c := by
      intro c hc'
      have hc : (c : P) ∈ U.K' := by rw [hK]; exact hc'
      have hcKj : (c : P) ∈ Y.Kj := by rw [hKj]; exact hc'
      have hcK : (c : P) ∈ Y.KKj := Y.Kj_le hcKj
      have e1 : g c = c := by
        rw [show (c : P) = ((⟨c, hcK⟩ : Y.KKj) : P) from rfl, hgx,
          evalTsum_eq_fiberCoeff_of_varsSubset hj b (hT3 ⟨c, hcK⟩ hcKj)]
        have : (fun m => b (Fin.castLE hj m)) = 0 := funext fun m => by rw [hbb, hb₀0]; rfl
        rw [this, Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation.evalTsum_zero, constantCoeff_fiberCoeff, Y.tayj_c]
      have e2 : δ⁻¹ c = c := Subtype.ext ((hgK c hc).symm.trans e1)
      calc δ c = δ (δ⁻¹ c) := by rw [e2]
        _ = c := by simp
    exact eq_one_of_isometric_of_fixes_generators U Y.T.K' hAA δ (D.iso δ hδ) (D.fixes_embedding δ hδ) hfixK

end Desingularization.LogResolution.AnalyticFrames
