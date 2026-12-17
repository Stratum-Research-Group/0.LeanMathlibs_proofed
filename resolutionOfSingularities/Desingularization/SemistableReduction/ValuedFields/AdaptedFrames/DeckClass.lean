import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.QuotientMap
open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AnalyticFrame.QuotientPointTruncation

theorem deckClass_of_pointHom {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hPt : pointHom k p) (hTay : chartDatumTaylorExpansion k p .top) (hTop : MaximalExtensionProperties k p) (hL : Desingularization.SemistableReduction.RegularModels.GeometricFields.DenseOrbitProperty.{u}) :
    DeckClass k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hFr hsj Y _ hD0 hD F U hU D hDC
  have hP : polynomialHom Y.S hj := hPt K P v η hFr.vff hFr.thick hv n t j hj Y.S Y.T.big hFr.sep
  obtain ⟨hT1, hT2, hT3⟩ := hTay K P v η n t s j hj hv hFr hsj Y
  obtain ⟨hKj, -, -⟩ := hTop K P v η n t s j hj hv hFr hsj Y
  have hFrom := hU.some
  have hK : U.K' = Y.T.K' := hFrom.K'
  have hAA : (U.AA : Set P) = closure (Subring.closure ((Y.T.K' : Set P) ∪ Set.range η) : Set P) :=
    hFrom.AA
  have hcomp := completeSpace_of_inverseLimit Y
  have hgdelta : ∀ (δ' : U.AA ≃+* U.AA) (δ₁ : Fin j → series j P), Correspondence Y U δ' δ₁ → δ' ∈ D.Γ →
      ∀ (b : Fin n → P) (hb : ∀ m, ‖b m‖ < 1), (∀ m, b (Fin.castLE hj m) = constantCoeff (δ₁ m)) →
      ∃ g : P ≃+* P, (∀ x : P, x ≠ 0 → ‖g x - x‖ < ‖x‖) ∧
        (∀ h : Y.S.M, g (η h) = evalAt b (Y.S.Φ h)) ∧ (∀ x : Y.KKj, g x = evalAt b (Y.tayj x)) ∧
        ∀ c : U.AA, (c : P) ∈ U.K' → g c = δ' c := by
    intro δ' δ₁ hC hδ' b hb hbc
    obtain ⟨g, hg, hgx⟩ := exists_factor hL Y hb
    refine ⟨g, hg, factor_eta Y hT1 hT2 g b hgx, hgx, fun c hc => ?_⟩
    have hcK : (c : P) ∈ Y.KKj := Y.Kj_le (by rw [hKj, ← hK]; exact hc)
    rw [show (c : P) = ((⟨c, hcK⟩ : Y.KKj) : P) from rfl, hgx]
    exact factor_eq_delta Y U hK hKj hT3 δ' δ₁ hC (fun c hc => (D.base δ' hδ' c hc).1) b hbc c hc _ rfl
  have hDeckLift : ∀ δ ∈ D.Γ, ∃ (z : Fin (n - j) → P) (b : Fin n → P) (g : P ≃+* P),
      (∀ l, ‖z l‖ ≤ 1) ∧ (∀ m, ‖b m‖ < 1) ∧ (∀ h, evalAt z (Y.Hj.ex h) = evalAt b (Y.S.Φ h)) ∧
      (∀ x : P, x ≠ 0 → ‖g x - x‖ < ‖x‖) ∧ (∀ h : Y.S.M, g (η h) = evalAt b (Y.S.Φ h)) ∧
      (∀ x : Y.KKj, g x = evalAt b (Y.tayj x)) ∧ ∀ c : U.AA, (c : P) ∈ U.K' → g c = δ⁻¹ c := by
    intro δ hδ
    obtain ⟨δ₁, hdeck, hC, -⟩ := hDC.1 δ⁻¹ (D.Γ.inv_mem hδ)
    have hsame := hD.same δ₁ hdeck 0 (fun m => by simp)
    have e0 : (fun m => evalAt (0 : Fin j → P) (δ₁ m)) = fun m => constantCoeff (δ₁ m) :=
      funext fun m => eval_at_zero _
    rw [e0] at hsame
    have ha := hsame.1.2.1
    obtain ⟨z, hz, hzQ⟩ := point_of_block Y hsame
    obtain ⟨g, hg, hgη, hgx, hgK⟩ := hgdelta δ⁻¹ δ₁ hC (D.Γ.inv_mem hδ) _ (extendByZero_of_lt hj ha)
      (fun m => extendByZero_castLE hj _ m)
    exact ⟨z, _, g, hz, extendByZero_of_lt hj ha, hzQ, hg, hgη, hgx, hgK⟩
  have hMovedSet : ∀ δ ∈ D.Γ, ∀ (z : Fin (n - j) → P) (b : Fin n → P) (g : P ≃+* P),
      (∀ h, evalAt z (Y.Hj.ex h) = evalAt b (Y.S.Φ h)) → (∀ x : P, x ≠ 0 → ‖g x - x‖ < ‖x‖) →
      (∀ h : Y.S.M, g (η h) = evalAt b (Y.S.Φ h)) → (∀ c : U.AA, (c : P) ∈ U.K' → g c = δ⁻¹ c) →
      MovedSet U Y.Hj δ 0 z := by
    intro δ hδ z b g hzQ hg hgη hgK
    refine moves_of_factor U Y.Hj δ z g hg (fun h => (hgη h).trans (hzQ h).symm) (fun c hc => ?_)
      (D.iso δ hδ) (D.isInvariant δ hδ)
    rw [hgK _ (D.base δ hδ c hc).1]
    exact congrArg Subtype.val (δ.symm_apply_apply c)
  refine ⟨fun z hz hnear => ?_, fun δ hδ => ?_, fun δ hδ h00 => ?_⟩
  · obtain ⟨b, hb, hQ⟩ := hP.2.2 (quotientMap Y hz) hnear
    have hQ' : ∀ h, evalAt z (Y.Hj.ex h) = evalAt b (Y.S.Φ h) := hQ
    have hsame := sameBlock_of_point Y hP hz hb hQ'
    obtain ⟨δ₁, ⟨hdeck, hδa⟩, -⟩ := hD.ex 0 _ hsame
    obtain ⟨δ, hδΓ, hC, -⟩ := hDC.2 δ₁ hdeck
    obtain ⟨g, hg, hgη, -, hgK⟩ := hgdelta δ δ₁ hC hδΓ b hb (fun m => by
      rw [show b (Fin.castLE hj m) = evalAt 0 (δ₁ m) from congrFun hδa m, eval_at_zero])
    refine ⟨δ⁻¹, D.Γ.inv_mem hδΓ, moves_of_factor U Y.Hj δ⁻¹ z g hg (fun h => (hgη h).trans (hQ' h).symm)
      (fun c hc => ?_) (D.iso _ (D.Γ.inv_mem hδΓ)) (D.isInvariant _ (D.Γ.inv_mem hδΓ))⟩
    rw [hgK _ (D.base δ⁻¹ (D.Γ.inv_mem hδΓ) c hc).1]
    exact congrArg Subtype.val (δ.apply_symm_apply c)
  · obtain ⟨z, b, g, hz, hb, hzQ, hg, hgη, -, hgK⟩ := hDeckLift δ hδ
    refine ⟨z, hz, ?_, hMovedSet δ hδ z b g hzQ hg hgη hgK⟩
    have e : (fun h : Y.S.M => evalAt z (Y.Hj.ex h)) = fun h => evalAt b (Y.S.Φ h) := funext hzQ
    rw [e]; exact near_point Y hb
  · obtain ⟨z, b, g, hz, hb, hzQ, hg, hgη, hgx, hgK⟩ := hDeckLift δ hδ
    have hmz := hMovedSet δ hδ z b g hzQ hg hgη hgK
    have hmov : ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → Y.S.M), (∀ s, c s ∈ Y.Kj) →
        ‖∑ s, c s * η (h s)‖ ≤ 1 → ‖∑ s, c s * (evalAt z (Y.Hj.ex (h s)) - η (h s))‖ < 1 := by
      intro r c h hc hle
      have hcA : ∀ s, c s ∈ U.AA := fun s => by
        rw [← SetLike.mem_coe, hAA]
        exact subset_closure (Subring.subset_closure (Or.inl (by rw [← hKj]; exact hc s)))
      set cc : Fin r → U.AA := fun s => ⟨c s, hcA s⟩
      have hcK : ∀ s, (cc s : P) ∈ U.K' := fun s => by rw [hK, ← hKj]; exact hc s
      have m1 := hmz r cc h hcK hle
      have m2 := h00 r cc h hcK hle
      simp only [exists_zero] at m1 m2
      have e : ∑ s, c s * (evalAt z (Y.Hj.ex (h s)) - η (h s)) =
          (∑ s, (cc s : P) * evalAt z (Y.Hj.ex (h s)) - ∑ s, (δ (cc s) : P) * η (h s)) -
          (∑ s, (cc s : P) * η (h s) - ∑ s, (δ (cc s) : P) * η (h s)) := by
        simp only [cc, mul_sub, Finset.sum_sub_distrib]; ring
      rw [e]
      have := IsUltrametricDist.norm_add_le_max
        (∑ s, (cc s : P) * evalAt z (Y.Hj.ex (h s)) - ∑ s, (δ (cc s) : P) * η (h s))
        (-(∑ s, (cc s : P) * η (h s) - ∑ s, (δ (cc s) : P) * η (h s)))
      rw [norm_neg, ← sub_eq_add_neg] at this
      exact lt_of_le_of_lt this (max_lt m1 m2)
    have hzs := norm_small Y hT1 hT2 hT3 hz hmov
    obtain ⟨b₀, hb₀, hb₀0, hb₀Q⟩ := lies_over_point Y hzs
    have hbb : b = b₀ := hP.2.1 b b₀ hb hb₀ fun h => (hzQ h).symm.trans (hb₀Q h)
    have hfixK : ∀ c : U.AA, (c : P) ∈ Y.T.K' → δ c = c := by
      intro c hc'
      have hc : (c : P) ∈ U.K' := by rw [hK]; exact hc'
      have hcKj : (c : P) ∈ Y.Kj := by rw [hKj]; exact hc'
      have hcK : (c : P) ∈ Y.KKj := Y.Kj_le hcKj
      have e1 : g c = c := by
        rw [show (c : P) = ((⟨c, hcK⟩ : Y.KKj) : P) from rfl, hgx,
          eval_base hj b (hT3 ⟨c, hcK⟩ hcKj)]
        have : (fun m => b (Fin.castLE hj m)) = 0 := funext fun m => by rw [hbb, hb₀0]; rfl
        rw [this, eval_at_zero, constantCoeff_varChange, Y.tayj_c]
      have e2 : δ⁻¹ c = c := Subtype.ext ((hgK c hc).symm.trans e1)
      calc δ c = δ (δ⁻¹ c) := by rw [e2]
        _ = c := by simp
    exact eq_one_of_isInvariant U Y.T.K' hAA δ (D.iso δ hδ) (D.isInvariant δ hδ) hfixK

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
