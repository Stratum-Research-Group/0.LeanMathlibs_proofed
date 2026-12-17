import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ContinuityOfIsomorphisms
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [CompleteSpace P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p]
  {η : K →ₐ[k] P} {j n : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : ChartDatum p η t j hj .top) {U : UnitData k p η j} {F : OrthogonalFrame Y.T.toReductionSetting}
  (Fr : U.EquivData Y.T.toReductionSetting F) (D : DeckAction U)
  (hKj : Y.Kj = Y.T.K') (hw : IsAutomorphism Y.w)
  (hOnly : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → SupportedIn {m : Fin n | (m : ℕ) < j} (Y.tayj x))
  (hΦ : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
  (hηK : ∀ h : Y.S.M, η h ∈ Y.KKj)
  (hDC : DeckCorrespondence Y U D) (hDF : DeckTransformationProperties Y.S hj) (hB : ballHom Y.S hj) (hjac : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian (beta Y.S hj)))
  {h : P ≃ₐ[k] P} (hh : IsIsoOver (η.fieldRange : Set P) h) {H : U.OO ≃+* U.OO}
  {σ : Fin j → series j P} (hH : U.IsAction h H σ)

include Fr hKj hw hOnly hΦ hηK hDC hDF hB hjac hh hH in
theorem exists_deckTransformation_of_norm {δ : U.AA ≃+* U.AA} (hδ : δ ∈ D.Γ) :
    ∃ δ' ∈ D.Γ, D.d δ' ≤ D.d δ ∧ ∃ Δ Δ' : U.OO ≃+* U.OO, U.IsExtension δ Δ ∧ U.IsExtension δ' Δ' ∧
      ∀ f, Δ (H f) = H (Δ' f) := by
  obtain ⟨δ₁, hdeck, hcorr, -⟩ := hDC.1 δ hδ
  have hcond : ∀ h' : Y.S.M, h (η h') = evalAt (fun _ : Fin n => (0 : P)) (Y.S.Φ h') := by
    intro h'
    rw [evalAt_zero, Y.S.vc.const h']
    exact hh.2 _ ⟨h', rfl⟩
  obtain ⟨τ, hτA, hτ0', hτβ, hτB⟩ := hB h (fun _ => 0) hh.1 (fun m => by simp) hcond
  have hτ0 : ∀ m, constantCoeff (τ m) = 0 := fun m => hτ0' m
  set g := h.toRingEquiv
  have hg := isIso_inducedMap hh
  have hg' := isIso_inducedMap_symm hh
  set W : Automorphisms j P := mkAlgebra Y.w hw
  set Sg : Automorphisms j P := mkAlgebra σ hH.2.2.1
  set T : Automorphisms j P := mkAlgebra τ hτA
  set D1 : Automorphisms j P := mkAlgebra δ₁ hdeck.1
  have r2 := tau_apply_completion Y Fr hKj hw hOnly hΦ hηK hh hH hτA hτ0 hτβ hjac
  have hC1 := C_one Y Fr D hKj hw hOnly hδ hdeck.1 hcorr
  have hgamB : ∀ (d' : ℝ) (δ₀ : U.AA ≃+* U.AA) (h₀ : NormalizationDatum U d' δ₀) m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (galoisElement h₀ m) :=
    fun _ _ h₀ m => (gamma_isIntegral h₀ m).isBounded
  have hGm : (W * D1 * W⁻¹).1 = galoisElement (mvPolynomialOf D hδ) := by
    funext m
    calc (W * D1 * W⁻¹).1 m = comparison W⁻¹.1 (comparison δ₁ (Y.w m)) := rfl
      _ = comparison W⁻¹.1 (comparison W.1 (galoisElement (mvPolynomialOf D hδ) m)) := by rw [← hC1 m]; rfl
      _ = comparison (W * W⁻¹).1 (galoisElement (mvPolynomialOf D hδ) m) := (comp_mul_automorphism W W⁻¹ (hgamB _ _ _ m)).symm
      _ = galoisElement (mvPolynomialOf D hδ) m := by rw [mul_inv_cancel]; exact comp_X_eq_self _
  have hβb : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (beta Y.S hj m) := fun m => by
    rw [beta_eq Y Fr hKj hw hOnly hΦ hηK m]
    obtain ⟨ρ, h0, h1, ha⟩ := isAdmissible_of_isAutomorphism hw
    exact hasBoundedCoeffs_comp ha h0 h1.le (hasBoundedCoeffs_taylor U _)
  have h1 : ∀ m, comparison τ ((T⁻¹).1 m) = X m := fun m => by
    have := congrArg (fun a : Automorphisms j P => a.1 m) (inv_mul_cancel T); exact this
  have h2 : ∀ m, comparison (T⁻¹).1 (τ m) = X m := fun m => by
    have := congrArg (fun a : Automorphisms j P => a.1 m) (mul_inv_cancel T); exact this
  have hW1 : ∀ (r : ℕ) (c : Fin r → series j P), (∀ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (c s)) → ∀ hs : Fin r → Y.S.M,
      chartWeight Y.S hj c hs = ⨆ a : {a : Fin j → P // IsInDomain a}, blockBound Y.S hj a.1 (fun s => evalAt a.1 (c s)) hs :=
    fun r c hc hs => weightNorm_eq_iSup Y.S hj U.big c hc hs (fun s => isBounded_phi Y (hs s) hΦ hηK)
  set D1' : Automorphisms j P := inducedHom g.symm hg' (T⁻¹ * D1 * T)
  have hdeck' : IsDeckTransformation Y.S hj D1'.1 :=
    isDeckTransformation_conj Y.S hj U.big h hh.1 τ (T⁻¹).1 hτA (T⁻¹).2 hτ0 h1 h2 hβb hτβ hτB δ₁ hdeck
      (hDF.same δ₁ hdeck) hW1
  obtain ⟨δ', hδ', hcorr', -⟩ := hDC.2 D1'.1 hdeck'
  set G' : Automorphisms j P := inducedHom g.symm hg' (Sg * (W * D1 * W⁻¹) * Sg⁻¹)
  have hconj : G' * W = W * D1' := conj_eq_self g hg hg' W Sg T D1 r2
  have hC1' := C_one Y Fr D hKj hw hOnly hδ' hdeck'.1 hcorr'
  have hgam' : galoisElement (mvPolynomialOf D hδ') = G'.1 := by
    funext m
    calc galoisElement (mvPolynomialOf D hδ') m = comparison (W * W⁻¹).1 (galoisElement (mvPolynomialOf D hδ') m) := by
          rw [mul_inv_cancel]; exact (comp_X_eq_self _).symm
      _ = comparison W⁻¹.1 (comparison W.1 (galoisElement (mvPolynomialOf D hδ') m)) := comp_mul_automorphism W W⁻¹ (hgamB _ _ _ m)
      _ = comparison W⁻¹.1 (comparison D1'.1 (W.1 m)) := by
          change _ = comparison W⁻¹.1 (comparison D1'.1 (Y.w m)); rw [← hC1' m]; rfl
      _ = ((W * D1') * W⁻¹).1 m := rfl
      _ = ((G' * W) * W⁻¹).1 m := by rw [hconj]
      _ = G'.1 m := by rw [mul_inv_cancel_right]
  have hd0 := (D.d_lt δ hδ).1
  have hdd : D.d δ' ≤ D.d δ := by
    refine (D.d_eq δ' hδ' _ hd0).2 fun i y hy => ?_
    have hy' : y = residueFieldAlgebra U (U.u i) := Subtype.ext hy
    have hc : constantCoeff (galoisElement (mvPolynomialOf D hδ') i) = (δ' y : P) - y := by
      rw [galoisElement, map_sub, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
        coeff_zero_eq_constantCoeff_apply, U.taylorExpansion_coeff, coeff_zero_eq_constantCoeff_apply, constantCoeff_C,
        delta_coe, hy']; rfl
    rw [← hc, hgam']
    have hSZ : zeroLocus Sg⁻¹ := stabilizer_inv hH.2.2.2.1
    have hA : IsAdmissible (D.d δ) σ := fun m => ⟨(hH.2.2.1.1 m).1, by rw [hH.2.2.2.1 m, norm_zero]; exact hd0⟩
    have hgA : IsAdmissible (D.d δ) (galoisElement (mvPolynomialOf D hδ)) := gamma_isAdmissible (mvPolynomialOf D hδ)
    calc ‖constantCoeff (G'.1 i)‖
        = ‖constantCoeff ((Sg * (W * D1 * W⁻¹) * Sg⁻¹).1 i)‖ := by
          show ‖constantCoeff (map (g.symm : P →+* P) _)‖ = _
          rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
          exact hg' _
      _ = ‖constantCoeff (comparison (galoisElement (mvPolynomialOf D hδ)) (σ i))‖ := by
          have e1 : (Sg * (W * D1 * W⁻¹) * Sg⁻¹).1 i = comparison Sg⁻¹.1 (comparison (W * D1 * W⁻¹).1 (σ i)) := rfl
          have hb : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (comparison (W * D1 * W⁻¹).1 (σ i)) :=
            (show Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded ((Sg * (W * D1 * W⁻¹)).1 i) from ((Sg * (W * D1 * W⁻¹)).2.1 i).1.isBounded)
          rw [e1, const_comp_automorphism _ hSZ hb, hGm]
      _ = ‖evalAt (fun m => constantCoeff (galoisElement (mvPolynomialOf D hδ) m)) (σ i)‖ := by
          rw [const_comp hgA hd0 (D.d_lt δ hδ).2 (hH.2.2.1.1 i).1.isBounded]
      _ ≤ D.d δ := norm_evalAt_le hA hd0 (D.d_lt δ hδ).2.le (fun m => (hgA m).2) i
  obtain ⟨Δ, hΔ, hΔO, hΔc⟩ := ext_of_mem D hδ
  obtain ⟨Δ₂, hΔ₂, hΔ₂O, hΔ₂c⟩ := ext_of_mem D hδ'
  have hHc : Continuous H := continuous_of_isIso (H : U.OO →+* U.OO) hH.1
  have hHs : ∀ x, ‖H.symm x‖ = ‖x‖ := fun x => by
    have := hH.1 (H.symm x); rw [RingEquiv.apply_symm_apply] at this; exact this.symm
  have hHsc : Continuous H.symm := continuous_of_isIso (H.symm : U.OO →+* U.OO) hHs
  set Δ' : U.OO ≃+* U.OO := H.trans (Δ.trans H.symm)
  have hΔ'c : Continuous (Δ' : U.OO →+* U.OO) := hHsc.comp (hΔc.comp hHc)
  have hN2 : ∀ f : U.O, comparison σ (map (h : P →+* P) (comparison G'.1 f)) =
      comparison (galoisElement (mvPolynomialOf D hδ)) (comparison σ (map (h : P →+* P) f)) := by
    intro f
    have hf := hasBoundedCoeffs_valuationRing U f
    obtain ⟨ρ, h0, h1', ha⟩ := isAdmissible_of_isAutomorphism G'.2
    rw [map_comp (h : P →+* P) hh.1 ha h0 h1' hf]
    have e : inducedHom g hg G' = Sg * (W * D1 * W⁻¹) * Sg⁻¹ := inducedMap_symm g.symm hg' hg _
    change comparison Sg.1 (comparison (inducedHom g hg G').1 (map (h : P →+* P) f)) = _
    rw [e, ← comp_mul_automorphism _ Sg (isBounded_map _ hh.1 hf), inv_mul_cancel_right,
      comp_mul_automorphism _ _ (isBounded_map _ hh.1 hf), hGm]
    rfl
  have heq : ∀ x, (Δ' : U.OO →+* U.OO) x = (Δ₂ : U.OO →+* U.OO) x := by
    refine denseRange_eq (Δ' : U.OO →+* U.OO) Δ₂ hΔ'c hΔ₂c (fun f => ?_) (fun g' => ?_)
    · set f₁ : U.O := ⟨_, isBounded_subst_map hh.1 hH.2.2.1 hH.2.2.2.1 f⟩
      have e1 : H (U.jO f) = U.jO f₁ := hH.2.2.2.2 f f₁ rfl
      set f₂ : U.O := normMap (mvPolynomialOf D hδ') f
      set f₃ : U.O := ⟨_, isBounded_subst_map hh.1 hH.2.2.1 hH.2.2.2.1 f₂⟩
      have e2 : H (U.jO f₂) = U.jO f₃ := hH.2.2.2.2 f₂ f₃ rfl
      have e3 : normMap (mvPolynomialOf D hδ) f₁ = f₃ := by
        apply Subtype.ext
        rw [normMap_coe]
        show comparison (galoisElement (mvPolynomialOf D hδ)) (subst σ (map (h : P →+* P) (f : series j P))) =
          subst σ (map (h : P →+* P) (comparison (galoisElement (mvPolynomialOf D hδ')) (f : series j P)))
        rw [← comp_eq_subst hH.2.2.2.1, ← comp_eq_subst hH.2.2.2.1, hgam']
        exact (hN2 f).symm
      show H.symm (Δ (H (U.jO f))) = Δ₂ (U.jO f)
      rw [e1, hΔO, e3, ← e2, RingEquiv.symm_apply_apply, hΔ₂O]
    · show H.symm (Δ (H (U.jA ⟨η g', U.hL g'⟩))) = Δ₂ (U.jA ⟨η g', U.hL g'⟩)
      rw [hH.2.1 g', hΔ.2.1, D.isInvariant δ hδ g', hΔ₂.2.1, D.isInvariant δ' hδ' g']
      exact (RingEquiv.symm_apply_eq H).2 (hH.2.1 g').symm
  have hE : Δ' = Δ₂ := RingEquiv.ext heq
  refine ⟨δ', hδ', hdd, Δ, Δ', hΔ, by rw [hE]; exact hΔ₂, fun f => ?_⟩
  show Δ (H f) = H (H.symm (Δ (H f)))
  rw [RingEquiv.apply_symm_apply]

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
