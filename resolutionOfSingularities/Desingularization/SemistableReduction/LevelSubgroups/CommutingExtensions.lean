import Desingularization.SemistableReduction.LevelSubgroups.ContinuityOfIsometries
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.CloseSubgroup
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames Desingularization.PolydiscAutomorphisms Desingularization.SemistableReduction.AffinoidFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [CompleteSpace P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p]
  {η : K →ₐ[k] P} {j n : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : LevelData p η t j hj .top) {U : FrameSetting k p η j} {F : OrthonormalFlagFrame Y.T.toTangentSetting}
  (Fr : U.DerivedFrom Y.T.toTangentSetting F) (D : DeckGroupAction U)
  (hKj : Y.Kj = Y.T.K') (hw : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism Y.w)
  (hOnly : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
  (hΦ : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
  (hηK : ∀ h : Y.S.M, η h ∈ Y.KKj)
  (hDC : CorrespondsToDecks Y U D) (hDF : DeckProperties Y.S hj) (hB : IsFiberTransitiveUnderIsometries Y.S hj) (hjac : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap Y.S hj)))
  {h : P ≃ₐ[k] P} (hh : IsIsometryFixing (η.fieldRange : Set P) h) {H : U.OO ≃+* U.OO}
  {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hH : U.IsInducedAction h H σ)

include Fr hKj hw hOnly hΦ hηK hDC hDF hB hjac hh hH in
theorem exists_mem_group_displacement_le_extends_comm {δ : U.AA ≃+* U.AA} (hδ : δ ∈ D.Γ) :
    ∃ δ' ∈ D.Γ, D.d δ' ≤ D.d δ ∧ ∃ Δ Δ' : U.OO ≃+* U.OO, U.IsContractingExtension δ Δ ∧ U.IsContractingExtension δ' Δ' ∧
      ∀ f, Δ (H f) = H (Δ' f) := by
  obtain ⟨δ₁, hdeck, hcorr, -⟩ := hDC.1 δ hδ
  have hcond : ∀ h' : Y.S.M, h (η h') = Desingularization.NonarchimedeanAnalysis.evalTsum (fun _ : Fin n => (0 : P)) (Y.S.Φ h') := by
    intro h'
    rw [Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.evalTsum_zero, Y.S.vc.const h']
    exact hh.2 _ ⟨h', rfl⟩
  obtain ⟨τ, hτA, hτ0', hτβ, hτB⟩ := hB h (fun _ => 0) hh.1 (fun m => by simp) hcond
  have hτ0 : ∀ m, constantCoeff (τ m) = 0 := fun m => hτ0' m
  set g := h.toRingEquiv
  have hg := norm_apply_of_isIsometryFixing hh
  have hg' := norm_symm_apply_of_isIsometryFixing hh
  set W : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P := mkAut Y.w hw
  set Sg : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P := mkAut σ hH.2.2.1
  set T : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P := mkAut τ hτA
  set D1 : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P := mkAut δ₁ hdeck.1
  have r2 := mul_conj_levelSeries_eq_one Y Fr hKj hw hOnly hΦ hηK hh hH hτA hτ0 hτβ hjac
  have hC1 := subst_levelSeries_substitutionSeries Y Fr D hKj hw hOnly hδ hdeck.1 hcorr
  have hgamB : ∀ (d' : ℝ) (δ₀ : U.AA ≃+* U.AA) (h₀ : MovesByAtMost U d' δ₀) m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (substitutionSeries h₀ m) :=
    fun _ _ h₀ m => (substitutionSeries_isIntegral h₀ m).hasBoundedCoeffs
  have hGm : (W * D1 * W⁻¹).1 = substitutionSeries (movesByAtMost_displacement_of_mem D hδ) := by
    funext m
    calc (W * D1 * W⁻¹).1 m = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W⁻¹.1 (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₁ (Y.w m)) := rfl
      _ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W⁻¹.1 (Desingularization.NonarchimedeanAnalysis.Polydisc.comp W.1 (substitutionSeries (movesByAtMost_displacement_of_mem D hδ) m)) := by rw [← hC1 m]; rfl
      _ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (W * W⁻¹).1 (substitutionSeries (movesByAtMost_displacement_of_mem D hδ) m) := (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.comp_unitPolydiscAut_mul W W⁻¹ (hgamB _ _ _ m)).symm
      _ = substitutionSeries (movesByAtMost_displacement_of_mem D hδ) m := by rw [mul_inv_cancel]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap Y.S hj m) := fun m => by
    rw [baseMap_eq_subst_levelSeries Y Fr hKj hw hOnly hΦ hηK m]
    obtain ⟨ρ, h0, h1, ha⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hw
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp ha h0 h1.le (isBounded_taylor U _)
  have h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ ((T⁻¹).1 m) = X m := fun m => by
    have := congrArg (fun a : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P => a.1 m) (inv_mul_cancel T); exact this
  have h2 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (T⁻¹).1 (τ m) = X m := fun m => by
    have := congrArg (fun a : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P => a.1 m) (mul_inv_cancel T); exact this
  have hW1 : ∀ (r : ℕ) (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s)) → ∀ hs : Fin r → Y.S.M,
      tensorSupNorm Y.S hj c hs = ⨆ a : {a : Fin j → P // Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a}, fiberCombinationSupNorm Y.S hj a.1 (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum a.1 (c s)) hs :=
    fun r c hc hs => tensorSupNorm_eq_iSup_fiberNorm Y.S hj U.big c hc hs (fun s => isBdd_embedding Y (hs s) hΦ hηK)
  set D1' : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P := Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g.symm hg' (T⁻¹ * D1 * T)
  have hdeck' : IsDeckTransformation Y.S hj D1'.1 :=
    isDeckTransformation_conj Y.S hj U.big h hh.1 τ (T⁻¹).1 hτA (T⁻¹).2 hτ0 h1 h2 hβb hτβ hτB δ₁ hdeck
      (hDF.same δ₁ hdeck) hW1
  obtain ⟨δ', hδ', hcorr', -⟩ := hDC.2 D1'.1 hdeck'
  set G' : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P := Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g.symm hg' (Sg * (W * D1 * W⁻¹) * Sg⁻¹)
  have hconj : G' * W = W * D1' := map_conj_mul_eq_mul_map_conj g hg hg' W Sg T D1 r2
  have hC1' := subst_levelSeries_substitutionSeries Y Fr D hKj hw hOnly hδ' hdeck'.1 hcorr'
  have hgam' : substitutionSeries (movesByAtMost_displacement_of_mem D hδ') = G'.1 := by
    funext m
    calc substitutionSeries (movesByAtMost_displacement_of_mem D hδ') m = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (W * W⁻¹).1 (substitutionSeries (movesByAtMost_displacement_of_mem D hδ') m) := by
          rw [mul_inv_cancel]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _).symm
      _ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W⁻¹.1 (Desingularization.NonarchimedeanAnalysis.Polydisc.comp W.1 (substitutionSeries (movesByAtMost_displacement_of_mem D hδ') m)) := Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.comp_unitPolydiscAut_mul W W⁻¹ (hgamB _ _ _ m)
      _ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W⁻¹.1 (Desingularization.NonarchimedeanAnalysis.Polydisc.comp D1'.1 (W.1 m)) := by
          change _ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W⁻¹.1 (Desingularization.NonarchimedeanAnalysis.Polydisc.comp D1'.1 (Y.w m)); rw [← hC1' m]; rfl
      _ = ((W * D1') * W⁻¹).1 m := rfl
      _ = ((G' * W) * W⁻¹).1 m := by rw [hconj]
      _ = G'.1 m := by rw [mul_inv_cancel_right]
  have hd0 := (D.d_lt δ hδ).1
  have hdd : D.d δ' ≤ D.d δ := by
    refine (D.d_eq δ' hδ' _ hd0).2 fun i y hy => ?_
    have hy' : y = inclCoeffField U (U.u i) := Subtype.ext hy
    have hc : constantCoeff (substitutionSeries (movesByAtMost_displacement_of_mem D hδ') i) = (δ' y : P) - y := by
      rw [substitutionSeries, map_sub, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
        coeff_zero_eq_constantCoeff_apply, U.constantCoeff_taylor, coeff_zero_eq_constantCoeff_apply, constantCoeff_C,
        coe_restrictCoeffField, hy']; rfl
    rw [← hc, hgam']
    have hSZ : ConstantCoeffsZero Sg⁻¹ := constantCoeffsZero_inv hH.2.2.2.1
    have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst (D.d δ) σ := fun m => ⟨(hH.2.2.1.1 m).1, by rw [hH.2.2.2.1 m, norm_zero]; exact hd0⟩
    have hgA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst (D.d δ) (substitutionSeries (movesByAtMost_displacement_of_mem D hδ)) := substitutionSeries_isAdmissible (movesByAtMost_displacement_of_mem D hδ)
    calc ‖constantCoeff (G'.1 i)‖
        = ‖constantCoeff ((Sg * (W * D1 * W⁻¹) * Sg⁻¹).1 i)‖ := by
          show ‖constantCoeff (map (g.symm : P →+* P) _)‖ = _
          rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
          exact hg' _
      _ = ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substitutionSeries (movesByAtMost_displacement_of_mem D hδ)) (σ i))‖ := by
          have e1 : (Sg * (W * D1 * W⁻¹) * Sg⁻¹).1 i = Desingularization.NonarchimedeanAnalysis.Polydisc.comp Sg⁻¹.1 (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (W * D1 * W⁻¹).1 (σ i)) := rfl
          have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (W * D1 * W⁻¹).1 (σ i)) :=
            (show Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs ((Sg * (W * D1 * W⁻¹)).1 i) from ((Sg * (W * D1 * W⁻¹)).2.1 i).1.hasBoundedCoeffs)
          rw [e1, constantCoeff_subst_of_constantCoeffsZero _ hSZ hb, hGm]
      _ = ‖Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (substitutionSeries (movesByAtMost_displacement_of_mem D hδ) m)) (σ i)‖ := by
          rw [Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.constantCoeff_comp hgA hd0 (D.d_lt δ hδ).2 (hH.2.2.1.1 i).1.hasBoundedCoeffs]
      _ ≤ D.d δ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hA hd0 (D.d_lt δ hδ).2.le (fun m => (hgA m).2) i
  obtain ⟨Δ, hΔ, hΔO, hΔc⟩ := exists_continuous_extension_of_mem_group D hδ
  obtain ⟨Δ₂, hΔ₂, hΔ₂O, hΔ₂c⟩ := exists_continuous_extension_of_mem_group D hδ'
  have hHc : Continuous H := continuous_of_norm_map_eq (H : U.OO →+* U.OO) hH.1
  have hHs : ∀ x, ‖H.symm x‖ = ‖x‖ := fun x => by
    have := hH.1 (H.symm x); rw [RingEquiv.apply_symm_apply] at this; exact this.symm
  have hHsc : Continuous H.symm := continuous_of_norm_map_eq (H.symm : U.OO →+* U.OO) hHs
  set Δ' : U.OO ≃+* U.OO := H.trans (Δ.trans H.symm)
  have hΔ'c : Continuous (Δ' : U.OO →+* U.OO) := hHsc.comp (hΔc.comp hHc)
  have hN2 : ∀ f : U.O, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (map (h : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp G'.1 f)) =
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substitutionSeries (movesByAtMost_displacement_of_mem D hδ)) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (map (h : P →+* P) f)) := by
    intro f
    have hf := isBounded_coe_boundedSeries U f
    obtain ⟨ρ, h0, h1', ha⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism G'.2
    rw [Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.map_comp (h : P →+* P) hh.1 ha h0 h1' hf]
    have e : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g hg G' = Sg * (W * D1 * W⁻¹) * Sg⁻¹ := Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry_symm_apply g.symm hg' hg _
    change Desingularization.NonarchimedeanAnalysis.Polydisc.comp Sg.1 (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g hg G').1 (map (h : P →+* P) f)) = _
    rw [e, ← Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.comp_unitPolydiscAut_mul _ Sg (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.hasBoundedCoeffs_map _ hh.1 hf), inv_mul_cancel_right,
      Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.comp_unitPolydiscAut_mul _ _ (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.hasBoundedCoeffs_map _ hh.1 hf), hGm]
    rfl
  have heq : ∀ x, (Δ' : U.OO →+* U.OO) x = (Δ₂ : U.OO →+* U.OO) x := by
    refine ringHom_apply_eq_of_continuous (Δ' : U.OO →+* U.OO) Δ₂ hΔ'c hΔ₂c (fun f => ?_) (fun g' => ?_)
    · set f₁ : U.O := ⟨_, subst_map_mem_boundedSeries hh.1 hH.2.2.1 hH.2.2.2.1 f⟩
      have e1 : H (U.jO f) = U.jO f₁ := hH.2.2.2.2 f f₁ rfl
      set f₂ : U.O := seriesRingHom (movesByAtMost_displacement_of_mem D hδ') f
      set f₃ : U.O := ⟨_, subst_map_mem_boundedSeries hh.1 hH.2.2.1 hH.2.2.2.1 f₂⟩
      have e2 : H (U.jO f₂) = U.jO f₃ := hH.2.2.2.2 f₂ f₃ rfl
      have e3 : seriesRingHom (movesByAtMost_displacement_of_mem D hδ) f₁ = f₃ := by
        apply Subtype.ext
        rw [coe_seriesRingHom]
        show Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substitutionSeries (movesByAtMost_displacement_of_mem D hδ)) (subst σ (map (h : P →+* P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) =
          subst σ (map (h : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substitutionSeries (movesByAtMost_displacement_of_mem D hδ')) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
        rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hH.2.2.2.1, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hH.2.2.2.1, hgam']
        exact (hN2 f).symm
      show H.symm (Δ (H (U.jO f))) = Δ₂ (U.jO f)
      rw [e1, hΔO, e3, ← e2, RingEquiv.symm_apply_apply, hΔ₂O]
    · show H.symm (Δ (H (U.jA ⟨η g', U.hL g'⟩))) = Δ₂ (U.jA ⟨η g', U.hL g'⟩)
      rw [hH.2.1 g', hΔ.2.1, D.apply_embedding_eq δ hδ g', hΔ₂.2.1, D.apply_embedding_eq δ' hδ' g']
      exact (RingEquiv.symm_apply_eq H).2 (hH.2.1 g').symm
  have hE : Δ' = Δ₂ := RingEquiv.ext heq
  refine ⟨δ', hδ', hdd, Δ, Δ', hΔ, by rw [hE]; exact hΔ₂, fun f => ?_⟩
  show Δ (H f) = H (H.symm (Δ (H f)))
  rw [RingEquiv.apply_symm_apply]

end
end Desingularization.SemistableReduction.AnalyticFrames.CloseSubgroup
