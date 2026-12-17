import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ContractionFlows.EvalTsumDifferenceBound
import Desingularization.LogResolution.ContractionFlows.OverconvergenceCriteria
import Desingularization.LogResolution.ContractionFlows.ArtinSchreierTowerOrbits
import Desingularization.LogResolution.ContractionFlows.ConstantCoeffDominanceMap
import Desingularization.CompleteValuedFields.PolydiscAutomorphism
import Desingularization.LogResolution.IsometricExtensions.SeriesComposition
import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
import Desingularization.LogResolution.SphericallyCompleteFields.ResidueFieldCardinality
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.ConstantDisplacement

lemma exists_evalTsum_eq_constantCoeff_sub_of_comp_eq_map {J : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
    {β : Fin J → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries J Q} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) {g : Q ≃+* Q} (hg : ∀ x, ‖g x‖ = ‖x‖)
    {τ : Fin J → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries J Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hcmp : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (β m) = map (g : Q →+* Q) (β m))
    {A B : Fin J → Q} (hA0 : ∀ m, constantCoeff (τ m) = A m) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hA : ∀ m, ‖A m‖ ≤ ρ) (hB : ∀ m, ‖B m‖ ≤ ρ) (c : Fin J → Q)
    (hBA : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum B (β m) = Desingularization.NonarchimedeanAnalysis.evalTsum A (β m) - c m) :
    ∃ y : Fin J → Q, (∀ m, ‖y m‖ ≤ ρ) ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum y (β m) = constantCoeff (β m) - g.symm (c m) := by
  obtain ⟨σ', hσ, hτσ, hστ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτ
  have hAD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc A := fun m => (hA m).trans_lt hρ1
  have hBD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc B := fun m => (hB m).trans_lt hρ1
  have hτA : mapPoint τ 0 = A := by rw [mapPoint_zero]; funext m; exact hA0 m
  set x : Fin J → Q := mapPoint σ' B with hx
  have hσA : mapPoint σ' A = 0 := by
    funext m
    rw [← hτA]
    show Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint τ 0) (σ' m) = 0
    rw [← evalTsum_comp (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ) inOpenUnitPolydisc_zero (hasBoundedCoeffs_of_hasIntegralCoeffs (hσ.1 m).1), hτσ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    rfl
  have hxn : ∀ m, ‖x m‖ ≤ ρ := by
    intro m
    have h := ArcSubstitution.norm_evalTsum_sub_evalTsum_le (hσ.1 m).1 hBD hAD hρ0
      (fun l => by
        rw [sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hB l) (by rw [norm_neg]; exact hA l))) (f := σ' m)
    have h2 : Desingularization.NonarchimedeanAnalysis.evalTsum A (σ' m) = 0 := congrFun hσA m
    rw [h2, sub_zero] at h
    exact h
  have hxD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x := fun m => (hxn m).trans_lt hρ1
  have hτx : mapPoint τ x = B := by
    funext m
    show Desingularization.NonarchimedeanAnalysis.evalTsum x (τ m) = B m
    rw [hx, ← evalTsum_comp (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hσ) hBD (hasBoundedCoeffs_of_hasIntegralCoeffs (hτ.1 m).1), hστ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  refine ⟨fun m => g.symm (x m), fun m => by rw [norm_symm_apply g hg]; exact hxn m, fun m => ?_⟩
  have e1 : Desingularization.NonarchimedeanAnalysis.evalTsum x (map (g : Q →+* Q) (β m)) = Desingularization.NonarchimedeanAnalysis.evalTsum B (β m) := by
    rw [← hcmp m, evalTsum_comp (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ) hxD (hβ m), hτx]
  have e2 : Desingularization.NonarchimedeanAnalysis.evalTsum A (β m) = g (constantCoeff (β m)) := by
    rw [← hτA, ← evalTsum_comp (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ) inOpenUnitPolydisc_zero (hβ m), hcmp m, evalTsum_zero, constantCoeff_map]
    rfl
  have e3 := evalTsum_map g.symm (norm_symm_apply g hg) x (map (g : Q →+* Q) (β m))
  rw [map_symm_map] at e3
  rw [e3, e1, hBA m, e2, map_sub, RingEquiv.symm_apply_apply]

theorem exists_lt_one_norm_le_of_evalTsum_normalFormSeries_eq {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hPr : LineParamBoundedOfNotOverconvergent k) (hFI : FlatLevelEtaleInjective k p) (hHF : HomogeneousOfFlatQuotientCoordinates k p) (hBaseMapHomogeneous : BaseMapHomogeneous k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K NNReal) (η : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n)
    (hv : ∀ g, ‖η g‖ = v g) {G : GroundField p K v} {e' : ℕ} (fr : ValuedPBasisFrame k p v G t s e') (hs : s ≤ j) (Y : DescentLevel p η t (j + 1) hj .flat)
    (W : LineFlow Y) (E : BigIsometricExtension k P) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ r' : ℝ, r' < 1 ∧ ∀ (A B : Fin (j + 1) → E.Q) (F : E.Q), (∀ m, ‖A m‖ ≤ ρ) → (∀ m, ‖B m‖ ≤ ρ) →
      ‖F‖ < 1 → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum B (map (E.i : P →+* E.Q) (Y.β' m)) =
        Desingularization.NonarchimedeanAnalysis.evalTsum A (map (E.i : P →+* E.Q) (Y.β' m)) - if m = Fin.last j then E.i (W.lam : P) * F else 0) →
      ‖F‖ ≤ r' := by
  classical
  have : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  set lam' : E.Q := E.i (W.lam : P) with hlam'
  have hlam0 : lam' ≠ 0 := by
    intro h0
    have := E.iso (W.lam : P)
    rw [← hlam', h0, norm_zero] at this
    exact W.lam_mem.2 (by exact_mod_cast norm_eq_zero.1 this.symm)
  have hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P := Y.T.big
  have hSm := Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y
  have hsep := Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis fr
  obtain ⟨-, hBc, -⟩ := hBaseMapHomogeneous K P v G η fr.vff fr.thick hv hSm n t (j + 1) hj Y.S hbig hsep
  obtain ⟨hjac, hinj⟩ := hFI K P v G η fr.vff fr.thick hv hSm n t (j + 1) hj Y.S Y.w Y.β' hbig hBc Y.st
  have hHA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousEverywhere k Y.β' ∅ :=
    hHF K P v G η fr.vff fr.thick hv hSm n t (j + 1) hj Y.S hbig hsep Y.w Y.β' Y.st
  set β : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) E.Q := fun m => map (E.i : P →+* E.Q) (Y.β' m) with hβdef
  have hβB : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m) := fun m => ScaledLine.hasBoundedCoeffs_map _ E.iso (Y.st.fac m).1
  have hnotOver : ¬ IsOverconvergent (fun m => map (E.i : P →+* E.Q) (W.φ m)) := by
    rintro ⟨R, ρ', hR, hρ', hbnd⟩
    refine W.max ⟨R, ρ', hR, hρ', fun i m hm => ?_⟩
    have h1 := hbnd i m
    simp only [MvPowerSeries.coeff_map, AlgHom.coe_toRingHom, E.iso] at h1
    have h2 := W.φ_eq i m 0 hm
    rw [Finsupp.mapDomain_zero, add_zero, coeff_zero_eq_constantCoeff_apply, Y.tay'_c] at h2
    rw [h2] at h1
    exact h1
  have hinj' : ∀ (E' : BigIsometricExtension k E.Q) (a a' : Fin (j + 1) → E'.Q), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (β m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (E'.i : E.Q →+* E'.Q) (β m))) →
      a = a' := by
    intro E' a a' ha ha' h
    let E2 : BigIsometricExtension k P := BigIsometricExtension.mk E'.Q E'.big (E'.i.comp E.i)
      (fun x => by simp only [AlgHom.comp_apply, E'.iso, E.iso])
    exact hinj E2 a a' ha ha' fun m => h m
  set ρ0 := max ρ 0 with hρ0def
  have hρ0 : 0 ≤ ρ0 := le_max_right _ _
  have hρ1 : ρ0 < 1 := max_lt hρ zero_lt_one
  obtain ⟨r, hr1, hr⟩ := hPr E.Q (j + 1) β (Fin.last j) lam' (fun m => map (E.i : P →+* E.Q) (W.φ m))
    E.big hlam0 hβB (ScaledLine.constantCoeffDominates_det_jacobian_map _ E.iso hjac) hinj'
    (ScaledLine.isFlow_map _ E.iso W.flow) hnotOver ρ0 hρ1
  refine ⟨r, hr1, fun A B F hA hB hF hAB => ?_⟩
  have hA' : ∀ m, ‖A m‖ ≤ ρ0 := fun m => (hA m).trans (le_max_left _ _)
  have hB' : ∀ m, ‖B m‖ ≤ ρ0 := fun m => (hB m).trans (le_max_left _ _)
  have hAD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc A := fun m => (hA' m).trans_lt hρ1
  obtain ⟨g, τ, hτ0, hg, hτ, hcmp, -⟩ := hHA E.Q (E.i : P →+* E.Q) E.big E.iso A hAD
  obtain ⟨y, hy, hyeq⟩ := exists_evalTsum_eq_constantCoeff_sub_of_comp_eq_map hβB hg hτ hcmp hτ0 hρ0 hρ1 hA' hB'
    (fun m => if m = Fin.last j then lam' * F else 0) hAB
  set b : E.Q := -(g.symm (lam' * F)) / lam' with hb
  have hnb : ‖b‖ = ‖F‖ := by
    have hl : ‖lam'‖ ≠ 0 := norm_ne_zero_iff.2 hlam0
    rw [hb, norm_div, norm_neg, norm_symm_apply g hg, norm_mul, mul_div_cancel_left₀ _ hl]
  rw [← hnb]
  refine hr b y (by rw [hnb]; exact hF) hy fun m => ?_
  rw [hyeq m]
  by_cases hm : m = Fin.last j
  · rw [if_pos hm, if_pos hm, hb, mul_div_cancel₀ _ hlam0, sub_eq_add_neg]
  · rw [if_neg hm, if_neg hm, map_zero, sub_zero, add_zero]

end Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution
