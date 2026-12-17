import Desingularization.LogResolution.AdditivePolynomials.TaylorSeries
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top) [CompleteSpace P] [CharP P p]

theorem exists_isPolydiscAutomorphism_comp_baseMap_eq (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hT : TaylorExpansionProperties Y) {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀}
    (hδ : IsDeckTransformation Y.S₀ hj δ₀) (hdisp : displacement δ₀ < 1) {d : Y.Kj ≃+* Y.Kj} (hd : IsIsometricExtensionOfDeck Y δ₀ d) {a : Fin j → P}
    (hval : IsDeckDisplacementValue Y δ₀ a) :
    ∃ δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (baseMap Y.S hj m) = baseMap Y.S hj m) ∧
      (∀ m, constantCoeff (δ m) = a m) ∧ displacement δ ≤ displacement δ₀ := by
  haveI := charP_subfield p Y.Kj
  set ρ := displacement δ₀ with hρdef
  have hρ0 : 0 ≤ ρ := Real.iSup_nonneg fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  have haρ := norm_le_displacement_of_isDeckDisplacementValue Y hδ.1 hval
  let am : Fin j → Y.Kj := fun m => d (Y.uj m) - Y.uj m
  have ham : ∀ m, (am m : P) = a m := fun m => by
    show ((d (Y.uj m) - Y.uj m : Y.Kj) : P) = a m
    rw [Subfield.coe_sub, apply_coeffCoords_of_isIsometricExtensionOfDeck Y hδ.1 hval hd m]; ring
  let δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => X m + taylorSeries Y (am m)
  have hTa : ∀ m J, ‖coeff J (taylorSeries Y (am m))‖ ≤ ρ := fun m J =>
    (norm_coeff_taylorSeries_le Y _ J).trans (by rw [ham]; exact haρ m)
  have hint : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m) := fun m I => by
    rw [map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((hTa m I).trans hdisp.le))
    rw [coeff_X]; split_ifs <;> simp
  have hc : ∀ m, constantCoeff (δ m) = a m := fun m => by
    simp only [δ, map_add, constantCoeff_X, zero_add, constantCoeff_taylorSeries, ham]
  have hAut : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ := by
    refine ⟨fun m => ⟨hint m, by rw [hc]; exact (haρ m).trans_lt hdisp⟩, ?_⟩
    rw [ContractiveFiniteSums.constantCoeff_jacobian]
    have e : (Matrix.of fun a b => coeff (Finsupp.single b 1) (δ a)) =
        1 + Matrix.of fun a b => coeff (Finsupp.single b 1) (taylorSeries Y (am a)) := by
      ext a b
      simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, δ, map_add, coeff_X]
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg (fun h => hab (Finsupp.single_left_injective one_ne_zero h).symm), if_neg hab]
    rw [e]
    exact norm_det_one_add_eq_one _ fun a b => (hTa a _).trans_lt hdisp
  refine ⟨δ, hAut, fun m => ?_, hc, ?_⟩
  · obtain ⟨hm, hdm⟩ := exists_mem_coeffField_apply_eq_of_isDeckTransformation Y hδ hd m
    set x₀ : Y.Kj := ⟨_, hm⟩
    have hdx₀ : d x₀ = x₀ := Subtype.ext hdm
    let tm : Y.S.M := ⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
    have hb : baseMap Y.S hj m = taylorSeries Y x₀ := by
      unfold baseMap taylorSeries
      rw [hT.taylor_eq_seriesMap tm (Subfield.inclusion Y.Kj_le x₀) rfl]
    have key : ∀ z, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum z (δ i)) (taylorSeries Y x₀) = Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y x₀) := by
      intro z hz
      set w : Fin j → P := fun i => Desingularization.NonarchimedeanAnalysis.evalTsum z (δ i)
      have hw : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc w := inOpenUnitPolydisc_evalTsum hAut hz
      have hwz : ‖w - z‖ ≤ ρ := by
        refine (pi_norm_le_iff_of_nonneg hρ0).2 fun i => ?_
        have : (w - z) i = Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y (am i)) := by
          simp only [Pi.sub_apply, w, δ]
          rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hz (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _) (hasBoundedCoeffs_taylorSeries Y _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]; ring
        rw [this]
        exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hz m).le) _ (hasBoundedCoeffs_taylorSeries Y _)).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hρ0 (hTa i))
      let ψ₁ : Y.Kj →+* P := evalRingHom (taylorSeriesRingHom Y hT) (hasBoundedCoeffs_taylorSeries Y) w hw
      let ψ₂ : Y.Kj →+* P := (evalRingHom (taylorSeriesRingHom Y hT) (hasBoundedCoeffs_taylorSeries Y) z hz).comp d.toRingHom
      have hle : ∀ x, ‖ψ₂ x‖ ≤ ‖x‖ := fun x => by
        show ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y (d x))‖ ≤ ‖(x : P)‖
        refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hz m).le) _ (hasBoundedCoeffs_taylorSeries Y _)).trans ?_
        rw [← norm_apply_of_isIsometricExtensionOfDeck hdisp hd x]
        exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (norm_coeff_taylorSeries_le Y _)
      have hclose : ∀ x, ‖ψ₁ x - ψ₂ x‖ ≤ ρ * ‖x‖ := fun x => by
        have h1 : ‖Desingularization.NonarchimedeanAnalysis.evalTsum w (taylorSeries Y x) - Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y x)‖ ≤ ρ * ‖(x : P)‖ :=
          (norm_evalTsum_sub_le_mul_of_norm_coeff_le (norm_nonneg _) (norm_coeff_taylorSeries_le Y x) hw hz).trans (mul_le_mul_of_nonneg_right hwz (norm_nonneg _))
        have h2 : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y (d x)) - Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y x)‖ ≤ ρ * ‖(x : P)‖ := by
          have e : Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y (d x)) - Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y x) = Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y (d x - x)) := by
            have := map_sub (evalRingHom (taylorSeriesRingHom Y hT) (hasBoundedCoeffs_taylorSeries Y) z hz) (d x) x
            exact this.symm
          rw [e]
          refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hz m).le) _ (hasBoundedCoeffs_taylorSeries Y _)).trans
            (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (by positivity) fun J => (norm_coeff_taylorSeries_le Y _ J).trans ?_)
          rw [Subfield.coe_sub]; exact hd.2.1 x
        show ‖Desingularization.NonarchimedeanAnalysis.evalTsum w (taylorSeries Y x) - Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y (d x))‖ ≤ ρ * ‖(x : P)‖
        calc ‖Desingularization.NonarchimedeanAnalysis.evalTsum w (taylorSeries Y x) - Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y (d x))‖ =
            ‖(Desingularization.NonarchimedeanAnalysis.evalTsum w (taylorSeries Y x) - Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y x)) + -(Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y (d x)) - Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y x))‖ := by ring_nf
          _ ≤ _ := (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg]; exact max_le h1 h2)
      have hag : ∀ m, ψ₁ (Y.uj m) = ψ₂ (Y.uj m) := fun m => by
        show Desingularization.NonarchimedeanAnalysis.evalTsum w (taylorSeries Y (Y.uj m)) = Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y (d (Y.uj m)))
        have e : d (Y.uj m) = Y.uj m + am m := by simp [am]
        rw [e, taylorSeries_add Y hT, taylorSeries_coeffCoords, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hw (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X,
          Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hz (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _)) (hasBoundedCoeffs_taylorSeries Y _),
          Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hz (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
        simp only [w, δ]
        rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hz (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _) (hasBoundedCoeffs_taylorSeries Y _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]; ring
      have := (hUU Y.Kj (Fin j) Y.uj Y.opbj P ψ₂ hle).1 ψ₁ ρ hdisp hclose hag
      have h3 : Desingularization.NonarchimedeanAnalysis.evalTsum w (taylorSeries Y x₀) = Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y (d x₀)) := congrArg (fun f : Y.Kj →+* P => f x₀) this
      rw [h3, hdx₀]
    rw [hb]
    have hbd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (taylorSeries Y x₀) := hasBoundedCoeffs_taylorSeries Y x₀
    rw [← sub_eq_zero]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_forall_evalTsum_eq_zero_of_isLargeValuedField Y.T.big (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_comp hAut hbd) hbd) fun z hz => ?_
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hz (hasBoundedCoeffs_comp hAut hbd) hbd, evalTsum_comp hAut hz hbd, key z hz, sub_self]
  · refine Real.iSup_le (fun m => ?_) hρ0
    have : δ m - X m = taylorSeries Y (am m) := by simp only [δ]; ring
    rw [this]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hρ0 (hTa m)
end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero
