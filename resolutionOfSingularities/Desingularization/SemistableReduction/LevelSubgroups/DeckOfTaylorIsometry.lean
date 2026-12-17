import Desingularization.SemistableReduction.LevelSubgroups.ExtendedPoint
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.DeckConstruction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

lemma supN_sum_smul_map_ringEquiv {P : Type u} [NormedField P] [IsUltrametricDist P] {σ : Type} (ρ : P ≃+* P)
    (hρ : ∀ x, ‖ρ x‖ = ‖x‖) {r : ℕ} (c : Fin r → P) (F : Fin r → MvPowerSeries σ P) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • map (ρ : P →+* P) (F s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, ρ.symm (c s) • F s) := by
  have : ∑ s, c s • map (ρ : P →+* P) (F s) = map (ρ : P →+* P) (∑ s, ρ.symm (c s) • F s) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ext I; simp [coeff_map, map_mul]
  rw [this, PointwiseOrthonormalFrame.supNorm_map (ρ : P →+* P) hρ]

lemma extendBasePoint_zero {P : Type u} [NormedField P] {n j : ℕ} (hj : j ≤ n) :
    extendBasePoint hj (0 : Fin j → P) = 0 := by
  funext i; unfold extendBasePoint; split_ifs <;> rfl

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}
  (S : PowerSeriesModel p η t j) (hj : j ≤ n) {H : Type u} [NormedField H] [IsUltrametricDist H]
  [CompleteSpace H] (ι : H →+* P) (hι : ∀ x, ‖ι x‖ = ‖x‖) (T : H →+* MvPowerSeries (Fin n) H)
  (hle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖) (hc : ∀ x, constantCoeff (T x) = x)
  (hiter : ∀ x J K, coeff K (T (coeff J (T x))) =
      (∏ s, ((J s + K s).choose (K s) : H)) * coeff (J + K) (T x))
  (hΦ : ∀ h : S.M, ∃ x : H, ι x = η h ∧ map ι (T x) = S.Φ h)
  (a'H : Fin j → H) (ha : ∀ m, ‖a'H m‖ < 1) (hsb : HasSameFiberSupNorms S hj 0 fun m => ι (a'H m))
include hι hle hc hiter hΦ ha hsb

lemma evalAt_baseMap_evalAt_deck {a₀ : Fin j → P} (ha₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (deck hj ι T a'H i)) (baseMap S hj m) = Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (baseMap S hj m) := by
  obtain ⟨b, -, hbΦ⟩ := hΦ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  have hβ : ∀ a, Desingularization.NonarchimedeanAnalysis.evalTsum a (baseMap S hj m) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendBasePoint hj a) (map ι (T b)) := fun a => by
    rw [evalAt_extendBasePoint]; unfold baseMap; rw [hbΦ]
  have hfix : Desingularization.NonarchimedeanAnalysis.evalTsum (extendedPoint (n := n) a'H) (T b) = b := by
    apply ι.injective
    rw [evalAt_extendedPoint_taylor hj ι hι T hle a'H ha, ← hβ, ← hsb.1.2.2 m, hβ, extendBasePoint_zero, Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_zero,
      ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hc]
  rw [hβ, hβ, ← evalAt_map_taylor_evalAt_extendedPoint hj ι hι T hle hc hiter a'H ha ha₀, hfix]

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
include honto

lemma cmp_deck_baseMap (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deck hj ι T a'H) (baseMap S hj m) = baseMap S hj m := by
  have hδ := isAut_deck hj ι hι T hle hc a'H ha
  have hβb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap S hj m) := hasBoundedCoeffs_fiberCoeff_embedding S hj _ 0
  have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deck hj ι T a'H) (baseMap S hj m) - baseMap S hj m) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (PointwiseOrthonormalFrame.isBounded_comp hδ hβb) hβb
  have hzero : ∀ x : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x →
      Desingularization.NonarchimedeanAnalysis.evalTsum x (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deck hj ι T a'H) (baseMap S hj m) - baseMap S hj m) = 0 := fun x hx => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hx (PointwiseOrthonormalFrame.isBounded_comp hδ hβb) hβb, PointwiseOrthonormalFrame.eval_comp hδ hx hβb,
      evalAt_baseMap_evalAt_deck S hj ι hι T hle hc hiter hΦ a'H ha hsb hx, sub_self]
  by_contra hne
  have hpos := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pos hFb (sub_ne_zero.2 hne)
  obtain ⟨x, hx, hgt⟩ := PointwiseOrthonormalFrame.exists_mem_polydisc_supNorm_sub_lt_norm_eval honto hFb (half_pos hpos)
  rw [hzero x hx, norm_zero] at hgt
  linarith

lemma sameFiberNorm_evalTsum_deck (hρ : ∀ a₀ : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀ → ∃ ρ : P ≃+* P, (∀ x, ‖ρ x‖ = ‖x‖) ∧
      ∀ y, ρ (ι y) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendBasePoint hj a₀) (map ι (T y)))
    {a₀ : Fin j → P} (ha₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀) : HasSameFiberSupNorms S hj a₀ fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (deck hj ι T a'H m) := by
  have hδ := isAut_deck hj ι hι T hle hc a'H ha
  set δa : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (deck hj ι T a'H m) with hδa
  have hδaD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc δa := PointwiseOrthonormalFrame.mem_polydisc_eval_of_isAutomorphism hδ ha₀
  have ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => ι (a'H m) := fun m => by rw [hι]; exact ha m
  obtain ⟨ρ, hρiso, hρι⟩ := hρ a₀ ha₀
  have hfib1 : ∀ h : S.M, restrictFiberAt hj δa (S.Φ h) =
      map (ρ : P →+* P) (restrictFiberAt hj (fun m => ι (a'H m)) (S.Φ h)) := fun h => by
    obtain ⟨x, -, hxΦ⟩ := hΦ h
    ext I
    rw [coeff_map]
    show Desingularization.NonarchimedeanAnalysis.evalTsum δa (frameCoeff hj (S.Φ h) I) = ρ (Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => ι (a'H m)) (frameCoeff hj (S.Φ h) I))
    rw [← hxΦ, evalTsum_fiberCoeff_eq_evalTsum_taylor ι hι hj T hle hiter hδaD, evalTsum_fiberCoeff_eq_evalTsum_taylor ι hι hj T hle hiter ha',
      ← evalAt_extendedPoint_taylor hj ι hι T hle a'H ha, hρι, evalAt_map_taylor_evalAt_extendedPoint hj ι hι T hle hc hiter a'H ha ha₀]
  have hfib0 : ∀ h : S.M, restrictFiberAt hj a₀ (S.Φ h) = map (ρ : P →+* P) (restrictFiberAt hj 0 (S.Φ h)) := fun h => by
    obtain ⟨x, -, hxΦ⟩ := hΦ h
    ext I
    rw [coeff_map]
    show Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (frameCoeff hj (S.Φ h) I) = ρ (Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (frameCoeff hj (S.Φ h) I))
    rw [← hxΦ, evalTsum_fiberCoeff_eq_evalTsum_taylor ι hι hj T hle hiter ha₀, evalTsum_fiberCoeff_eq_evalTsum_taylor ι hι hj T hle hiter (fun m => by simp),
      extendBasePoint_zero, Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_zero, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hc, hρι]
  refine ⟨⟨ha₀, hδaD, fun m => (evalAt_baseMap_evalAt_deck S hj ι hι T hle hc hiter hΦ a'H ha hsb ha₀ m).symm⟩,
    fun r c h => ?_⟩
  unfold fiberCombinationSupNorm
  simp only [hfib1, hfib0]
  rw [supN_sum_smul_map_ringEquiv ρ hρiso, supN_sum_smul_map_ringEquiv ρ hρiso]
  have := hsb.2 r (fun s => ρ.symm (c s)) h
  unfold fiberCombinationSupNorm at this
  exact this

theorem exists_deck_of_isometry_extending_taylor (hρ : ∀ a₀ : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀ → ∃ ρ : P ≃+* P, (∀ x, ‖ρ x‖ = ‖x‖) ∧
      ∀ y, ρ (ι y) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendBasePoint hj a₀) (map ι (T y))) :
    ∃ δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ ∧
      (∀ m, constantCoeff (δ m) = ι (a'H m) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ‖fun m => ι (a'H m)‖) ∧
      (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (baseMap S hj m) = baseMap S hj m) ∧
      ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → HasSameFiberSupNorms S hj a fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (δ m) := by
  refine ⟨deck hj ι T a'H, isAut_deck hj ι hι T hle hc a'H ha, fun m => ⟨constantCoeff_deck hj ι hι T hle hc a'H m,
    ?_⟩, cmp_deck_baseMap S hj ι hι T hle hc hiter hΦ a'H ha hsb honto,
    fun a ha₀ => sameFiberNorm_evalTsum_deck S hj ι hι T hle hc hiter hΦ a'H ha hsb honto hρ ha₀⟩
  refine (supN_deck_sub_X_le hj ι hι T hle a'H m).trans ?_
  rw [← hι]
  exact norm_le_pi_norm (fun m => ι (a'H m)) m

end
end Desingularization.SemistableReduction.AnalyticFrames.DeckConstruction
