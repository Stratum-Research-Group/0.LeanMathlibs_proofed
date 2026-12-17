import Desingularization.SemistableReduction.PthRootSeries.DistinguishedCoordCorrection
import Desingularization.SemistableReduction.PthRootSeries.Shear
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
  [Infinite P] {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}

theorem exists_isIntegralCoordinateSystem_subst_free_of_distinguished (H : TaylorMapHypotheses β T p) (i : Fin j) (N₀ : ℕ) (L : LevelCoordinates T i p N₀) (hst : StableNormBound T i p N₀ L.κ) :
    ∃ e : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, IsIntegralCoordinateSystem T i p N₀ e ∧
      ∀ m, m ≠ i → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.VarsSubset {l | l ≠ L.m₀} g ∧ β m = subst e g := by
  classical
  set Hh := L.e L.m₀ with hHh
  have hex : ∀ m, ∃ t : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, t ∈ integralLevelSubring T i p N₀ ∧
      (m ≠ L.m₀ → ∀ l, L.e m + Hh * t ∈ integralLevelSubring T i p (N₀ + l)) := by
    intro m
    by_cases hm : m = L.m₀
    · exact ⟨0, (integralLevelSubring T i p N₀).zero_mem, fun h => absurd hm h⟩
    · obtain ⟨t, ht, htl⟩ := exists_add_distinguished_coord_mul_mem_forall_level H i N₀ L hst (L.e m) ⟨(isIntegralInLevel_of_isIntegralCoordinateSystem L.crd m).1, L.hW m hm⟩
      exact ⟨t, ht, fun _ => htl⟩
  choose t ht htl using hex
  have hτ : ∀ m, ∃ τ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, CoeffsNormLeOne τ ∧ t m = subst L.e τ := fun m => L.crd.2.2 _ (ht m)
  choose τ hτi hτe using hτ
  set e' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m =>
    subst L.e (if m = L.m₀ then (X L.m₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) else X m + X L.m₀ * τ m) with he'
  have hcrd : IsIntegralCoordinateSystem T i p N₀ e' := isIntegralCoordinateSystem_subst_shear L.e L.crd L.m₀ τ hτi
  have he : HasSubst L.e := hasSubst_of_coeffsNormLeOne_of_constantCoeff_eq_zero L.e L.crd.1.1
  have he'm : ∀ m, m ≠ L.m₀ → e' m = L.e m + Hh * t m := by
    intro m hm
    simp only [he', if_neg hm]
    rw [subst_add he, subst_mul he, subst_X he, subst_X he, hτe]
  have he'H : HasSubst e' := hasSubst_of_coeffsNormLeOne_of_constantCoeff_eq_zero e' hcrd.1.1
  refine ⟨e', hcrd, fun m hmi => ?_⟩
  obtain ⟨B, hB⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (H.bdd m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C (σ := Fin j)
    (constantCoeff (β m)))
  obtain ⟨a, ha⟩ := H.onto (1 / (|B| + 1)) (by positivity)
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha
    have : (0 : ℝ) < 1 / (|B| + 1) := by positivity
    linarith
  set b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := a • (β m - C (constantCoeff (β m))) with hb
  have hbI : CoeffsNormLeOne b := fun I => by
    rw [hb, coeff_smul, norm_mul, ha, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith [hB I, le_abs_self B]
  have hbK : ∀ M, IsKilledByHasseDerivs T i M b := by
    intro M n hn _
    show hasseDerivAlong T i n b = 0
    rw [hb, hasseDerivAlong_smul, hasseDerivAlong_sub, hasseDerivAlong_coord H.isTaylor, hasseDerivAlong_C]
    simp [Nat.pos_iff_ne_zero.1 hn, hmi]
  obtain ⟨G, hG, hbG⟩ := hcrd.2.2 b ⟨hbI, hbK _⟩
  set ρ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m' => if m' = L.m₀ then 0 else X m' with hρ
  have hρ0 : ∀ m', constantCoeff (ρ m') = 0 := fun m' => by
    simp only [hρ]; split_ifs <;> simp
  have hρH : HasSubst ρ := hasSubst_of_constantCoeff_zero hρ0
  set G₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (show Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P from fun I => coeff (I + Finsupp.single L.m₀ 1) G) with hG₁
  have hdec : G = subst ρ G + X L.m₀ * G₁ := eq_subst_zero_at_var_add_X_mul L.m₀ G
  have hG₁i : CoeffsNormLeOne G₁ := fun I => hG _
  have hρGi : CoeffsNormLeOne (subst ρ G) := fun I => by
    rw [coeff_subst_zero_at_var]; split_ifs
    · exact hG I
    · simp
  have hρe : subst e' (subst ρ G) = subst (fun m' => if m' = L.m₀ then 0 else e' m') G := by
    rw [subst_comp_subst_apply hρH he'H]
    congr 1
    funext m'
    simp only [hρ]
    split_ifs
    · rw [← coe_substAlgHom he'H]; exact map_zero _
    · exact subst_X he'H m'
  have hF0 : ∀ l, IsIntegralInLevel T i p (N₀ + l) (subst e' (subst ρ G)) := by
    intro l
    refine ⟨coeffsNormLeOne_subst e' hcrd.1.1 _ hρGi, ?_⟩
    rw [hρe]
    apply isKilledByHasseDerivs_subst T H.isTaylor.1 i _ _
    · intro m'; split_ifs
      · simp
      · exact (hcrd.1.1 m').2
    · intro m'
      split_ifs with hm'
      · simpa using isKilledByHasseDerivs_C (T := T) i (p ^ (N₀ + l)) 0
      · rw [he'm m' hm']; exact (htl m' hm' l).2
  have hsG : subst e' G = subst e' (subst ρ G) + Hh * subst e' G₁ := by
    conv_lhs => rw [hdec]
    rw [subst_add he'H, subst_mul he'H, subst_X he'H]
    congr 2
    simp [he', Hh, subst_X he]
  have hF : b - subst e' (subst ρ G) = Hh * subst e' G₁ := by
    rw [hbG, hsG, add_sub_cancel_left]
  have hFz := eq_zero_of_forall_level_of_eq_distinguished_coord_mul H i N₀ L hst (b - subst e' (subst ρ G)) (subst e' G₁)
    (fun l => ⟨coeffsNormLeOne_sub hbI (hF0 l).1, isKilledByHasseDerivs_sub i _ (hbK _) (hF0 l).2⟩) (hcrd.2.1 G₁ hG₁i) hF
  have hbeq : b = subst e' (subst ρ G) := sub_eq_zero.1 hFz
  refine ⟨C (constantCoeff (β m)) + a⁻¹ • subst ρ G, ?_, ?_, ?_⟩
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (isBdd_of_coeffsNormLeOne hρGi))
  · intro I hI m' hm'
    simp only [Set.mem_setOf_eq]
    rintro rfl
    apply hI
    rw [map_add, coeff_smul, coeff_subst_zero_at_var, coeff_C]
    have hI0 : I ≠ 0 := by rintro rfl; simp at hm'
    have hIm : I L.m₀ ≠ 0 := by simpa using hm'
    rw [if_neg hI0, if_neg hIm, mul_zero, zero_add]
  · rw [subst_add he'H, subst_smul he'H, ← hbeq, hb, smul_smul, inv_mul_cancel₀ ha0, one_smul]
    have hCs : subst e' (C (constantCoeff (β m)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (constantCoeff (β m)) := by
      have := (substAlgHom he'H).commutes (constantCoeff (β m))
      rw [coe_substAlgHom] at this
      simpa [MvPowerSeries.algebraMap_apply] using this
    rw [hCs]; ring
end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong
