import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.SuccessiveApproximation
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ShiftDivision
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
  [Infinite P] {β : Fin j → series j P} {T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)}

theorem exists_limit (H : ExtensionHypotheses β T p) (i : Fin j) (N₀ : ℕ) (L : LevelData T i p N₀) (hst : stabilizer T i p N₀ L.κ) :
    ∃ e : Fin j → series j P, coordinateFunction T i p N₀ e ∧
      ∀ m, m ≠ i → ∃ g : series j P, IsBounded g ∧ SupportedIn {l | l ≠ L.m₀} g ∧ β m = subst e g := by
  classical
  set Hh := L.e L.m₀ with hHh
  have hex : ∀ m, ∃ t : series j P, t ∈ orderIdealSubmodule T i p N₀ ∧
      (m ≠ L.m₀ → ∀ l, L.e m + Hh * t ∈ orderIdealSubmodule T i p (N₀ + l)) := by
    intro m
    by_cases hm : m = L.m₀
    · exact ⟨0, (orderIdealSubmodule T i p N₀).zero_mem, fun h => absurd hm h⟩
    · obtain ⟨t, ht, htl⟩ := exists_unit H i N₀ L hst (L.e m) ⟨(coordinate_eq_zero_of_vanishing L.crd m).1, L.hW m hm⟩
      exact ⟨t, ht, fun _ => htl⟩
  choose t ht htl using hex
  have hτ : ∀ m, ∃ τ : series j P, IntegralityCondition τ ∧ t m = subst L.e τ := fun m => L.crd.2.2 _ (ht m)
  choose τ hτi hτe using hτ
  set e' : Fin j → series j P := fun m =>
    subst L.e (if m = L.m₀ then (X L.m₀ : series j P) else X m + X L.m₀ * τ m) with he'
  have hcrd : coordinateFunction T i p N₀ e' := coord_shear L.e L.crd L.m₀ τ hτi
  have he : HasSubst L.e := hasSubst_of_constantCoeff L.e L.crd.1.1
  have he'm : ∀ m, m ≠ L.m₀ → e' m = L.e m + Hh * t m := by
    intro m hm
    simp only [he', if_neg hm]
    rw [subst_add he, subst_mul he, subst_X he, subst_X he, hτe]
  have he'H : HasSubst e' := hasSubst_of_constantCoeff e' hcrd.1.1
  refine ⟨e', hcrd, fun m hmi => ?_⟩
  obtain ⟨B, hB⟩ := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_sub (H.bdd m) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_C (σ := Fin j)
    (constantCoeff (β m)))
  obtain ⟨a, ha⟩ := H.onto (1 / (|B| + 1)) (by positivity)
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha
    have : (0 : ℝ) < 1 / (|B| + 1) := by positivity
    linarith
  set b : series j P := a • (β m - C (constantCoeff (β m))) with hb
  have hbI : IntegralityCondition b := fun I => by
    rw [hb, coeff_smul, norm_mul, ha, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith [hB I, le_abs_self B]
  have hbK : ∀ M, Annihilates T i M b := by
    intro M n hn _
    show divisor T i n b = 0
    rw [hb, partialDeriv_smul, partialDeriv_sub, partialDeriv_generator H.taylor_expansion, partialDeriv_C]
    simp [Nat.pos_iff_ne_zero.1 hn, hmi]
  obtain ⟨G, hG, hbG⟩ := hcrd.2.2 b ⟨hbI, hbK _⟩
  set ρ : Fin j → series j P := fun m' => if m' = L.m₀ then 0 else X m' with hρ
  have hρ0 : ∀ m', constantCoeff (ρ m') = 0 := fun m' => by
    simp only [hρ]; split_ifs <;> simp
  have hρH : HasSubst ρ := hasSubst_of_constantCoeff_zero hρ0
  set G₁ : series j P := (show series j P from fun I => coeff (I + Finsupp.single L.m₀ 1) G) with hG₁
  have hdec : G = subst ρ G + X L.m₀ * G₁ := eq_subst_vanishing_add L.m₀ G
  have hG₁i : IntegralityCondition G₁ := fun I => hG _
  have hρGi : IntegralityCondition (subst ρ G) := fun I => by
    rw [coeff_subst_vanishing]; split_ifs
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
  have hF0 : ∀ l, orderIdeal T i p (N₀ + l) (subst e' (subst ρ G)) := by
    intro l
    refine ⟨isIntegral_subst e' hcrd.1.1 _ hρGi, ?_⟩
    rw [hρe]
    apply subst_eq_zero T H.taylor_expansion.1 i _ _
    · intro m'; split_ifs
      · simp
      · exact (hcrd.1.1 m').2
    · intro m'
      split_ifs with hm'
      · simpa using mem_ker_C (T := T) i (p ^ (N₀ + l)) 0
      · rw [he'm m' hm']; exact (htl m' hm' l).2
  have hsG : subst e' G = subst e' (subst ρ G) + Hh * subst e' G₁ := by
    conv_lhs => rw [hdec]
    rw [subst_add he'H, subst_mul he'H, subst_X he'H]
    congr 2
    simp [he', Hh, subst_X he]
  have hF : b - subst e' (subst ρ G) = Hh * subst e' G₁ := by
    rw [hbG, hsG, add_sub_cancel_left]
  have hFz := eq_zero_of_forall_derivation H i N₀ L hst (b - subst e' (subst ρ G)) (subst e' G₁)
    (fun l => ⟨isIntegral_sub hbI (hF0 l).1, mem_ker_sub i _ (hbK _) (hF0 l).2⟩) (hcrd.2.1 G₁ hG₁i) hF
  have hbeq : b = subst e' (subst ρ G) := sub_eq_zero.1 hFz
  refine ⟨C (constantCoeff (β m)) + a⁻¹ • subst ρ G, ?_, ?_, ?_⟩
  · exact Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_add (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_C _)
      (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_smul _ (isIntegral_of_hasBoundedCoeffs hρGi))
  · intro I hI m' hm'
    simp only [Set.mem_setOf_eq]
    rintro rfl
    apply hI
    rw [map_add, coeff_smul, coeff_subst_vanishing, coeff_C]
    have hI0 : I ≠ 0 := by rintro rfl; simp at hm'
    have hIm : I L.m₀ ≠ 0 := by simpa using hm'
    rw [if_neg hI0, if_neg hIm, mul_zero, zero_add]
  · rw [subst_add he'H, subst_smul he'H, ← hbeq, hb, smul_smul, inv_mul_cancel₀ ha0, one_smul]
    have hCs : subst e' (C (constantCoeff (β m)) : series j P) = C (constantCoeff (β m)) := by
      have := (substAlgHom he'H).commutes (constantCoeff (β m))
      rw [coe_substAlgHom] at this
      simpa [MvPowerSeries.algebraMap_apply] using this
    rw [hCs]; ring
end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives
