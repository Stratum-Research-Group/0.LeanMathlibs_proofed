import Desingularization.LogResolution.OrthonormalFrames.RadicialBasisFieldRange
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.DeckTransformations.VerticalExpansion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

lemma hasBoundedCoeffs_map_of_isometry {σ : Type} {A B : Type*} [NormedField A] [NormedField B] (φ : A →+* B)
    (hφ : ∀ x, ‖φ x‖ = ‖x‖) {g : MvPowerSeries σ A} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map φ g) := by
  obtain ⟨C', hC⟩ := hg
  exact ⟨C', fun I => by rw [coeff_map, hφ]; exact hC I⟩

lemma supNorm_map_of_isometry {σ : Type} {A B : Type*} [NormedField A] [NormedField B] (φ : A →+* B)
    (hφ : ∀ x, ‖φ x‖ = ‖x‖) (g : MvPowerSeries σ A) : Desingularization.NonarchimedeanAnalysis.supNorm (map φ g) = Desingularization.NonarchimedeanAnalysis.supNorm g := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm; simp_rw [coeff_map, hφ]

section
variable {p n j : ℕ} {P : Type u} [NormedField P] (hj : j ≤ n) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (Gn : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P)
  {H H2 Q : Type u} [NormedField H] [NormedField H2] [NormedField Q]
  (f' : G.E →+* H) (hf' : ∀ x, ‖f' x‖ = ‖x‖)
  (O2 : Subring (MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H)) (hO2 : ∀ f, f ∈ O2 ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (ζ : O2 →+* H2)
  (χ : H2 →+* Q) (hχ : ∀ x, ‖χ x‖ = ‖x‖) (hζ : ∀ f : O2, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H))

noncomputable def constRangeEquiv : H ≃+* (χ.comp (constCompletion O2 hO2 ζ)).fieldRange :=
  (χ.comp (constCompletion O2 hO2 ζ)).rangeRestrictFieldEquiv

include hχ hζ in
lemma norm_constRangeEquiv (y : H) : ‖constRangeEquiv O2 hO2 ζ χ y‖ = ‖y‖ := by
  show ‖χ (constCompletion O2 hO2 ζ y)‖ = _; rw [hχ, norm_constCompletion O2 hO2 ζ hζ]

include hχ hζ in
lemma norm_constRangeEquiv_symm (x : (χ.comp (constCompletion O2 hO2 ζ)).fieldRange) : ‖(constRangeEquiv O2 hO2 ζ χ).symm x‖ = ‖x‖ := by
  conv_rhs => rw [← (constRangeEquiv O2 hO2 ζ χ).apply_symm_apply x]
  rw [norm_constRangeEquiv O2 hO2 ζ χ hχ hζ]

noncomputable def boundedSeriesMap (F : {g : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (χ.comp (constCompletion O2 hO2 ζ)).fieldRange // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g}) :
    χ.fieldRange :=
  ⟨χ (ζ ⟨map (constRangeEquiv O2 hO2 ζ χ).symm.toRingHom F.1,
    (hO2 _).2 (hasBoundedCoeffs_map_of_isometry _ (norm_constRangeEquiv_symm O2 hO2 ζ χ hχ hζ) F.2)⟩), ⟨_, rfl⟩⟩

lemma coe_boundedSeriesMap (F : {g : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (χ.comp (constCompletion O2 hO2 ζ)).fieldRange // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g}) :
    ((boundedSeriesMap O2 hO2 ζ χ hχ hζ F : χ.fieldRange) : Q) = χ (ζ ⟨map (constRangeEquiv O2 hO2 ζ χ).symm.toRingHom F.1,
      (hO2 _).2 (hasBoundedCoeffs_map_of_isometry _ (norm_constRangeEquiv_symm O2 hO2 ζ χ hχ hζ) F.2)⟩) := rfl

lemma boundedSeriesMap_of_eq_add (F F' F'' : {g : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (χ.comp (constCompletion O2 hO2 ζ)).fieldRange // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g})
    (h : F''.1 = F.1 + F'.1) :
    boundedSeriesMap O2 hO2 ζ χ hχ hζ F'' = boundedSeriesMap O2 hO2 ζ χ hχ hζ F + boundedSeriesMap O2 hO2 ζ χ hχ hζ F' := by
  apply Subtype.ext
  show χ (ζ _) = χ (ζ _) + χ (ζ _)
  rw [← map_add χ, ← map_add ζ]
  congr 2
  apply Subtype.ext
  show map _ F''.1 = map _ F.1 + map _ F'.1
  rw [h, map_add]

lemma boundedSeriesMap_of_eq_mul (F F' F'' : {g : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (χ.comp (constCompletion O2 hO2 ζ)).fieldRange // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g})
    (h : F''.1 = F.1 * F'.1) :
    boundedSeriesMap O2 hO2 ζ χ hχ hζ F'' = boundedSeriesMap O2 hO2 ζ χ hχ hζ F * boundedSeriesMap O2 hO2 ζ χ hχ hζ F' := by
  apply Subtype.ext
  show χ (ζ _) = χ (ζ _) * χ (ζ _)
  rw [← map_mul χ, ← map_mul ζ]
  congr 2
  apply Subtype.ext
  show map _ F''.1 = map _ F.1 * map _ F'.1
  rw [h, map_mul]

lemma norm_boundedSeriesMap (F : {g : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (χ.comp (constCompletion O2 hO2 ζ)).fieldRange // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g}) :
    ‖boundedSeriesMap O2 hO2 ζ χ hχ hζ F‖ = Desingularization.NonarchimedeanAnalysis.supNorm F.1 := by
  show ‖χ (ζ _)‖ = _
  rw [hχ, hζ]
  exact supNorm_map_of_isometry _ (norm_constRangeEquiv_symm O2 hO2 ζ χ hχ hζ) F.1

lemma boundedSeriesMap_of_eq_C (c : (χ.comp (constCompletion O2 hO2 ζ)).fieldRange)
    (F : {g : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (χ.comp (constCompletion O2 hO2 ζ)).fieldRange // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g}) (h : F.1 = C c) :
    ((boundedSeriesMap O2 hO2 ζ χ hχ hζ F : χ.fieldRange) : Q) = c := by
  rw [coe_boundedSeriesMap]
  have : (⟨map (constRangeEquiv O2 hO2 ζ χ).symm.toRingHom F.1,
      (hO2 _).2 (hasBoundedCoeffs_map_of_isometry _ (norm_constRangeEquiv_symm O2 hO2 ζ χ hχ hζ) F.2)⟩ : O2) =
      constBounded O2 hO2 ((constRangeEquiv O2 hO2 ζ χ).symm c) := by
    apply Subtype.ext
    rw [coe_constBounded]; show map _ F.1 = _; rw [h, map_C]; rfl
  rw [this]
  show (χ.comp (constCompletion O2 hO2 ζ)) ((constRangeEquiv O2 hO2 ζ χ).symm c) = c
  exact RingHom.rangeRestrictFieldEquiv_apply_symm_apply _ c

lemma boundedSeriesMap_of_coeff_eq (g : Gn.O) (F : {g : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (χ.comp (constCompletion O2 hO2 ζ)).fieldRange // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g})
    (h : ∀ I (a : Gn.O), (a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (fiberCoeff hj (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) I) →
      ((coeff I F.1 : (χ.comp (constCompletion O2 hO2 ζ)).fieldRange) : Q) = χ (seriesEmbeddingCompletion hj G Gn f' hf' O2 hO2 ζ a)) :
    ((boundedSeriesMap O2 hO2 ζ χ hχ hζ F : χ.fieldRange) : Q) = χ (seriesEmbeddingCompletion hj G Gn f' hf' O2 hO2 ζ g) := by
  have hcf : ∀ I, (constRangeEquiv O2 hO2 ζ χ).symm (coeff I F.1) = f' (G.ψ (fiberCoeffInBoundedSubalgebra hj G Gn g I)) := by
    intro I
    have hb := (G.O_eq _).1 (fiberCoeffInBoundedSubalgebra hj G Gn g I).2
    have h1 := h I ⟨baseToAll hj (fiberCoeff hj (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) I), (Gn.O_eq _).2 (Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity.hasBoundedCoeffs_baseToAll hj hb)⟩ rfl
    rw [seriesEmbeddingCompletion_of_eq_baseToAll hj G Gn f' hf' O2 hO2 ζ _ (fiberCoeffInBoundedSubalgebra hj G Gn g I) rfl] at h1
    have h2 : coeff I F.1 = constRangeEquiv O2 hO2 ζ χ (f' (G.ψ (fiberCoeffInBoundedSubalgebra hj G Gn g I))) := Subtype.ext h1
    rw [h2, RingEquiv.symm_apply_apply]
  rw [coe_boundedSeriesMap]
  simp only [seriesEmbeddingCompletion, RingHom.comp_apply]
  congr 2
  apply Subtype.ext
  rw [coe_verticalExpansionHom]
  refine MvPowerSeries.ext fun I => ?_
  show coeff I (map _ F.1) = _
  rw [coeff_map, coeff_verticalExpansion]
  exact hcf I

lemma exists_norm_sub_boundedSeriesMap_div_lt [IsUltrametricDist Q]
    (hdense : ∀ (x : H2) (e : ℝ), 0 < e → ∃ a b : O2, ‖x - ζ a / ζ b‖ < e)
    (x : χ.fieldRange) (e : ℝ) (he : 0 < e) :
    ∃ F F', ‖x - boundedSeriesMap O2 hO2 ζ χ hχ hζ F / boundedSeriesMap O2 hO2 ζ χ hχ hζ F'‖ < e := by
  obtain ⟨y, hy⟩ := x.2
  obtain ⟨a, b, hab⟩ := hdense y e he
  let lift : O2 → {g : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (χ.comp (constCompletion O2 hO2 ζ)).fieldRange // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g} :=
    fun a => ⟨map (constRangeEquiv O2 hO2 ζ χ).toRingHom a.1,
      hasBoundedCoeffs_map_of_isometry _ (norm_constRangeEquiv O2 hO2 ζ χ hχ hζ) ((hO2 _).1 a.2)⟩
  have hl : ∀ a : O2, ((boundedSeriesMap O2 hO2 ζ χ hχ hζ (lift a) : χ.fieldRange) : Q) = χ (ζ a) := by
    intro a
    rw [coe_boundedSeriesMap]
    congr 2
    apply Subtype.ext
    refine MvPowerSeries.ext fun I => ?_
    show coeff I (map _ (map _ a.1)) = _
    rw [coeff_map, coeff_map]
    exact (constRangeEquiv O2 hO2 ζ χ).symm_apply_apply _
  refine ⟨lift a, lift b, ?_⟩
  show ‖(x : Q) - ((boundedSeriesMap O2 hO2 ζ χ hχ hζ (lift a) : χ.fieldRange) : Q) /
    ((boundedSeriesMap O2 hO2 ζ χ hχ hζ (lift b) : χ.fieldRange) : Q)‖ < e
  rw [hl, hl, ← hy, ← map_div₀, ← map_sub, hχ]
  exact hab

end

end Desingularization.LogResolution.DeckTransformations.VerticalExpansion
