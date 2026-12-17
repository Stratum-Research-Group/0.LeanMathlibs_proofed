import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.IntermediateFieldRadical
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RamificationExpansion
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

lemma isBounded_map_of_isometry {σ : Type} {A B : Type*} [NormedField A] [NormedField B] (φ : A →+* B)
    (hφ : ∀ x, ‖φ x‖ = ‖x‖) {g : MvPowerSeries σ A} (hg : IsBounded g) : IsBounded (map φ g) := by
  obtain ⟨C', hC⟩ := hg
  exact ⟨C', fun I => by rw [coeff_map, hφ]; exact hC I⟩

lemma iSup_norm_map_of_isometry {σ : Type} {A B : Type*} [NormedField A] [NormedField B] (φ : A →+* B)
    (hφ : ∀ x, ‖φ x‖ = ‖x‖) (g : MvPowerSeries σ A) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (map φ g) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g := by
  unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm; simp_rw [coeff_map, hφ]

section
variable {p n j : ℕ} {P : Type u} [NormedField P] (hj : j ≤ n) (G : GlobalFrame p j P) (Gn : GlobalFrame p n P)
  {H H2 Q : Type u} [NormedField H] [NormedField H2] [NormedField Q]
  (f' : G.E →+* H) (hf' : ∀ x, ‖f' x‖ = ‖x‖)
  (O2 : Subring (MvPowerSeries (valuationVector n j) H)) (hO2 : ∀ f, f ∈ O2 ↔ IsBounded f) (ζ : O2 →+* H2)
  (χ : H2 →+* Q) (hχ : ∀ x, ‖χ x‖ = ‖x‖) (hζ : ∀ f : O2, ‖ζ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries (valuationVector n j) H))

noncomputable def extensionResidueField : H ≃+* (χ.comp (baseResidueField O2 hO2 ζ)).fieldRange :=
  (χ.comp (baseResidueField O2 hO2 ζ)).rangeRestrictFieldEquiv

include hχ hζ in
lemma norm_ramificationMap (y : H) : ‖extensionResidueField O2 hO2 ζ χ y‖ = ‖y‖ := by
  show ‖χ (baseResidueField O2 hO2 ζ y)‖ = _; rw [hχ, norm_residueUnit O2 hO2 ζ hζ]

include hχ hζ in
lemma norm_ramificationMap_symm (x : (χ.comp (baseResidueField O2 hO2 ζ)).fieldRange) : ‖(extensionResidueField O2 hO2 ζ χ).symm x‖ = ‖x‖ := by
  conv_rhs => rw [← (extensionResidueField O2 hO2 ζ χ).apply_symm_apply x]
  rw [norm_ramificationMap O2 hO2 ζ χ hχ hζ]

noncomputable def rootOfUnity (F : {g : MvPowerSeries (valuationVector n j) (χ.comp (baseResidueField O2 hO2 ζ)).fieldRange // IsBounded g}) :
    χ.fieldRange :=
  ⟨χ (ζ ⟨map (extensionResidueField O2 hO2 ζ χ).symm.toRingHom F.1,
    (hO2 _).2 (isBounded_map_of_isometry _ (norm_ramificationMap_symm O2 hO2 ζ χ hχ hζ) F.2)⟩), ⟨_, rfl⟩⟩

lemma embedding_coe (F : {g : MvPowerSeries (valuationVector n j) (χ.comp (baseResidueField O2 hO2 ζ)).fieldRange // IsBounded g}) :
    ((rootOfUnity O2 hO2 ζ χ hχ hζ F : χ.fieldRange) : Q) = χ (ζ ⟨map (extensionResidueField O2 hO2 ζ χ).symm.toRingHom F.1,
      (hO2 _).2 (isBounded_map_of_isometry _ (norm_ramificationMap_symm O2 hO2 ζ χ hχ hζ) F.2)⟩) := rfl

lemma embedding_add (F F' F'' : {g : MvPowerSeries (valuationVector n j) (χ.comp (baseResidueField O2 hO2 ζ)).fieldRange // IsBounded g})
    (h : F''.1 = F.1 + F'.1) :
    rootOfUnity O2 hO2 ζ χ hχ hζ F'' = rootOfUnity O2 hO2 ζ χ hχ hζ F + rootOfUnity O2 hO2 ζ χ hχ hζ F' := by
  apply Subtype.ext
  show χ (ζ _) = χ (ζ _) + χ (ζ _)
  rw [← map_add χ, ← map_add ζ]
  congr 2
  apply Subtype.ext
  show map _ F''.1 = map _ F.1 + map _ F'.1
  rw [h, map_add]

lemma embedding_mul (F F' F'' : {g : MvPowerSeries (valuationVector n j) (χ.comp (baseResidueField O2 hO2 ζ)).fieldRange // IsBounded g})
    (h : F''.1 = F.1 * F'.1) :
    rootOfUnity O2 hO2 ζ χ hχ hζ F'' = rootOfUnity O2 hO2 ζ χ hχ hζ F * rootOfUnity O2 hO2 ζ χ hχ hζ F' := by
  apply Subtype.ext
  show χ (ζ _) = χ (ζ _) * χ (ζ _)
  rw [← map_mul χ, ← map_mul ζ]
  congr 2
  apply Subtype.ext
  show map _ F''.1 = map _ F.1 * map _ F'.1
  rw [h, map_mul]

lemma isometry_embedding (F : {g : MvPowerSeries (valuationVector n j) (χ.comp (baseResidueField O2 hO2 ζ)).fieldRange // IsBounded g}) :
    ‖rootOfUnity O2 hO2 ζ χ hχ hζ F‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F.1 := by
  show ‖χ (ζ _)‖ = _
  rw [hχ, hζ]
  exact iSup_norm_map_of_isometry _ (norm_ramificationMap_symm O2 hO2 ζ χ hχ hζ) F.1

lemma embedding_C (c : (χ.comp (baseResidueField O2 hO2 ζ)).fieldRange)
    (F : {g : MvPowerSeries (valuationVector n j) (χ.comp (baseResidueField O2 hO2 ζ)).fieldRange // IsBounded g}) (h : F.1 = C c) :
    ((rootOfUnity O2 hO2 ζ χ hχ hζ F : χ.fieldRange) : Q) = c := by
  rw [embedding_coe]
  have : (⟨map (extensionResidueField O2 hO2 ζ χ).symm.toRingHom F.1,
      (hO2 _).2 (isBounded_map_of_isometry _ (norm_ramificationMap_symm O2 hO2 ζ χ hχ hζ) F.2)⟩ : O2) =
      completionMap O2 hO2 ((extensionResidueField O2 hO2 ζ χ).symm c) := by
    apply Subtype.ext
    rw [coe_constantsMap]; show map _ F.1 = _; rw [h, map_C]; rfl
  rw [this]
  show (χ.comp (baseResidueField O2 hO2 ζ)) ((extensionResidueField O2 hO2 ζ χ).symm c) = c
  exact RingHom.rangeRestrictFieldEquiv_apply_symm_apply _ c

lemma embedding_valuationRing (g : Gn.O) (F : {g : MvPowerSeries (valuationVector n j) (χ.comp (baseResidueField O2 hO2 ζ)).fieldRange // IsBounded g})
    (h : ∀ I (a : Gn.O), (a : series n P) = chartLift hj (coordinateValuation hj (g : series n P) I) →
      ((coeff I F.1 : (χ.comp (baseResidueField O2 hO2 ζ)).fieldRange) : Q) = χ (baseComparisonMap hj G Gn f' hf' O2 hO2 ζ a)) :
    ((rootOfUnity O2 hO2 ζ χ hχ hζ F : χ.fieldRange) : Q) = χ (baseComparisonMap hj G Gn f' hf' O2 hO2 ζ g) := by
  have hcf : ∀ I, (extensionResidueField O2 hO2 ζ χ).symm (coeff I F.1) = f' (G.ψ (coordinateValuationSubring hj G Gn g I)) := by
    intro I
    have hb := (G.O_eq _).1 (coordinateValuationSubring hj G Gn g I).2
    have h1 := h I ⟨chartLift hj (coordinateValuation hj (g : series n P) I), (Gn.O_eq _).2 (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ShiftVariableChange.hasBoundedCoeffs_shift hj hb)⟩ rfl
    rw [distinguishedElement_lift hj G Gn f' hf' O2 hO2 ζ _ (coordinateValuationSubring hj G Gn g I) rfl] at h1
    have h2 : coeff I F.1 = extensionResidueField O2 hO2 ζ χ (f' (G.ψ (coordinateValuationSubring hj G Gn g I))) := Subtype.ext h1
    rw [h2, RingEquiv.symm_apply_apply]
  rw [embedding_coe]
  simp only [baseComparisonMap, RingHom.comp_apply]
  congr 2
  apply Subtype.ext
  rw [expand_coe]
  refine MvPowerSeries.ext fun I => ?_
  show coeff I (map _ F.1) = _
  rw [coeff_map, coeff_expSeries]
  exact hcf I

lemma denseRange_embedding [IsUltrametricDist Q]
    (hdense : ∀ (x : H2) (e : ℝ), 0 < e → ∃ a b : O2, ‖x - ζ a / ζ b‖ < e)
    (x : χ.fieldRange) (e : ℝ) (he : 0 < e) :
    ∃ F F', ‖x - rootOfUnity O2 hO2 ζ χ hχ hζ F / rootOfUnity O2 hO2 ζ χ hχ hζ F'‖ < e := by
  obtain ⟨y, hy⟩ := x.2
  obtain ⟨a, b, hab⟩ := hdense y e he
  let lift : O2 → {g : MvPowerSeries (valuationVector n j) (χ.comp (baseResidueField O2 hO2 ζ)).fieldRange // IsBounded g} :=
    fun a => ⟨map (extensionResidueField O2 hO2 ζ χ).toRingHom a.1,
      isBounded_map_of_isometry _ (norm_ramificationMap O2 hO2 ζ χ hχ hζ) ((hO2 _).1 a.2)⟩
  have hl : ∀ a : O2, ((rootOfUnity O2 hO2 ζ χ hχ hζ (lift a) : χ.fieldRange) : Q) = χ (ζ a) := by
    intro a
    rw [embedding_coe]
    congr 2
    apply Subtype.ext
    refine MvPowerSeries.ext fun I => ?_
    show coeff I (map _ (map _ a.1)) = _
    rw [coeff_map, coeff_map]
    exact (extensionResidueField O2 hO2 ζ χ).symm_apply_apply _
  refine ⟨lift a, lift b, ?_⟩
  show ‖(x : Q) - ((rootOfUnity O2 hO2 ζ χ hχ hζ (lift a) : χ.fieldRange) : Q) /
    ((rootOfUnity O2 hO2 ζ χ hχ hζ (lift b) : χ.fieldRange) : Q)‖ < e
  rw [hl, hl, ← hy, ← map_div₀, ← map_sub, hχ]
  exact hab

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RamificationExpansion
