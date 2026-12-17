import Desingularization.LogResolution.PurelyInseparableApproximation.DeckTransformation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.IsometryResidueCardinal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]

theorem mk_normResidueField_le_of_isometry (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) :
    Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ≤ Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) := by
  classical
  let OP := (NormedField.valuation (K := P)).valuationSubring
  let OQ := (NormedField.valuation (K := Q)).valuationSubring
  have hmem : ∀ x : P, x ∈ OP → i x ∈ OQ := by
    intro x hx
    rw [Valuation.mem_valuationSubring_iff] at hx ⊢
    have h1 : (NormedField.valuation (K := Q)) (i x) = (NormedField.valuation (K := P)) x := by
      ext; simp [NormedField.valuation_apply, hi]
    rw [h1]; exact hx
  let φ : OP →+* OQ :=
    { toFun := fun x => ⟨i x, hmem x x.2⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
  have hloc : IsLocalHom φ := by
    constructor
    intro x hx
    obtain ⟨u, hu⟩ := hx
    have h1 : ((u : OQ) : Q) * ((u⁻¹ : OQˣ) : OQ) = 1 := by
      rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel]; rfl
    rw [hu] at h1
    change i x * _ = 1 at h1
    have hx0 : (x : P) ≠ 0 := by
      intro h0; rw [h0, map_zero, zero_mul] at h1; exact zero_ne_one h1
    have hinv : (i x)⁻¹ = (((u⁻¹ : OQˣ) : OQ) : Q) := (eq_inv_of_mul_eq_one_right h1).symm
    have hmemi : (x : P)⁻¹ ∈ OP := by
      have hq : (i x)⁻¹ ∈ OQ := by rw [hinv]; exact Subtype.property _
      rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply] at hq ⊢
      have : ‖(i x)⁻¹‖₊ = ‖(x : P)⁻¹‖₊ := by ext; simp [hi]
      rw [this] at hq; exact hq
    exact IsUnit.of_mul_eq_one (b := ⟨_, hmemi⟩) (Subtype.ext (by simp [hx0]))
  exact Cardinal.mk_le_of_injective (IsLocalRing.ResidueField.map φ).injective

theorem cardLtResidueField_image_of_isometry (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {S : Set P} (h : Desingularization.LogResolution.DeckTransformations.CardLtResidueField S) : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (i '' S) := by
  have hc := mk_normResidueField_le_of_isometry i hi
  exact ⟨(Cardinal.mk_image_le).trans_lt (h.1.trans_le hc), h.2.trans_le hc⟩

theorem cardLtResidueField_range_comp_of_isometry {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra k P] [Algebra k Q]
    (η : K →ₐ[k] P) (i : P →ₐ[k] Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (h : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) :
    Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range (i.comp η)) := by
  have := cardLtResidueField_image_of_isometry (i : P →+* Q) hi h
  rwa [← Set.range_comp] at this
end

theorem cardLtResidueField_range {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}
    (Y : DescentLevel p η t j hj κ) : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η) := by
  have hiso : ∀ x : Y.P₀, ‖Y.i₀ x‖ = ‖x‖ := by
    intro x
    rw [← Y.ξ_C x, Y.ξ_iso]
    have : ((algebraMap Y.P₀ Y.O x : Y.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) = C x := rfl
    rw [this]
    unfold Desingularization.NonarchimedeanAnalysis.supNorm
    refine le_antisymm (ciSup_le fun I => ?_) ?_
    · rw [coeff_C]; split_ifs <;> simp
    · refine le_trans (le_of_eq ?_) (le_ciSup (f := fun I => ‖coeff I (C x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀)‖) ?_ 0)
      · simp
      · refine ⟨‖x‖, ?_⟩
        rintro _ ⟨I, rfl⟩
        simp only [coeff_C]; split_ifs <;> simp
  have hc := mk_normResidueField_le_of_isometry (Y.i₀ : Y.P₀ →+* P) hiso
  have h0 := Y.small₀
  have hK : Cardinal.mk (Set.range η) ≤ Cardinal.mk (Set.range Y.ι₀) := by
    have hinj : Function.Injective Y.ι₀ := Y.ι₀.toRingHom.injective
    rw [Cardinal.mk_range_eq _ hinj]
    exact Cardinal.mk_range_le
  exact ⟨hK.trans_lt (h0.1.trans_le hc), h0.2.trans_le hc⟩

end Desingularization.LogResolution.AnalyticFrames.IsometryResidueCardinal
