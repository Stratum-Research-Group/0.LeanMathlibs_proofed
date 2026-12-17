import Desingularization.LogResolution.OrthonormalFrames.EvalTsumNormBound
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ModelCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

lemma varsSubset_map {σ : Type} {A B : Type u} [CommRing A] [CommRing B] (i : A →+* B) (S : Set σ)
    {F : MvPowerSeries σ A} (hF : Desingularization.NonarchimedeanAnalysis.VarsSubset S F) : Desingularization.NonarchimedeanAnalysis.VarsSubset S (map i F) := by
  intro I hI m hm
  refine hF I (fun h => hI ?_) m hm
  rw [coeff_map, h, map_zero]

lemma baseSubfield_le_state_model (Y : TaylorData L) : baseSubfield k t j ≤ Y.S.M := by
  unfold baseSubfield
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨m, hm, rfl⟩
  exact Y.S.base_mem ⟨m, hm⟩

lemma apply_baseSubfield_eq_C_of_baseElement {Q : Type u} [Field Q] [Algebra k Q] {m' : ℕ} (Y : TaylorData L)
    (F : Y.S.M →ₐ[k] MvPowerSeries (Fin m') Q) (Q' : K →ₐ[k] Q)
    (hgen : ∀ a : Fin j, F (baseElement Y a) = C (Q' (t (Fin.castLE hj a)))) :
    ∀ y : K, ∀ hy : y ∈ baseSubfield k t j, F ⟨y, baseSubfield_le_state_model Y hy⟩ = C (Q' y) := by
  intro y hy
  unfold baseSubfield at hy
  induction hy using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨m, hm, rfl⟩ := hz
    have : (⟨t m, baseSubfield_le_state_model Y (IntermediateField.subset_adjoin _ _ ⟨m, hm, rfl⟩)⟩ : Y.S.M) = baseElement Y ⟨m, hm⟩ :=
      Subtype.ext rfl
    rw [this, hgen]; rfl
  | algebraMap c =>
    have : (⟨algebraMap k K c, baseSubfield_le_state_model Y (IntermediateField.algebraMap_mem _ c)⟩ : Y.S.M) =
      algebraMap k Y.S.M c := rfl
    rw [this, F.commutes, MvPowerSeries.algebraMap_apply, Q'.commutes]
  | add x y hx hy ihx ihy =>
    have : (⟨x + y, baseSubfield_le_state_model Y (add_mem hx hy)⟩ : Y.S.M) = ⟨x, baseSubfield_le_state_model Y hx⟩ + ⟨y, baseSubfield_le_state_model Y hy⟩ := rfl
    rw [this, map_add, ihx, ihy, map_add, map_add]
  | mul x y hx hy ihx ihy =>
    have : (⟨x * y, baseSubfield_le_state_model Y (mul_mem hx hy)⟩ : Y.S.M) = ⟨x, baseSubfield_le_state_model Y hx⟩ * ⟨y, baseSubfield_le_state_model Y hy⟩ := rfl
    rw [this, map_mul, ihx, ihy, map_mul, map_mul]
  | inv x hx ihx =>
    by_cases h0 : x = 0
    · subst h0
      have : (⟨(0 : K)⁻¹, baseSubfield_le_state_model Y (inv_mem hx)⟩ : Y.S.M) = 0 := Subtype.ext (by simp)
      rw [this, map_zero, _root_.inv_zero, map_zero, map_zero]
    · have e1 : (⟨x, baseSubfield_le_state_model Y hx⟩ : Y.S.M) * ⟨x⁻¹, baseSubfield_le_state_model Y (inv_mem hx)⟩ = 1 :=
        Subtype.ext (by simp [h0])
      have e2 := congrArg F e1
      rw [map_mul, map_one, ihx] at e2
      have e3 : C (Q' x) * C (Q' x⁻¹) = (1 : MvPowerSeries (Fin m') Q) := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ h0, map_one, map_one]
      calc F ⟨x⁻¹, baseSubfield_le_state_model Y (inv_mem hx)⟩
          = (C (Q' x⁻¹) * C (Q' x)) * F ⟨x⁻¹, baseSubfield_le_state_model Y (inv_mem hx)⟩ := by
            rw [mul_comm (C (Q' x⁻¹)) (C (Q' x)), e3, one_mul]
        _ = C (Q' x⁻¹) * (C (Q' x) * F ⟨x⁻¹, baseSubfield_le_state_model Y (inv_mem hx)⟩) := mul_assoc _ _ _
        _ = C (Q' x⁻¹) := by rw [e2, mul_one]

end Desingularization.LogResolution.DeckTransformations.ModelCoordinates
