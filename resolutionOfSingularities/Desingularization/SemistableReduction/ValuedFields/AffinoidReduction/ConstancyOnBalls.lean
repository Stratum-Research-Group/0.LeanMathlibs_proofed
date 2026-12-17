import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.IntegralEvaluationBound
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HullSubstitution
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → series j P} {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E}

lemma dependsOnly_map {σ : Type} {A B : Type u} [CommRing A] [CommRing B] (i : A →+* B) (S : Set σ)
    {F : MvPowerSeries σ A} (hF : SupportedIn S F) : SupportedIn S (map i F) := by
  intro I hI m hm
  refine hF I (fun h => hI ?_) m hm
  rw [coeff_map, h, map_zero]

lemma ball_le (Y : TowerLayer L) : chartBasis k t j ≤ Y.S.M := by
  unfold chartBasis
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨m, hm, rfl⟩
  exact Y.S.base_mem ⟨m, hm⟩

lemma const_on_ball {Q : Type u} [Field Q] [Algebra k Q] {m' : ℕ} (Y : TowerLayer L)
    (F : Y.S.M →ₐ[k] MvPowerSeries (Fin m') Q) (Q' : K →ₐ[k] Q)
    (hgen : ∀ a : Fin j, F (translationBound Y a) = C (Q' (t (Fin.castLE hj a)))) :
    ∀ y : K, ∀ hy : y ∈ chartBasis k t j, F ⟨y, ball_le Y hy⟩ = C (Q' y) := by
  intro y hy
  unfold chartBasis at hy
  induction hy using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨m, hm, rfl⟩ := hz
    have : (⟨t m, ball_le Y (IntermediateField.subset_adjoin _ _ ⟨m, hm, rfl⟩)⟩ : Y.S.M) = translationBound Y ⟨m, hm⟩ :=
      Subtype.ext rfl
    rw [this, hgen]; rfl
  | algebraMap c =>
    have : (⟨algebraMap k K c, ball_le Y (IntermediateField.algebraMap_mem _ c)⟩ : Y.S.M) =
      algebraMap k Y.S.M c := rfl
    rw [this, F.commutes, MvPowerSeries.algebraMap_apply, Q'.commutes]
  | add x y hx hy ihx ihy =>
    have : (⟨x + y, ball_le Y (add_mem hx hy)⟩ : Y.S.M) = ⟨x, ball_le Y hx⟩ + ⟨y, ball_le Y hy⟩ := rfl
    rw [this, map_add, ihx, ihy, map_add, map_add]
  | mul x y hx hy ihx ihy =>
    have : (⟨x * y, ball_le Y (mul_mem hx hy)⟩ : Y.S.M) = ⟨x, ball_le Y hx⟩ * ⟨y, ball_le Y hy⟩ := rfl
    rw [this, map_mul, ihx, ihy, map_mul, map_mul]
  | inv x hx ihx =>
    by_cases h0 : x = 0
    · subst h0
      have : (⟨(0 : K)⁻¹, ball_le Y (inv_mem hx)⟩ : Y.S.M) = 0 := Subtype.ext (by simp)
      rw [this, map_zero, _root_.inv_zero, map_zero, map_zero]
    · have e1 : (⟨x, ball_le Y hx⟩ : Y.S.M) * ⟨x⁻¹, ball_le Y (inv_mem hx)⟩ = 1 :=
        Subtype.ext (by simp [h0])
      have e2 := congrArg F e1
      rw [map_mul, map_one, ihx] at e2
      have e3 : C (Q' x) * C (Q' x⁻¹) = (1 : MvPowerSeries (Fin m') Q) := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ h0, map_one, map_one]
      calc F ⟨x⁻¹, ball_le Y (inv_mem hx)⟩
          = (C (Q' x⁻¹) * C (Q' x)) * F ⟨x⁻¹, ball_le Y (inv_mem hx)⟩ := by
            rw [mul_comm (C (Q' x⁻¹)) (C (Q' x)), e3, one_mul]
        _ = C (Q' x⁻¹) * (C (Q' x) * F ⟨x⁻¹, ball_le Y (inv_mem hx)⟩) := mul_assoc _ _ _
        _ = C (Q' x⁻¹) := by rw [e2, mul_one]

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HullSubstitution
