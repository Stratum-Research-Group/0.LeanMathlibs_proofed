import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.HullReduction
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedHull

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma isRestricted_aeval {ι : Type} {y : ι → MvPowerSeries (Fin m) P} (hy : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (y l))
    (G : MvPolynomial ι P) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (MvPolynomial.aeval y G) := by
  induction G using MvPolynomial.induction_on with
  | C c => simpa [MvPowerSeries.algebraMap_apply] using Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_C (σ := Fin m) c
  | add f g hf hg =>
    rw [map_add]
    exact Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_add hf hg
  | mul_X f i hf =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_mul hf (hy i)

theorem algebraicIndependent_of_gaussNorm {y : Fin m → MvPowerSeries (Fin m) P} (hr : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (y l))
    (hi : ∀ l, IntegralityCondition (y l))
    (hg : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ supNorm (MvPolynomial.aeval y G)) :
    AlgebraicIndependent (residue P) fun l => Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction (y l) := by
  classical
  rw [AlgebraicIndependent, injective_iff_map_eq_zero]
  intro G hG
  by_contra hne
  obtain ⟨G', rfl⟩ := MvPolynomial.map_surjective (IsLocalRing.residue (divisorRing P))
    IsLocalRing.residue_surjective G
  obtain ⟨hI, hr0⟩ := reduction_aeval hi G'
  rw [hG] at hr0
  have hlt := supNorm_lt_one (isRestricted_aeval hr _) hI hr0
  obtain ⟨I₀, hI₀⟩ : ∃ I₀, (G'.map (IsLocalRing.residue (divisorRing P))).coeff I₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (MvPolynomial.ext _ _ (by simpa using h))
  rw [MvPolynomial.coeff_map, HullDynamics.ActionFiltration.residue_ne_zero_iff] at hI₀
  have key := hg (G'.map (divisorRing P).subtype) I₀
  rw [MvPolynomial.coeff_map] at key
  simp only [ValuationSubring.coe_subtype] at key
  rw [hI₀] at key
  linarith

end

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {m : ℕ}

def valuationRing (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) : divisorRing P →+* divisorRing Q where
  toFun a := ⟨i a, mem_valuationRing.2 (by rw [hi]; exact mem_valuationRing.1 a.2)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

instance instIsLocalRingValuationRing (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) : IsLocalHom (valuationRing i hi) where
  map_nonunit a ha := by
    rw [isUnit_valuationRing_iff] at ha ⊢
    rw [← hi]
    exact ha

noncomputable def ringInclusion (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) : residue P →+* residue Q :=
  IsLocalRing.ResidueField.map (valuationRing i hi)

lemma reduction_map (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {f : MvPowerSeries (Fin m) P} (hf : IntegralityCondition f) :
    Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction (MvPowerSeries.map i f) = MvPowerSeries.map (ringInclusion i hi) (Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction f) := by
  have hf' : IntegralityCondition (MvPowerSeries.map i f) := fun I => by rw [coeff_map, hi]; exact hf I
  ext I
  rw [coeff_reduction hf', coeff_map (ringInclusion i hi), coeff_reduction hf]
  unfold ringInclusion
  rw [IsLocalRing.ResidueField.map_residue]
  congr 1

lemma isIntegral_pow {f : MvPowerSeries (Fin m) P} (hf : IntegralityCondition f) : ∀ q : ℕ, IntegralityCondition (f ^ q)
  | 0 => by simpa using isIntegral_C (P := P) (m := m) (c := 1) (by simp)
  | q + 1 => by
    rw [pow_succ]
    exact isIntegral_mul (isIntegral_pow hf q) hf

lemma reduction_pow {f : MvPowerSeries (Fin m) P} (hf : IntegralityCondition f) (q : ℕ) : Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction (f ^ q) = Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction f ^ q := by
  induction q with
  | zero => simp [reduction_one]
  | succ q ih => rw [pow_succ, reduction_mul (isIntegral_pow hf q) hf, ih, pow_succ]

theorem algebraicIndependent_variables (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {y : Fin m → MvPowerSeries (Fin m) P}
    (hr : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (y l)) (hint : ∀ l, IntegralityCondition (y l))
    (hg : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ supNorm (MvPolynomial.aeval y G))
    {q : ℕ} (hq : 0 < q) :
    AlgebraicIndependent (residue Q) fun l => Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction (MvPowerSeries.map i (y l ^ q)) := by
  have h1 := algebraicIndependent_map (ringInclusion i hi) _ (algebraicIndependent_pow _ (algebraicIndependent_of_gaussNorm hr hint hg) hq)
  have e : (fun l => Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction (MvPowerSeries.map i (y l ^ q))) =
      fun l => MvPowerSeries.map (ringInclusion i hi) (Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration.reduction (y l) ^ q) := by
    funext l
    rw [reduction_map i hi (isIntegral_pow (hint l) q), reduction_pow (hint l)]
  rw [e]
  exact h1

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedHull
