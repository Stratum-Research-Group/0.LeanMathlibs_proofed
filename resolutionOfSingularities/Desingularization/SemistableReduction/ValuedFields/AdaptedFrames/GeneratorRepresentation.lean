import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ExtendedSupNorm
open MvPowerSeries Filter Topology
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : ChartDatum p η t j hj .top)

def toValueMonoid (h : Y.S.M) : Y.S₀.M := ⟨(h : K), Y.M_eq ▸ h.2⟩

lemma hasBoundedCoeffs_initialMap (h : Y.S₀.M) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (Y.S₀.Φ h) := ⟨_, fun I => Y.S₀.vc.contr h I⟩

noncomputable def mapIntegers (h : Y.S₀.M) : Y.O := ⟨Y.S₀.Φ h, (Y.O_eq _).2 (hasBoundedCoeffs_initialMap Y h)⟩

lemma generator_integralMap (h : Y.S₀.M) : Y.ξ (mapIntegers Y h) = η h := Y.ξ_L h _ rfl

noncomputable def coefficient {r : ℕ} (h : Fin r → Y.S.M) (s : Fin r) (I : valuationVector n j →₀ ℕ) : Y.Kj :=
  inclusion Y ⟨coordinateValuation hj (Y.S₀.Φ (toValueMonoid Y (h s))) I, hasBoundedCoeffs_coeffVector hj (hasBoundedCoeffs_initialMap Y _) I⟩

lemma norm_coeff_le {r : ℕ} (h : Fin r → Y.S.M) (s : Fin r) (I : valuationVector n j →₀ ℕ) :
    ‖coefficient Y h s I‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (Y.S₀.Φ (toValueMonoid Y (h s))) := by
  rw [coefficient, norm_embedding]; exact supNorm_coeffVector_le hj (hasBoundedCoeffs_initialMap Y _) I

lemma coeff_mem {r : ℕ} (h : Fin r → Y.S.M) (s : Fin r) (I : valuationVector n j →₀ ℕ) :
    coefficient Y h s I ∈ (inclusion Y).range := ⟨_, rfl⟩

theorem exists_representation_generator {r : ℕ} (c : Fin r → Y.Kj) (h : Fin r → Y.S.M) :
    ‖∑ s, (c s : P) * η (h s)‖ = IsNonzero (coefficient Y h) c := by
  classical
  set f : Fin r → MvPowerSeries (valuationVector n j) Y.Kj := fun s I => coefficient Y h s I with hf
  have hfb : ∀ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (f s) := fun s => ⟨_, fun I => norm_coeff_le Y h s I⟩
  have hζf : ∀ s, (Y.ζ ⟨f s, hfb s⟩ : P) = η (h s) := by
    intro s
    rw [Y.ζ_O (mapIntegers Y (toValueMonoid Y (h s))) ⟨f s, hfb s⟩ (fun I a ha => by
      show ((coefficient Y h s I : Y.Kj) : P) = _
      rw [coefficient, embedding_val]; congr 1; exact Subtype.ext ha.symm), generator_integralMap]
    rfl
  have hbS : ∀ S : Finset (Fin r), Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (∑ s ∈ S, C (c s) * f s) := fun S =>
    SeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => SeriesComposition.hasBoundedCoeffs_mul (SeriesComposition.hasBoundedCoeffs_C _) (hfb s)
  have hsum : ∀ (S : Finset (Fin r)) (hb : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (∑ s ∈ S, C (c s) * f s)),
      (Y.ζ ⟨_, hb⟩ : P) = ∑ s ∈ S, (c s : P) * η (h s) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro hb
      conv_rhs => rw [Finset.sum_empty]
      have := Y.ζ_C 0 ⟨_, hb⟩ (by simp)
      simpa using this
    | insert a S ha ih =>
      intro hb
      have hCa : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (C (c a) * f a) := SeriesComposition.hasBoundedCoeffs_mul (SeriesComposition.hasBoundedCoeffs_C _) (hfb a)
      conv_rhs => rw [Finset.sum_insert ha]
      rw [Y.ζ_add ⟨_, hCa⟩ ⟨_, hbS S⟩ ⟨_, hb⟩ (by simp [Finset.sum_insert ha]), Subfield.coe_add,
        ih (hbS S), Y.ζ_mul ⟨_, SeriesComposition.hasBoundedCoeffs_C (c a)⟩ ⟨_, hfb a⟩ ⟨_, hCa⟩ rfl, Subfield.coe_mul,
        Y.ζ_C (c a) ⟨_, SeriesComposition.hasBoundedCoeffs_C (c a)⟩ rfl, hζf]
  have hb := hbS Finset.univ
  have hζ := hsum Finset.univ hb
  rw [← hζ]
  show ‖Y.ζ ⟨_, hb⟩‖ = _
  rw [Y.ζ_iso]
  unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm IsNonzero
  congr 1; ext I
  rw [map_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_C_mul]; rfl

theorem norm_inclusion_sum {r : ℕ} (g : Fin r → series j Y.P₀) (hg : ∀ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (g s)) (h : Fin r → Y.S.M) :
    ‖∑ s, ((inclusion Y ⟨g s, hg s⟩ : Y.Kj) : P) * η (h s)‖ = chartWeight Y.S₀ hj g (fun s => toValueMonoid Y (h s)) := by
  have e : ∑ s, ((inclusion Y ⟨g s, hg s⟩ : Y.Kj) : P) * η (h s) =
      Y.ξ (∑ s, liftIntegers Y ⟨g s, hg s⟩ * mapIntegers Y (toValueMonoid Y (h s))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, generator_integralMap, embedding_val]; rfl
  rw [e, Y.ξ_iso]
  unfold chartWeight
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  rfl

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition
