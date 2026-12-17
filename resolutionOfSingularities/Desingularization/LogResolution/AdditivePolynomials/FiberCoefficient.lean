import Desingularization.LogResolution.AdditivePolynomials.Displacement
open MvPowerSeries Filter Topology
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top)

def castToBase (h : Y.S.M) : Y.S₀.M := ⟨(h : K), Y.M_eq ▸ h.2⟩

lemma hasBoundedCoeffs_seriesMap (h : Y.S₀.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.S₀.Φ h) := ⟨_, fun I => Y.S₀.vc.contr h I⟩

noncomputable def seriesMapBounded (h : Y.S₀.M) : Y.O := ⟨Y.S₀.Φ h, (Y.O_eq _).2 (hasBoundedCoeffs_seriesMap Y h)⟩

lemma boundedEval_seriesMapBounded (h : Y.S₀.M) : Y.ξ (seriesMapBounded Y h) = η h := Y.ξ_L h _ rfl

noncomputable def fiberCoeff {r : ℕ} (h : Fin r → Y.S.M) (s : Fin r) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Y.Kj :=
  ofBoundedBaseSeries Y ⟨Desingularization.LogResolution.DeckTransformations.fiberCoeff hj (Y.S₀.Φ (castToBase Y (h s))) I, hasBoundedCoeffs_fiberCoeff hj (hasBoundedCoeffs_seriesMap Y _) I⟩

lemma norm_fiberCoeff_le {r : ℕ} (h : Fin r → Y.S.M) (s : Fin r) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    ‖fiberCoeff Y h s I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (Y.S₀.Φ (castToBase Y (h s))) := by
  rw [fiberCoeff, norm_ofBoundedBaseSeries]; exact supNorm_fiberCoeff_le hj (hasBoundedCoeffs_seriesMap Y _) I

lemma fiberCoeff_mem_range {r : ℕ} (h : Fin r → Y.S.M) (s : Fin r) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    fiberCoeff Y h s I ∈ (ofBoundedBaseSeries Y).range := ⟨_, rfl⟩

theorem norm_sum_mul_eq_combinationSupNorm {r : ℕ} (c : Fin r → Y.Kj) (h : Fin r → Y.S.M) :
    ‖∑ s, (c s : P) * η (h s)‖ = combinationSupNorm (fiberCoeff Y h) c := by
  classical
  set f : Fin r → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Y.Kj := fun s I => fiberCoeff Y h s I with hf
  have hfb : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f s) := fun s => ⟨_, fun I => norm_fiberCoeff_le Y h s I⟩
  have hζf : ∀ s, (Y.ζ ⟨f s, hfb s⟩ : P) = η (h s) := by
    intro s
    rw [Y.ζ_O (seriesMapBounded Y (castToBase Y (h s))) ⟨f s, hfb s⟩ (fun I a ha => by
      show ((fiberCoeff Y h s I : Y.Kj) : P) = _
      rw [fiberCoeff, ofBoundedBaseSeries_val]; congr 1; exact Subtype.ext ha.symm), boundedEval_seriesMapBounded]
    rfl
  have hbS : ∀ S : Finset (Fin r), Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s ∈ S, C (c s) * f s) := fun S =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hfb s)
  have hsum : ∀ (S : Finset (Fin r)) (hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s ∈ S, C (c s) * f s)),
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
      have hCa : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (C (c a) * f a) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hfb a)
      conv_rhs => rw [Finset.sum_insert ha]
      rw [Y.ζ_add ⟨_, hCa⟩ ⟨_, hbS S⟩ ⟨_, hb⟩ (by simp [Finset.sum_insert ha]), Subfield.coe_add,
        ih (hbS S), Y.ζ_mul ⟨_, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C (c a)⟩ ⟨_, hfb a⟩ ⟨_, hCa⟩ rfl, Subfield.coe_mul,
        Y.ζ_C (c a) ⟨_, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C (c a)⟩ rfl, hζf]
  have hb := hbS Finset.univ
  have hζ := hsum Finset.univ hb
  rw [← hζ]
  show ‖Y.ζ ⟨_, hb⟩‖ = _
  rw [Y.ζ_iso]
  unfold Desingularization.NonarchimedeanAnalysis.supNorm combinationSupNorm
  congr 1; ext I
  rw [map_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_C_mul]; rfl

theorem norm_sum_ofBoundedBaseSeries_mul_eq_tensorNorm {r : ℕ} (g : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hg : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g s)) (h : Fin r → Y.S.M) :
    ‖∑ s, ((ofBoundedBaseSeries Y ⟨g s, hg s⟩ : Y.Kj) : P) * η (h s)‖ = tensorNorm Y.S₀ hj g (fun s => castToBase Y (h s)) := by
  have e : ∑ s, ((ofBoundedBaseSeries Y ⟨g s, hg s⟩ : Y.Kj) : P) * η (h s) =
      Y.ξ (∑ s, extendBoundedSeries Y ⟨g s, hg s⟩ * seriesMapBounded Y (castToBase Y (h s))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, boundedEval_seriesMapBounded, ofBoundedBaseSeries_val]; rfl
  rw [e, Y.ξ_iso]
  unfold tensorNorm
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  rfl

end
end Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition
