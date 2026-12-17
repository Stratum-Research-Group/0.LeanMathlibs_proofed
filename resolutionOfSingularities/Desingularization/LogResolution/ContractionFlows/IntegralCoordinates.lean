import Desingularization.LogResolution.ContractionFlows.IntegersSeriesInclusion
import Desingularization.LogResolution.ContractionFlows.CoeffNormLeOneSubst
import Desingularization.LogResolution.ContractionFlows.IterateEqZeroExpansion
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasSubst_of_coeffNormLeOne (c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hc : ∀ m, CoeffNormLeOne (c m) ∧ constantCoeff (c m) = 0) : HasSubst c :=
  hasSubst_of_constantCoeff_zero (fun m => (hc m).2)

lemma constantCoeff_subst_of_constantCoeff_eq_zero {c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : ∀ m, constantCoeff (c m) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    constantCoeff (subst c f) = constantCoeff f := by
  have ha : HasSubst c := hasSubst_of_constantCoeff_zero hc
  have h1 : constantCoeff (subst c (f - C (constantCoeff f))) = 0 :=
    constantCoeff_subst_eq_zero ha hc (by simp)
  have h2 : subst c (C (constantCoeff f) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (constantCoeff f) := by
    have := (substAlgHom ha).commutes (constantCoeff f)
    rw [coe_substAlgHom] at this
    simpa [MvPowerSeries.algebraMap_apply] using this
  rw [subst_sub ha, h2, map_sub, constantCoeff_C] at h1
  exact sub_eq_zero.1 h1

lemma hasBoundedCoeffs_subst {c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : ∀ m, CoeffNormLeOne (c m) ∧ constantCoeff (c m) = 0) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst c g) := by
  obtain ⟨B, hB⟩ := hg
  exact ⟨B, fun I => by
    obtain ⟨K, hK⟩ := exists_norm_coeff_subst_le c hc g I
    exact hK.trans (hB K)⟩

lemma isCoeffwiseInjectiveSubst_comp {a b : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ha : IsCoeffwiseInjectiveSubst a) (hb : IsCoeffwiseInjectiveSubst b) :
    IsCoeffwiseInjectiveSubst (fun m => subst a (b m)) := by
  have ha' := hasSubst_of_coeffNormLeOne a ha.1
  have hb' := hasSubst_of_coeffNormLeOne b hb.1
  refine ⟨fun m => ⟨coeffNormLeOne_subst a ha.1 _ (hb.1 m).1,
    constantCoeff_subst_eq_zero ha' (fun m => (ha.1 m).2) (hb.1 m).2⟩, fun g hg I => ?_⟩
  obtain ⟨I', hI'⟩ := hb.2 g hg I
  obtain ⟨I'', hI''⟩ := ha.2 (subst b g) (hasBoundedCoeffs_subst hb.1 hg) I'
  refine ⟨I'', hI'.trans (hI''.trans (le_of_eq ?_))⟩
  rw [subst_comp_subst_apply hb' ha']

lemma eq_zero_of_subst_eq_zero_of_isCoeffwiseInjectiveSubst {c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : IsCoeffwiseInjectiveSubst c) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g)
    (h0 : subst c g = 0) : g = 0 := by
  ext I
  obtain ⟨I', hI'⟩ := hc.2 g hg I
  rw [h0, map_zero, norm_zero] at hI'
  simpa using norm_le_zero_iff.1 hI'

lemma isCoeffwiseInjectiveSubst_X : IsCoeffwiseInjectiveSubst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
  refine ⟨fun m => ⟨fun I => ?_, by simp⟩, fun g _ I => ⟨I, ?_⟩⟩
  · rw [coeff_X]; split_ifs <;> simp
  · rw [show (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = X from rfl, subst_self]; rfl

lemma hasBoundedCoeffs_of_coeffNormLeOne {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffNormLeOne f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩

def IsIntegralOfLevel (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (p : ℕ) (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    Prop := CoeffNormLeOne f ∧ IsKilledByHasseDerivatives T i (p ^ N) f

def IsIntegralCoordinates (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (p : ℕ) (N : ℕ)
    (c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop :=
  IsCoeffwiseInjectiveSubst c ∧ (∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, CoeffNormLeOne g → IsIntegralOfLevel T i p N (subst c g)) ∧
    (∀ f, IsIntegralOfLevel T i p N f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, CoeffNormLeOne g ∧ f = subst c g)

variable (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (p : ℕ)

lemma isIntegralCoordinates_zero_X : IsIntegralCoordinates T i p 0 (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
  refine ⟨isCoeffwiseInjectiveSubst_X, fun g hg => ?_, fun f hf => ⟨f, hf.1, ?_⟩⟩
  · rw [show (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = X from rfl, subst_self]
    exact ⟨hg, fun n h0 hn => by rw [pow_zero] at hn; omega⟩
  · rw [show (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = X from rfl, subst_self]; rfl

structure LevelData (N : ℕ) where
  e : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P
  m₀ : Fin j
  κ : P
  crd : IsIntegralCoordinates T i p N e
  hH : hasseDerivAlong T i (p ^ N) (e m₀) = C κ
  hW : ∀ m, m ≠ m₀ → IsKilledByHasseDerivatives T i (p ^ (N + 1)) (e m)
  hκ : κ ≠ 0
  hbd : ∀ f, IsIntegralOfLevel T i p N f → ∀ I, ‖coeff I (hasseDerivAlong T i (p ^ N) f)‖ ≤ ‖κ‖
end

end Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong
