import Desingularization.LogResolution.ContractionFlows.ScaledLineSubstitution
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ScaledLine
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {P Q : Type u} [NormedField P] [NormedField Q] (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
  {σ : Type}
include hi

lemma hasBoundedCoeffs_map {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map i f) := by
  obtain ⟨C0, hC⟩ := hf
  refine ⟨C0, fun I => ?_⟩
  rw [coeff_map, hi]
  exact hC I

lemma coeffNormLeOne_map {f : MvPowerSeries σ P} (hf : CoeffNormLeOne f) : CoeffNormLeOne (map i f) := by
  intro I
  rw [coeff_map, hi]
  exact hf I

omit hi in
lemma formalPartialDeriv_map (m : σ) (f : MvPowerSeries σ P) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (map i f) = map i (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m f) := by
  ext I
  rw [coeff_map]
  show ((I m + 1 : ℕ) : Q) * coeff (I + Finsupp.single m 1) (map i f) =
    i (((I m + 1 : ℕ) : P) * coeff (I + Finsupp.single m 1) f)
  rw [coeff_map, map_mul, map_natCast]

lemma constantCoeffDominates_map {f : MvPowerSeries σ P} (hf : ConstantCoeffDominates f) : ConstantCoeffDominates (map i f) := by
  refine ⟨?_, fun I => ?_⟩
  · rw [constantCoeff_map]
    intro h
    exact hf.1 (i.injective (by rw [h, map_zero]))
  · rw [coeff_map, constantCoeff_map, hi, hi]
    exact hf.2 I

lemma constantCoeffDominates_det_jacobian_map [Fintype σ] [DecidableEq σ] {β : σ → MvPowerSeries σ P}
    (hβ : ConstantCoeffDominates (Matrix.det (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a)))) :
    ConstantCoeffDominates (Matrix.det (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (map i (β a)))) := by
  have e : Matrix.det (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (map i (β a))) =
      map i (Matrix.det (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a))) := by
    rw [RingHom.map_det]
    congr 1
    ext a b
    simp [formalPartialDeriv_map]
  rw [e]
  exact constantCoeffDominates_map i hi hβ

lemma isFlow_map [Finite σ] [DecidableEq σ] {β : σ → MvPowerSeries σ P} {i0 : σ} {lam : P}
    {φ : σ → MvPowerSeries (Option σ) P} (h : IsFlow β i0 lam φ) :
    IsFlow (fun m => map i (β m)) i0 (i lam) (fun m => map i (φ m)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hφ : HasSubst φ := hasSubst_of_constantCoeff_zero fun m => (h1 m).2
  have hX : HasSubst (fun m' => (X (some m') : MvPowerSeries (Option σ) P)) :=
    hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _
  refine ⟨fun m => ⟨coeffNormLeOne_map i hi (h1 m).1, by rw [constantCoeff_map, (h1 m).2, map_zero]⟩,
    fun m I => ?_, fun m => ?_⟩
  · rw [coeff_map, h2, coeff_X, coeff_X, apply_ite i, map_one, map_zero]
  · have e1 := (map_subst hφ (h := i) (β m)).symm
    have e2 : (fun m' => map i (X (some m') : MvPowerSeries (Option σ) P)) =
        fun m' => (X (some m') : MvPowerSeries (Option σ) Q) := funext fun m' => map_X _ _
    have e3 : map i (if m = i0 then C lam * X none else 0 : MvPowerSeries (Option σ) P) =
        (if m = i0 then C (i lam) * X none else 0) := by
      split_ifs
      · rw [map_mul, map_C, map_X]
      · rw [map_zero]
    rw [e1, h3 m, map_add, map_subst hX, e2, e3]

end

end Desingularization.LogResolution.ArtinSchreierFlows.ScaledLine
