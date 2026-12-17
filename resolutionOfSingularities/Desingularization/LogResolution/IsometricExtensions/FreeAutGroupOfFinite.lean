import Desingularization.LogResolution.IsometricExtensions.IdentitySubstitution
import Desingularization.LogResolution.IsometricExtensions.CoeffCloseIntegralCoeffs
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.ConstantDisplacement

universe u
namespace Desingularization.LogResolution.FiberSystems.ArtinSchreierTowerFiber

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma isPolydiscAutomorphism_comp {δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (hδ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ') : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (Desingularization.LogResolution.FiberSystems.ConstantDisplacement.comp δ δ') := by
  refine ⟨isIntegralConstantCoeffLtOne_comp (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hδ) (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hδ'), ?_⟩
  obtain ⟨ρ, h0, h1, hA, hA', -⟩ := exists_isAdmissibleSubst_of_isIntegralConstantCoeffLtOne (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hδ) (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hδ') (inOpenUnitPolydisc_zero (P := P))
  have hj : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (Desingularization.LogResolution.FiberSystems.ConstantDisplacement.comp δ δ') = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian δ') * Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian δ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hA hA' h0 h1
  rw [hj, map_mul, norm_mul, constantCoeff_comp (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hδ)
    (ArtinSchreierTower.hasBoundedCoeffs_of_hasConstantNorm (ArtinSchreierTower.hasConstantNorm_jacobian_of_isPolydiscAutomorphism hδ')),
    GenericTaylorFiberSystem.norm_evalTsum_of_hasConstantNorm (ArtinSchreierTower.hasConstantNorm_jacobian_of_isPolydiscAutomorphism hδ') (fun m => (hδ.1 m).2), hδ'.2, hδ.2,
    one_mul]

lemma supNorm_comp_sub_X_le {δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (hδ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ') {ρ : ℝ}
    (h : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) (h' : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ' m - X m) ≤ ρ) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.LogResolution.FiberSystems.ConstantDisplacement.comp δ δ' m - X m) ≤ ρ := by
  obtain ⟨ρ', h0, h1, hA, -, -⟩ := exists_isAdmissibleSubst_of_isIntegralConstantCoeffLtOne (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hδ) (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hδ') (inOpenUnitPolydisc_zero (P := P))
  have hb' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ' m - X m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨1, (hδ'.1 m).1⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
  have he : Desingularization.LogResolution.FiberSystems.ConstantDisplacement.comp δ δ' m - X m = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (δ' m - X m) + (δ m - X m) := by
    have : Desingularization.LogResolution.FiberSystems.ConstantDisplacement.comp δ δ' m = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ ((δ' m - X m) + X m) := by simp [Desingularization.LogResolution.FiberSystems.ConstantDisplacement.comp]
    rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hA h0 h1 hb' (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]; ring
  rw [he]
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (Desingularization.LogResolution.FiberSystems.ConstantDisplacement.hasBoundedCoeffs_comp (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hδ) hb') (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨1, (hδ.1 m).1⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m))).trans
    (max_le ((Desingularization.LogResolution.FiberSystems.ConstantDisplacement.supNorm_comp_le (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hδ) hb').trans (h' m)) (h m))

lemma isFreeAutGroup_of_finite {Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {ρ : ℝ} {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hfin : Δ.Finite) (hone : (fun m => X m) ∈ Δ)
    (hiff : ∀ δ, δ ∈ Δ ↔ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (β m) = β m)
    (hfree : ∀ δ ∈ Δ, (∀ m, constantCoeff (δ m) = 0) → δ = fun m => X m) : IsFreeAutGroup Δ ρ where
  fin := hfin
  one := hone
  aut := fun δ hδ => ⟨((hiff δ).1 hδ).1, ((hiff δ).1 hδ).2.1⟩
  mul := fun δ hδ δ' hδ' => by
    obtain ⟨a, d, b⟩ := (hiff δ).1 hδ
    obtain ⟨a', d', b'⟩ := (hiff δ').1 hδ'
    refine (hiff _).2 ⟨isPolydiscAutomorphism_comp a a', supNorm_comp_sub_X_le a a' d d', fun m => ?_⟩
    change Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.LogResolution.FiberSystems.ConstantDisplacement.comp δ δ') (β m) = β m
    rw [← comp_comp_of_hasBoundedCoeffs (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism a) (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism a') (hβ m), b' m, b m]
  free := hfree

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma isIntegralConstantCoeffLtOne_of_hasIntegralCoeffs {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0) : IsIntegralConstantCoeffLtOne w :=
  fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]; exact one_pos⟩

lemma evalTsum_subst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
    {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (subst w f) = Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint w a) f := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hw m).2)]
  exact Desingularization.LogResolution.FiberSystems.ConstantDisplacement.evalTsum_comp (isIntegralConstantCoeffLtOne_of_hasIntegralCoeffs hw) ha hf

lemma constantCoeff_subst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : constantCoeff (subst w f) = constantCoeff f := by
  rw [← Desingularization.LogResolution.FiberSystems.ConstantDisplacement.evalTsum_zero, evalTsum_subst hw (inOpenUnitPolydisc_zero (P := P)) hf, mapPoint_zero]
  have : (fun m => constantCoeff (w m)) = 0 := funext fun m => (hw m).2
  rw [this, Desingularization.LogResolution.FiberSystems.ConstantDisplacement.evalTsum_zero]

lemma mapPoint_zero {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0) :
    mapPoint w 0 = 0 := by
  rw [Desingularization.LogResolution.FiberSystems.ConstantDisplacement.mapPoint_zero]
  funext m
  exact (hw m).2

end

end Desingularization.LogResolution.FiberSystems.ArtinSchreierTowerFiber
