import Desingularization.SemistableReduction.TaylorPolydiscs.IdentityTupleEvaluation
import Desingularization.SemistableReduction.TaylorPolydiscs.CoefficientCloseness
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs.InvariantDisplacement

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.PolydiscAutomorphisms

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma isAut_comp {δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (hδ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ') : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (Desingularization.SemistableReduction.UniversalPolydiscs.InvariantDisplacement.comp δ δ') := by
  refine ⟨isIntegralMapToOpenPolydisc_comp (isIntegralMapToOpenPolydisc_of_isAutomorphism hδ) (isIntegralMapToOpenPolydisc_of_isAutomorphism hδ'), ?_⟩
  obtain ⟨ρ, h0, h1, hA, hA', -⟩ := exists_radius_lt_one_of_isIntegralMapToOpenPolydisc (isIntegralMapToOpenPolydisc_of_isAutomorphism hδ) (isIntegralMapToOpenPolydisc_of_isAutomorphism hδ') (memOpenPolydisc_zero (P := P))
  have hj : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (Desingularization.SemistableReduction.UniversalPolydiscs.InvariantDisplacement.comp δ δ') = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian δ') * Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian δ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hA hA' h0 h1
  rw [hj, map_mul, norm_mul, Desingularization.SemistableReduction.UniversalPolydiscs.InvariantDisplacement.constantCoeff_subst (isIntegralMapToOpenPolydisc_of_isAutomorphism hδ)
    (ArtinSchreierTower.isBounded_of_isConstantNorm (ArtinSchreierTower.isConstantNorm_jacobian_of_isAut hδ')),
    FiberHomogeneity.norm_evalAt_eq_norm_constantCoeff (ArtinSchreierTower.isConstantNorm_jacobian_of_isAut hδ') (fun m => (hδ.1 m).2), hδ'.2, hδ.2,
    one_mul]

lemma supN_comp_sub_X_le {δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (hδ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ') {ρ : ℝ}
    (h : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) (h' : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ' m - X m) ≤ ρ) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.SemistableReduction.UniversalPolydiscs.InvariantDisplacement.comp δ δ' m - X m) ≤ ρ := by
  obtain ⟨ρ', h0, h1, hA, -, -⟩ := exists_radius_lt_one_of_isIntegralMapToOpenPolydisc (isIntegralMapToOpenPolydisc_of_isAutomorphism hδ) (isIntegralMapToOpenPolydisc_of_isAutomorphism hδ') (memOpenPolydisc_zero (P := P))
  have hb' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ' m - X m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨1, (hδ'.1 m).1⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
  have he : Desingularization.SemistableReduction.UniversalPolydiscs.InvariantDisplacement.comp δ δ' m - X m = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (δ' m - X m) + (δ m - X m) := by
    have : Desingularization.SemistableReduction.UniversalPolydiscs.InvariantDisplacement.comp δ δ' m = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ ((δ' m - X m) + X m) := by simp [Desingularization.SemistableReduction.UniversalPolydiscs.InvariantDisplacement.comp]
    rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hA h0 h1 hb' (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]; ring
  rw [he]
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (isBounded_subst (isIntegralMapToOpenPolydisc_of_isAutomorphism hδ) hb') (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨1, (hδ.1 m).1⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m))).trans
    (max_le ((supNorm_subst_le (isIntegralMapToOpenPolydisc_of_isAutomorphism hδ) hb').trans (h' m)) (h m))

lemma isFreeAutGroup_of {Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {ρ : ℝ} {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hfin : Δ.Finite) (hone : (fun m => X m) ∈ Δ)
    (hiff : ∀ δ, δ ∈ Δ ↔ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (β m) = β m)
    (hfree : ∀ δ ∈ Δ, (∀ m, constantCoeff (δ m) = 0) → δ = fun m => X m) : IsFreeAutGroup Δ ρ where
  fin := hfin
  one := hone
  aut := fun δ hδ => ⟨((hiff δ).1 hδ).1, ((hiff δ).1 hδ).2.1⟩
  mul := fun δ hδ δ' hδ' => by
    obtain ⟨a, d, b⟩ := (hiff δ).1 hδ
    obtain ⟨a', d', b'⟩ := (hiff δ').1 hδ'
    refine (hiff _).2 ⟨isAut_comp a a', supN_comp_sub_X_le a a' d d', fun m => ?_⟩
    change Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.SemistableReduction.UniversalPolydiscs.InvariantDisplacement.comp δ δ') (β m) = β m
    rw [← subst_subst (isIntegralMapToOpenPolydisc_of_isAutomorphism a) (isIntegralMapToOpenPolydisc_of_isAutomorphism a') (hβ m), b' m, b m]
  free := hfree

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma isIntegralMapToOpenPolydisc_of_integral {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0) : IsIntegralMapToOpenPolydisc w :=
  fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]; exact one_pos⟩

lemma evalAt_subst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
    {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (subst w f) = Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint w a) f := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hw m).2)]
  exact eval_subst (isIntegralMapToOpenPolydisc_of_integral hw) ha hf

lemma constantCoeff_subst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : constantCoeff (subst w f) = constantCoeff f := by
  rw [← eval_zero, evalAt_subst hw (memOpenPolydisc_zero (P := P)) hf, mapPoint_zero]
  have : (fun m => constantCoeff (w m)) = 0 := funext fun m => (hw m).2
  rw [this, eval_zero]

lemma mapPoint_zero {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0) :
    mapPoint w 0 = 0 := by
  rw [Desingularization.SemistableReduction.UniversalPolydiscs.InvariantDisplacement.mapPoint_zero]
  funext m
  exact (hw m).2

end

end Desingularization.SemistableReduction.UniversalPolydiscs.PolydiscAutomorphisms
