import Desingularization.SemistableReduction.InitialFrames.FiberEvaluation
import Desingularization.SemistableReduction.PthRootSeries.ModelBasis
import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
import Desingularization.SemistableReduction.OrthonormalFrames.FramedDatum
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.AppendedPoints
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.UniversalPolydiscs

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [Algebra k P] {σ : Type}

noncomputable def mapCoeffsAlgHom (g : P ≃ₐ[k] P) (Φ : L →ₐ[k] MvPowerSeries σ P) : L →ₐ[k] MvPowerSeries σ P where
  toRingHom := (MvPowerSeries.map (g : P →+* P)).comp Φ.toRingHom
  commutes' c := by
    show MvPowerSeries.map (g : P →+* P) (Φ (algebraMap k L c)) = algebraMap k (MvPowerSeries σ P) c
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, map_C]
    congr 1
    exact g.commutes c

lemma mapCoeffsAlgHom_apply (g : P ≃ₐ[k] P) (Φ : L →ₐ[k] MvPowerSeries σ P) (h : L) :
    mapCoeffsAlgHom g Φ h = MvPowerSeries.map (g : P →+* P) (Φ h) := rfl

lemma map_smul_algEquiv (g : P ≃ₐ[k] P) (c : P) (F : MvPowerSeries σ P) :
    MvPowerSeries.map (g : P →+* P) (c • F) = g c • MvPowerSeries.map (g : P →+* P) F := by
  ext I; simp

lemma isTangentSystem_mapCoeffsAlgHom {p : ℕ} (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖) {η : L →ₐ[k] P}
    {Φ : L →ₐ[k] MvPowerSeries σ P} (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p ((g : P →ₐ[k] P).comp η) (mapCoeffsAlgHom g Φ) where
  const h := by
    rw [mapCoeffsAlgHom_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hΦ.const]; rfl
  contr h I := by
    rw [mapCoeffsAlgHom_apply, coeff_map]
    show ‖g (coeff I (Φ h))‖ ≤ ‖g (η h)‖
    rw [hg, hg]; exact hΦ.contr h I
  gen N m c hc := by
    obtain ⟨r, h, a, ha, hI⟩ := hΦ.gen N m c hc
    refine ⟨r, h, fun s => g (a s), fun s => ?_, fun I hI' => ?_⟩
    · show ‖g (a s)‖ * ‖g (η (h s))‖ ≤ c
      rw [hg, hg]; exact ha s
    · have h1 : (∑ s, g (a s) • mapCoeffsAlgHom g Φ (h s)) = MvPowerSeries.map (g : P →+* P) (∑ s, a s • Φ (h s)) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_smul_algEquiv, mapCoeffsAlgHom_apply]
      classical
      rw [h1, coeff_map, hI I hI', coeff_X]
      split_ifs <;> simp

lemma dependsOnlyOn_map (g : P ≃ₐ[k] P) {S : Set σ} {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset S f) :
    Desingularization.NonarchimedeanAnalysis.VarsSubset S (MvPowerSeries.map (g : P →+* P) f) := by
  intro I hI m hm
  refine hf I (fun h0 => hI ?_) m hm
  rw [coeff_map, h0, map_zero]

variable [IsUltrametricDist P]

lemma supNorm_map_of_isometry (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖) (F : MvPowerSeries σ P) :
    Desingularization.NonarchimedeanAnalysis.supNorm (MvPowerSeries.map (g : P →+* P) F) = Desingularization.NonarchimedeanAnalysis.supNorm F := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm; congr 1; funext I; rw [coeff_map]; exact hg _

lemma map_algHomId (F : MvPowerSeries σ P) : MvPowerSeries.map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P) F = F := by
  ext I; simp [coeff_map]

end

section
variable {P : Type u} [NormedField P] {σ : Type}

lemma evalAt_smul (x : σ → P) (c : P) (F : MvPowerSeries σ P) : Desingularization.NonarchimedeanAnalysis.evalTsum x (c • F) = c * Desingularization.NonarchimedeanAnalysis.evalTsum x F := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, map_smul, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

variable [IsUltrametricDist P] [CompleteSpace P] [LinearOrder σ] [Finite σ]

lemma evalAt_sum_smul {x : σ → P} (hx : ∀ m, ‖x m‖ < 1) {r : ℕ} (c : Fin r → P) (F : Fin r → MvPowerSeries σ P)
    (hF : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F s)) : Desingularization.NonarchimedeanAnalysis.evalTsum x (∑ s, c s • F s) = ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum x (F s) := by
  classical
  have key : ∀ T : Finset (Fin r), Desingularization.NonarchimedeanAnalysis.evalTsum x (∑ s ∈ T, c s • F s) = ∑ s ∈ T, c s * Desingularization.NonarchimedeanAnalysis.evalTsum x (F s) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
    | insert i T hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hx (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hF i))
          (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum T _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hF s)), ih, evalAt_smul]
  exact key Finset.univ

end

lemma subst_sum_smul {P : Type u} [CommRing P] {σ τ : Type} {a : σ → MvPowerSeries τ P} (ha : HasSubst a)
    {r : ℕ} (c : Fin r → P) (F : Fin r → MvPowerSeries σ P) :
    subst a (∑ s, c s • F s) = ∑ s, c s • subst a (F s) := by
  rw [← coe_substAlgHom ha, map_sum]
  simp only [map_smul]

end Desingularization.SemistableReduction.AffinoidFrames.AppendedPoints
