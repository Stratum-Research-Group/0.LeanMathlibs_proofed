import Desingularization.LogResolution.ContractionFlows.ArtinSchreierTowerOrbits
import Desingularization.LogResolution.IsometricExtensions.SeriesCoefficientMap
import Desingularization.LogResolution.IsometricExtensions.AdmissibleTupleGroup
import Desingularization.LogResolution.IsometricExtensions.PullbackOrthonormalBasis
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

structure FixesByConjugation (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (g : P ≃+* P) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop where
  iso : ∀ x, ‖g x‖ = ‖x‖
  aut : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ
  conj : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (β m) = map (g : P →+* P) (β m)

noncomputable def pullback (g : P ≃+* P) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f)

lemma norm_symm_apply_of_isometry {g : P ≃+* P} (hg : ∀ x, ‖g x‖ = ‖x‖) : ∀ x, ‖g.symm x‖ = ‖x‖ := fun x => by
  conv_rhs => rw [← g.apply_symm_apply x]
  rw [hg]

lemma map_map_symm (g : P ≃+* P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    map (g : P →+* P) (map (g.symm : P →+* P) f) = f := by
  ext I; simp

lemma map_symm_map (g : P ≃+* P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    map (g.symm : P →+* P) (map (g : P →+* P) f) = f := by
  ext I; simp

lemma exists_isAdmissibleSubst_of_isAdmissible {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : AdmissibleSeriesGroup.IsAdmissible τ) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ := by
  obtain ⟨ρ, h0, h1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le (a := fun m => constantCoeff (τ m)) fun m => (h m).2
  exact ⟨ρ, h0, h1, fun m => ⟨(h m).1, hρ m⟩⟩

lemma map_comp_of_isometry {i : P →+* P} (hi : ∀ x, ‖i x‖ = ‖x‖) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : AdmissibleSeriesGroup.IsAdmissible τ)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : map i (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (τ m)) (map i f) := by
  obtain ⟨ρ, h0, h1, hA⟩ := exists_isAdmissibleSubst_of_isAdmissible hτ
  exact QuotientPolydiscHomogeneity.map_comp i hi hA h0 h1 hf

lemma isAdmissible_map_of_isometry {i : P →+* P} (hi : ∀ x, ‖i x‖ = ‖x‖) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : AdmissibleSeriesGroup.IsAdmissible τ) :
    AdmissibleSeriesGroup.IsAdmissible fun m => map i (τ m) := fun m =>
  ⟨QuotientPolydiscHomogeneity.hasIntegralCoeffs_map i hi (hτ m).1, by rw [constantCoeff_map, hi]; exact (hτ m).2⟩

lemma hasBoundedCoeffs_pullback {g : P ≃+* P} (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : AdmissibleSeriesGroup.IsAdmissible τ)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (pullback g τ f) :=
  QuotientPolydiscHomogeneity.hasBoundedCoeffs_map _ (norm_symm_apply_of_isometry hg) (AdmissibleSeriesGroup.hasBoundedCoeffs_comp hτ hf)

lemma evalTsum_map_of_isometry {i : P →+* P} (hi : ∀ x, ‖i x‖ = ‖x‖) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => i (a m)) (map i f) = i (Desingularization.NonarchimedeanAnalysis.evalTsum a f) := by
  have hc : Continuous i := (AddMonoidHomClass.isometry_of_norm i hi).continuous
  have h := ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval ha hf).hasSum).map i.toAddMonoidHom hc
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine Eq.trans ?_ h.tsum_eq
  congr 1; funext I
  simp [coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow]

lemma isPolydiscAutomorphism_comp {δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (hδ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ') :
    Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (AdmissibleSeriesGroup.comp δ δ') := by
  refine ⟨AdmissibleSeriesGroup.isAdmissible_comp (AdmissibleSeriesGroup.isAdmissible_of_isPolydiscAutomorphism hδ) (AdmissibleSeriesGroup.isAdmissible_of_isPolydiscAutomorphism hδ'), ?_⟩
  obtain ⟨ρ, h0, h1, hA, hA', -⟩ := AdmissibleSeriesGroup.exists_isAdmissibleSubst_of_isAdmissible (AdmissibleSeriesGroup.isAdmissible_of_isPolydiscAutomorphism hδ)
    (AdmissibleSeriesGroup.isAdmissible_of_isPolydiscAutomorphism hδ') (AdmissibleSeriesGroup.inOpenUnitPolydisc_zero (P := P))
  have hj : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (AdmissibleSeriesGroup.comp δ δ') = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian δ') * Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian δ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hA hA' h0 h1
  rw [hj, map_mul, norm_mul, AdmissibleSeriesGroup.constantCoeff_comp (AdmissibleSeriesGroup.isAdmissible_of_isPolydiscAutomorphism hδ)
    (ArtinSchreierTower.hasBoundedCoeffs_of_hasConstantNorm (ArtinSchreierTower.hasConstantNorm_jacobian_of_isPolydiscAutomorphism hδ')),
    QuotientPolydiscHomogeneity.norm_evalTsum_of_hasConstantNorm (ArtinSchreierTower.hasConstantNorm_jacobian_of_isPolydiscAutomorphism hδ') (fun m => (hδ.1 m).2), hδ'.2, hδ.2,
    one_mul]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
open Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

lemma comp_comp_cancel {σ' τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : IsAdmissible σ') (hτ : IsAdmissible τ) (h : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (τ m) = X m)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = f := by
  rw [Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.comp_comp hσ hτ hf, show Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.comp σ' τ = fun m => X m from funext h, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]

theorem FixesByConjugation.exists_symm {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {g : P ≃+* P} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : FixesByConjugation β g τ)
    (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) :
    ∃ σ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ' ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ' m) = X m) ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (τ m) = X m) ∧
      FixesByConjugation β g.symm (fun m => map (g.symm : P →+* P) (σ' m)) ∧
      (∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → pullback g.symm (fun m => map (g.symm : P →+* P) (σ' m)) (pullback g τ f) = f) ∧
      (∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → pullback g τ (pullback g.symm (fun m => map (g.symm : P →+* P) (σ' m)) f) = f) := by
  obtain ⟨σ', hσ, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism h.aut
  have hg' := norm_symm_apply_of_isometry h.iso
  have hA := isAdmissible_of_isPolydiscAutomorphism h.aut
  have hS := isAdmissible_of_isPolydiscAutomorphism hσ
  refine ⟨σ', hσ, h1, h2, ⟨hg', QuotientPolydiscHomogeneity.isPolydiscAutomorphism_map _ hg' hσ, fun m => ?_⟩, fun f hf => ?_, fun f hf => ?_⟩
  · have e : β m = Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (map (g : P →+* P) (β m)) := by
      rw [← h.conj m, comp_comp_cancel hS hA h2 (hβ m)]
    conv_rhs => rw [e, map_comp_of_isometry hg' hS (QuotientPolydiscHomogeneity.hasBoundedCoeffs_map _ h.iso (hβ m)), map_symm_map]
  · simp only [pullback, RingEquiv.symm_symm]
    rw [← map_comp_of_isometry hg' hS (Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp hA hf), map_map_symm, comp_comp_cancel hS hA h2 hf]
  · simp only [pullback, RingEquiv.symm_symm]
    rw [map_comp_of_isometry h.iso (isAdmissible_map_of_isometry hg' hS) hf]
    simp only [map_map_symm]
    rw [comp_comp_cancel hA hS h1 (QuotientPolydiscHomogeneity.hasBoundedCoeffs_map _ h.iso hf), map_symm_map]

theorem FixesByConjugation.exists_comp_pullback {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) {g₀ g₁ : P ≃+* P}
    {τ₀ τ₁ σ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h₀ : FixesByConjugation β g₀ τ₀) (h₁ : FixesByConjugation β g₁ τ₁) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ₀)
    (hσ2 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ₀ (τ₀ m) = X m) (hσ1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ₀ (σ₀ m) = X m) :
    ∃ (g : P ≃+* P) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), FixesByConjugation β g τ ∧
      (∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → pullback g τ f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ₀ (map (g₀ : P →+* P) (pullback g₁ τ₁ f))) ∧
      ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (constantCoeff (τ₀ l))) (τ m) = constantCoeff (τ₁ m) := by
  set g : P ≃+* P := g₀.symm.trans g₁ with hgdef
  have hg : ∀ x, ‖g x‖ = ‖x‖ := fun x => by
    simp only [hgdef, RingEquiv.trans_apply, h₁.iso, norm_symm_apply_of_isometry h₀.iso]
  have hg' := norm_symm_apply_of_isometry hg
  set A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun l => map (g : P →+* P) (σ₀ l) with hAdef
  have hSA := isAdmissible_of_isPolydiscAutomorphism hσ
  have hA : IsAdmissible A := isAdmissible_map_of_isometry hg hSA
  have h1A := isAdmissible_of_isPolydiscAutomorphism h₁.aut
  have h0A := isAdmissible_of_isPolydiscAutomorphism h₀.aut
  have hmg : ∀ F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, map (g.symm : P →+* P) F = map (g₀ : P →+* P) (map (g₁.symm : P →+* P) F) := by
    intro F; ext I; simp [hgdef, coeff_map]
  have hAinv : (fun l => map (g.symm : P →+* P) (A l)) = σ₀ := by
    funext l; simp only [hAdef, map_symm_map]
  refine ⟨g, Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.comp A τ₁, ⟨hg, isPolydiscAutomorphism_comp (QuotientPolydiscHomogeneity.isPolydiscAutomorphism_map _ hg hσ) h₁.aut, fun m => ?_⟩,
    fun f hf => ?_, fun m => ?_⟩
  · rw [← Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.comp_comp hA h1A (hβ m), h₁.conj m]
    have e : map (g₁ : P →+* P) (β m) = map (g : P →+* P) (map (g₀ : P →+* P) (β m)) := by
      ext I; simp [hgdef, coeff_map]
    have hb0 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (g₀ : P →+* P) (β m)) := QuotientPolydiscHomogeneity.hasBoundedCoeffs_map _ h₀.iso (hβ m)
    rw [e, ← map_comp_of_isometry hg hSA hb0, ← h₀.conj m, comp_comp_cancel hSA h0A hσ2 (hβ m)]
  · simp only [pullback]
    rw [← Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.comp_comp hA h1A hf, map_comp_of_isometry hg' hA (Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp h1A hf), hAinv, hmg]
  · have ha₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun l => constantCoeff (τ₀ l) := fun l => (h₀.aut.1 l).2
    have hga : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun l => g (constantCoeff (τ₀ l)) := fun l => by rw [hg]; exact ha₀ l
    have hpt : evalPoint A (fun l => g (constantCoeff (τ₀ l))) = 0 := by
      funext l
      simp only [evalPoint, hAdef]
      have := evalTsum_map_of_isometry (i := (g : P →+* P)) (fun x => hg x) ha₀ (hasBoundedCoeffs_of_hasIntegralCoeffs (hSA l).1)
      simp only [RingEquiv.coe_toRingHom] at this
      rw [this]
      have e0 : Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => constantCoeff (τ₀ l)) (σ₀ l) = 0 := by
        rw [← evalPoint_zero, ← Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.evalTsum_comp h0A inOpenUnitPolydisc_zero (hasBoundedCoeffs_of_hasIntegralCoeffs (hSA l).1), hσ1 l, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
        rfl
      rw [e0, map_zero]; rfl
    show Desingularization.NonarchimedeanAnalysis.evalTsum _ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp A (τ₁ m)) = _
    rw [Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.evalTsum_comp hA hga (hasBoundedCoeffs_of_hasIntegralCoeffs (h1A m).1), hpt, Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.evalTsum_zero]

end

end Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback
