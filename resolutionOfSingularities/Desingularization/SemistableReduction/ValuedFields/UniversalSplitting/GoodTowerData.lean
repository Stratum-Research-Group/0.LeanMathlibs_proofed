import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.TwistedTowers
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.QuotientMap
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AdmissibleMaps
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AdmissibleAutomorphism
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FiniteTower

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

structure GoodTowerData (β : Fin j → series j P) (g : P ≃+* P) (τ : Fin j → series j P) : Prop where
  iso : ∀ x, ‖g x‖ = ‖x‖
  aut : IsAutomorphism τ
  conj : ∀ m, comparison τ (β m) = map (g : P →+* P) (β m)

noncomputable def lambda (g : P ≃+* P) (τ : Fin j → series j P) (f : series j P) : series j P :=
  map (g.symm : P →+* P) (comparison τ f)

lemma iso_symm {g : P ≃+* P} (hg : ∀ x, ‖g x‖ = ‖x‖) : ∀ x, ‖g.symm x‖ = ‖x‖ := fun x => by
  conv_rhs => rw [← g.apply_symm_apply x]
  rw [hg]

lemma map_map_symm (g : P ≃+* P) (f : series j P) :
    map (g : P →+* P) (map (g.symm : P →+* P) f) = f := by
  ext I; simp

lemma map_symm_map (g : P ≃+* P) (f : series j P) :
    map (g.symm : P →+* P) (map (g : P →+* P) f) = f := by
  ext I; simp

lemma adjoin_restriction {τ : Fin j → series j P} (h : AdmissibleRetraction.IsAdmissible τ) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ IsAdmissible ρ τ := by
  obtain ⟨ρ, h0, h1, hρ⟩ := exists_radius (a := fun m => constantCoeff (τ m)) fun m => (h m).2
  exact ⟨ρ, h0, h1, fun m => ⟨(h m).1, hρ m⟩⟩

lemma map_comp {i : P →+* P} (hi : ∀ x, ‖i x‖ = ‖x‖) {τ : Fin j → series j P} (hτ : AdmissibleRetraction.IsAdmissible τ)
    {f : series j P} (hf : IsBounded f) : map i (comparison τ f) = comparison (fun m => map i (τ m)) (map i f) := by
  obtain ⟨ρ, h0, h1, hA⟩ := adjoin_restriction hτ
  exact Desingularization.SemistableReduction.RegularModels.HullDynamics.QuotientAdmissibility.map_comp i hi hA h0 h1 hf

lemma adjoin_map {i : P →+* P} (hi : ∀ x, ‖i x‖ = ‖x‖) {τ : Fin j → series j P} (hτ : AdmissibleRetraction.IsAdmissible τ) :
    AdmissibleRetraction.IsAdmissible fun m => map i (τ m) := fun m =>
  ⟨QuotientAdmissibility.isIntegral_map i hi (hτ m).1, by rw [constantCoeff_map, hi]; exact (hτ m).2⟩

lemma isBounded_coeffFunctional {g : P ≃+* P} (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → series j P} (hτ : AdmissibleRetraction.IsAdmissible τ)
    {f : series j P} (hf : IsBounded f) : IsBounded (lambda g τ f) :=
  QuotientAdmissibility.isBounded_map _ (iso_symm hg) (AdmissibleRetraction.hasBoundedCoeffs_comp hτ hf)

lemma evalAt_map {i : P →+* P} (hi : ∀ x, ‖i x‖ = ‖x‖) {a : Fin j → P} (ha : IsInDomain a)
    {f : series j P} (hf : IsBounded f) : evalAt (fun m => i (a m)) (map i f) = i (evalAt a f) := by
  have hc : Continuous i := (AddMonoidHomClass.isometry_of_norm i hi).continuous
  have h := ((summable_eval ha hf).hasSum).map i.toAddMonoidHom hc
  rw [eval_eq_tsum, eval_eq_tsum]
  refine Eq.trans ?_ h.tsum_eq
  congr 1; funext I
  simp [coeff_map, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod, map_prod, map_pow]

lemma isAutomorphism_comp {δ δ' : Fin j → series j P} (hδ : IsAutomorphism δ) (hδ' : IsAutomorphism δ') :
    IsAutomorphism (AdmissibleRetraction.comp δ δ') := by
  refine ⟨AdmissibleRetraction.isAdmissibleMap_comp (AdmissibleRetraction.isAdmissibleMap_of_isAutomorphism hδ) (AdmissibleRetraction.isAdmissibleMap_of_isAutomorphism hδ'), ?_⟩
  obtain ⟨ρ, h0, h1, hA, hA', -⟩ := AdmissibleRetraction.exists_admissible_retraction (AdmissibleRetraction.isAdmissibleMap_of_isAutomorphism hδ)
    (AdmissibleRetraction.isAdmissibleMap_of_isAutomorphism hδ') (AdmissibleRetraction.zero_mem_domain (P := P))
  have hj : jacobian (AdmissibleRetraction.comp δ δ') = comparison δ (jacobian δ') * jacobian δ := jacobian_comp hA hA' h0 h1
  rw [hj, map_mul, norm_mul, AdmissibleRetraction.constantCoeff_comp (AdmissibleRetraction.isAdmissibleMap_of_isAutomorphism hδ)
    (TowerData.isBounded_of_isLocallyConstant (TowerData.constScale_jacobian_aut hδ')),
    QuotientAdmissibility.norm_evalAt_const (TowerData.constScale_jacobian_aut hδ') (fun m => (hδ.1 m).2), hδ'.2, hδ.2,
    one_mul]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
open Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction

lemma comp_inv_cancel {σ' τ : Fin j → series j P} (hσ : Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.IsAdmissible σ') (hτ : Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.IsAdmissible τ) (h : ∀ m, comparison σ' (τ m) = X m)
    {f : series j P} (hf : IsBounded f) : comparison σ' (comparison τ f) = f := by
  rw [Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.comp_comp hσ hτ hf, show comp σ' τ = fun m => X m from funext h, comp_X_eq_self]

theorem GoodTowerData.inv {β : Fin j → series j P} {g : P ≃+* P} {τ : Fin j → series j P} (h : GoodTowerData β g τ)
    (hβ : ∀ m, IsBounded (β m)) :
    ∃ σ' : Fin j → series j P, IsAutomorphism σ' ∧ (∀ m, comparison τ (σ' m) = X m) ∧ (∀ m, comparison σ' (τ m) = X m) ∧
      GoodTowerData β g.symm (fun m => map (g.symm : P →+* P) (σ' m)) ∧
      (∀ f, IsBounded f → lambda g.symm (fun m => map (g.symm : P →+* P) (σ' m)) (lambda g τ f) = f) ∧
      (∀ f, IsBounded f → lambda g τ (lambda g.symm (fun m => map (g.symm : P →+* P) (σ' m)) f) = f) := by
  obtain ⟨σ', hσ, h1, h2⟩ := isAutomorphism_inv h.aut
  have hg' := iso_symm h.iso
  have hA := isAdmissibleMap_of_isAutomorphism h.aut
  have hS := isAdmissibleMap_of_isAutomorphism hσ
  refine ⟨σ', hσ, h1, h2, ⟨hg', QuotientAdmissibility.isAutomorphism_map _ hg' hσ, fun m => ?_⟩, fun f hf => ?_, fun f hf => ?_⟩
  · have e : β m = comparison σ' (map (g : P →+* P) (β m)) := by
      rw [← h.conj m, comp_inv_cancel hS hA h2 (hβ m)]
    conv_rhs => rw [e, map_comp hg' hS (QuotientAdmissibility.isBounded_map _ h.iso (hβ m)), map_symm_map]
  · simp only [lambda, RingEquiv.symm_symm]
    rw [← map_comp hg' hS (Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.hasBoundedCoeffs_comp hA hf), map_map_symm, comp_inv_cancel hS hA h2 hf]
  · simp only [lambda, RingEquiv.symm_symm]
    rw [map_comp h.iso (adjoin_map hg' hS) hf]
    simp only [map_map_symm]
    rw [comp_inv_cancel hA hS h1 (QuotientAdmissibility.isBounded_map _ h.iso hf), map_symm_map]

theorem GoodTowerData.comp_comp {β : Fin j → series j P} (hβ : ∀ m, IsBounded (β m)) {g₀ g₁ : P ≃+* P}
    {τ₀ τ₁ σ₀ : Fin j → series j P} (h₀ : GoodTowerData β g₀ τ₀) (h₁ : GoodTowerData β g₁ τ₁) (hσ : IsAutomorphism σ₀)
    (hσ2 : ∀ m, comparison σ₀ (τ₀ m) = X m) (hσ1 : ∀ m, comparison τ₀ (σ₀ m) = X m) :
    ∃ (g : P ≃+* P) (τ : Fin j → series j P), GoodTowerData β g τ ∧
      (∀ f, IsBounded f → lambda g τ f = comparison σ₀ (map (g₀ : P →+* P) (lambda g₁ τ₁ f))) ∧
      ∀ m, evalAt (fun l => g (constantCoeff (τ₀ l))) (τ m) = constantCoeff (τ₁ m) := by
  set g : P ≃+* P := g₀.symm.trans g₁ with hgdef
  have hg : ∀ x, ‖g x‖ = ‖x‖ := fun x => by
    simp only [hgdef, RingEquiv.trans_apply, h₁.iso, iso_symm h₀.iso]
  have hg' := iso_symm hg
  set A : Fin j → series j P := fun l => map (g : P →+* P) (σ₀ l) with hAdef
  have hSA := isAdmissibleMap_of_isAutomorphism hσ
  have hA : Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.IsAdmissible A := adjoin_map hg hSA
  have h1A := isAdmissibleMap_of_isAutomorphism h₁.aut
  have h0A := isAdmissibleMap_of_isAutomorphism h₀.aut
  have hmg : ∀ F : series j P, map (g.symm : P →+* P) F = map (g₀ : P →+* P) (map (g₁.symm : P →+* P) F) := by
    intro F; ext I; simp [hgdef, coeff_map]
  have hAinv : (fun l => map (g.symm : P →+* P) (A l)) = σ₀ := by
    funext l; simp only [hAdef, map_symm_map]
  refine ⟨g, comp A τ₁, ⟨hg, isAutomorphism_comp (QuotientAdmissibility.isAutomorphism_map _ hg hσ) h₁.aut, fun m => ?_⟩,
    fun f hf => ?_, fun m => ?_⟩
  · rw [← Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.comp_comp hA h1A (hβ m), h₁.conj m]
    have e : map (g₁ : P →+* P) (β m) = map (g : P →+* P) (map (g₀ : P →+* P) (β m)) := by
      ext I; simp [hgdef, coeff_map]
    have hb0 : IsBounded (map (g₀ : P →+* P) (β m)) := QuotientAdmissibility.isBounded_map _ h₀.iso (hβ m)
    rw [e, ← map_comp hg hSA hb0, ← h₀.conj m, comp_inv_cancel hSA h0A hσ2 (hβ m)]
  · simp only [lambda]
    rw [← Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.comp_comp hA h1A hf, map_comp hg' hA (Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.hasBoundedCoeffs_comp h1A hf), hAinv, hmg]
  · have ha₀ : IsInDomain fun l => constantCoeff (τ₀ l) := fun l => (h₀.aut.1 l).2
    have hga : IsInDomain fun l => g (constantCoeff (τ₀ l)) := fun l => by rw [hg]; exact ha₀ l
    have hpt : point A (fun l => g (constantCoeff (τ₀ l))) = 0 := by
      funext l
      simp only [point, hAdef]
      have := evalAt_map (i := (g : P →+* P)) (fun x => hg x) ha₀ (hasBoundedCoeffs_of_hasIntegralCoeffs (hSA l).1)
      simp only [RingEquiv.coe_toRingHom] at this
      rw [this]
      have e0 : evalAt (fun l => constantCoeff (τ₀ l)) (σ₀ l) = 0 := by
        rw [← Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.map_zero, ← Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.evalAt_comp h0A zero_mem_domain (hasBoundedCoeffs_of_hasIntegralCoeffs (hSA l).1), hσ1 l, eval_X]
        rfl
      rw [e0, _root_.map_zero]; rfl
    show evalAt _ (comparison A (τ₁ m)) = _
    rw [Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.evalAt_comp hA hga (hasBoundedCoeffs_of_hasIntegralCoeffs (h1A m).1), hpt, evalAt_zero]

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FiniteTower
