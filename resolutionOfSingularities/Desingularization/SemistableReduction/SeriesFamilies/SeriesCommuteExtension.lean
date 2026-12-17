import Desingularization.SemistableReduction.SeriesFamilies.CompExpandRename
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeCommutingLifts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem constantCoeff_sumElim_X_eq_zero {L : Type u} [Field L] {σ₁ σ₂ : Type} (g : σ₂ → MvPowerSeries (σ₁ ⊕ σ₂) L)
    (hg : ∀ j, ∀ d : (σ₁ ⊕ σ₂) →₀ ℕ, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d (g j) = 0) :
    ∀ s, constantCoeff (Sum.elim (fun j => (X (Sum.inl j) : MvPowerSeries (σ₁ ⊕ σ₂) L)) g s) = 0 := by
  intro s
  cases s with
  | inl j => simp
  | inr j =>
    simp only [Sum.elim_inr]
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact hg j 0 (by ext; simp)

theorem seriesCommute_extension_of_seriesCommute (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) (i : K →ₐ[k] K') {ι : Type} (v : ι → K')
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    {σ₁ σ₂ : Type} [Finite σ₁] [Finite σ₂] (R : Subalgebra k K) (R' : Subalgebra k K') (hR : R.map i ≤ R')
    (τ₁ : SeriesAlgHom k K σ₁) (τ₂ : SeriesAlgHom k K σ₂) (τ₁' : SeriesAlgHom k K' σ₁) (τ₂' : SeriesAlgHom k K' σ₂)
    (h₁ : ∀ x, τ₁' (i x) = mapCoeffs i (τ₁ x)) (h₂ : ∀ x, τ₂' (i x) = mapCoeffs i (τ₂ x))
    (hv₁ : ∀ a, τ₁' (v a) = C (v a)) (hv₂ : ∀ a, τ₂' (v a) = C (v a)) :
    SeriesCommute R τ₁ τ₂ → SeriesCommute R' τ₁' τ₂' := by
  rintro ⟨g, hg1, hg2, hg⟩
  refine ⟨fun j => mapCoeffs i (g j), ?_, ?_, ?_⟩
  · intro j
    refine ⟨?_, ?_⟩
    · intro d
      rw [coeff_mapCoeffs]
      exact hR (Subalgebra.mem_map.2 ⟨_, (hg1 j).1 d, rfl⟩)
    · intro d hd
      rw [coeff_mapCoeffs, (hg1 j).2 d hd, ← coeff_mapCoeffs, mapCoeffs_X]
  · intro j d hd
    rw [coeff_mapCoeffs, hg2 j d hd, map_zero]
  · have hg2' : ∀ j, ∀ d : (σ₁ ⊕ σ₂) →₀ ℕ, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 →
        coeff d (mapCoeffs i (g j)) = 0 := by
      intro j d hd; rw [coeff_mapCoeffs, hg2 j d hd, map_zero]
    have hcs := hasSubst_of_constantCoeff_zero (constantCoeff_sumElim_X_eq_zero g hg2)
    have hc's := hasSubst_of_constantCoeff_zero (constantCoeff_sumElim_X_eq_zero (fun j => mapCoeffs i (g j)) hg2')
    have hcc : (Sum.elim (fun j => (X (Sum.inl j) : MvPowerSeries (σ₁ ⊕ σ₂) K')) (fun j => mapCoeffs i (g j))) =
        fun s => (Sum.elim (fun j => (X (Sum.inl j) : MvPowerSeries (σ₁ ⊕ σ₂) K)) g s).map (i : K →+* K') := by
      funext s
      cases s with
      | inl j => simp [map_X]
      | inr j => simp [mapCoeffs_eq_map]
    obtain ⟨Φ₁, hΦ₁⟩ := hA.exists_powerSeriesHom_compose τ₂' τ₁'
    obtain ⟨Φ₂, hΦ₂⟩ := hA.exists_powerSeriesHom_compose τ₁' τ₂'
    let Ψ₁ : K' →ₐ[k] MvPowerSeries (σ₁ ⊕ σ₂) K' :=
      ((renameEquiv K' (Equiv.sumComm σ₂ σ₁)).toAlgHom.restrictScalars k).comp Φ₁
    let Ψ₂ : K' →ₐ[k] MvPowerSeries (σ₁ ⊕ σ₂) K' := ((substAlgHom hc's).restrictScalars k).comp Φ₂
    have hΨ₁ : ∀ f, Ψ₁ f = renameEquiv K' (Equiv.sumComm σ₂ σ₁) (compExpand τ₂' τ₁' f) := by
      intro f; rw [← hΦ₁]; rfl
    have hΨ₂ : ∀ f, Ψ₂ f = subst (Sum.elim (fun j => (X (Sum.inl j) : MvPowerSeries (σ₁ ⊕ σ₂) K'))
        (fun j => mapCoeffs i (g j))) (compExpand τ₁' τ₂' f) := by
      intro f; rw [← hΦ₂, ← substAlgHom_apply hc's]; rfl
    have key : Ψ₁ = Ψ₂ := by
      have : IsDomain (MvPowerSeries (σ₁ ⊕ σ₂) K') := NoZeroDivisors.to_isDomain _
      refine hB.hom_ext (Set.range i ∪ Set.range v) Ψ₁ Ψ₂ hgen ?_
      rintro f (⟨x, rfl⟩ | ⟨a, rfl⟩)
      · rw [hΨ₁, hΨ₂, compExpand_map_eq_mapCoeffs i τ₂ τ₁ τ₂' τ₁' h₂ h₁, compExpand_map_eq_mapCoeffs i τ₁ τ₂ τ₁' τ₂' h₁ h₂, mapCoeffs_eq_map, mapCoeffs_eq_map, hcc,
          ← map_subst hcs, ← hg x]
        ext d
        rw [coeff_renameEquiv, coeff_map, Equiv.sumComm_symm]
        rfl
      · rw [hΨ₁, hΨ₂, compExpand_C _ _ _ (map_zero _) (hv₂ a) (hv₁ a), compExpand_C _ _ _ (map_zero _) (hv₁ a) (hv₂ a),
          subst_C]
        exact (renameEquiv K' (Equiv.sumComm σ₂ σ₁)).commutes (v a)
    intro f
    rw [← hΨ₂, ← key]
    ext d
    rw [hΨ₁]
    have h := coeff_renameEquiv (Equiv.sumComm σ₂ σ₁) (compExpand τ₂' τ₁' f) d
    rw [Equiv.sumComm_symm] at h
    exact h.symm

end Desingularization.SemistableReduction.BallFamilies.CubeCommutingLifts
