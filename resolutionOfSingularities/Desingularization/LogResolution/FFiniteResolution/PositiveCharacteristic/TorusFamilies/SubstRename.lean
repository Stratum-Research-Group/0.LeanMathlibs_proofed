import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeVariableExpansion
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {L : Type u} [Field L]

theorem eq_embDomain_inr_of_fst_eq_zero {σ₁ σ₂ : Type} (d : (σ₁ ⊕ σ₂) →₀ ℕ) (h : (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0) :
    d = Finsupp.embDomain (Function.Embedding.inr) (Finsupp.sumFinsuppEquivProdFinsupp d).2 := by
  ext s
  cases s with
  | inl a =>
    rw [Finsupp.embDomain_of_notMem_range]
    · rw [← Finsupp.fst_sumFinsuppEquivProdFinsupp, h]; rfl
    · rintro ⟨x, hx⟩; simp at hx
  | inr a =>
    show d (Sum.inr a) = Finsupp.embDomain Function.Embedding.inr _ (Function.Embedding.inr a)
    rw [Finsupp.embDomain_apply_self]; rfl

theorem eq_embDomain_inl_of_snd_eq_zero {σ₁ σ₂ : Type} (d : (σ₁ ⊕ σ₂) →₀ ℕ) (h : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0) :
    d = Finsupp.embDomain (Function.Embedding.inl) (Finsupp.sumFinsuppEquivProdFinsupp d).1 := by
  ext s
  cases s with
  | inr a =>
    rw [Finsupp.embDomain_of_notMem_range]
    · rw [← Finsupp.snd_sumFinsuppEquivProdFinsupp, h]; rfl
    · rintro ⟨x, hx⟩; simp at hx
  | inl a =>
    show d (Sum.inl a) = Finsupp.embDomain Function.Embedding.inl _ (Function.Embedding.inl a)
    rw [Finsupp.embDomain_apply_self]; rfl

theorem compExpansion_of_forall_coeff_eq_C {σ₁ σ₂ : Type} (τ₁ : L → MvPowerSeries σ₁ L) (τ₂ : L → MvPowerSeries σ₂ L) (f : L)
    (h : ∀ e, τ₁ (coeff e (τ₂ f)) = C (coeff e (τ₂ f))) :
    compExpansion τ₁ τ₂ f = rename (Function.Embedding.inr : σ₂ ↪ σ₁ ⊕ σ₂) (τ₂ f) := by
  classical
  ext d
  rw [coeff_compExpansion, h, coeff_C]
  split_ifs with h0
  · conv_rhs => rw [eq_embDomain_inr_of_fst_eq_zero d h0]
    rw [coeff_embDomain_rename]
  · rw [coeff_rename_eq_zero_of_not_exists_embDomain]
    rintro ⟨d₀, rfl⟩
    apply h0
    ext a
    rw [Finsupp.fst_sumFinsuppEquivProdFinsupp, Finsupp.embDomain_of_notMem_range]
    · rfl
    · rintro ⟨x, hx⟩; simp at hx

theorem compExpansion_of_eq_C {k : Type u} [Field k] [Algebra k L] {σ₁ σ₂ : Type} (τ₁ : L →ₐ[(⊥ : Subfield k)] MvPowerSeries σ₁ L)
    (τ₂ : L → MvPowerSeries σ₂ L) (f : L) (h : τ₂ f = C f) :
    compExpansion τ₁ τ₂ f = rename (Function.Embedding.inl : σ₁ ↪ σ₁ ⊕ σ₂) (τ₁ f) := by
  classical
  ext d
  rw [coeff_compExpansion, h, coeff_C]
  split_ifs with h0
  · conv_rhs => rw [eq_embDomain_inl_of_snd_eq_zero d h0]
    rw [coeff_embDomain_rename]
  · rw [map_zero, coeff_zero, coeff_rename_eq_zero_of_not_exists_embDomain]
    rintro ⟨d₀, rfl⟩
    apply h0
    ext a
    rw [Finsupp.snd_sumFinsuppEquivProdFinsupp, Finsupp.embDomain_of_notMem_range]
    · rfl
    · rintro ⟨x, hx⟩; simp at hx

theorem eq_embDomain_equivMapDomain_symm {σ τ : Type} (e : σ ≃ τ) (d : τ →₀ ℕ) :
    d = Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm d) := by
  ext t; rw [Finsupp.embDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain]
  simp

theorem comp_equivMapDomain_sumComm_eq_rename {σ₁ σ₂ : Type} (F : MvPowerSeries (σ₂ ⊕ σ₁) L) :
    (fun d => F (Finsupp.equivMapDomain (Equiv.sumComm σ₁ σ₂) d)) =
      rename (Equiv.sumComm σ₂ σ₁).toEmbedding F := by
  ext d
  show coeff (Finsupp.equivMapDomain (Equiv.sumComm σ₁ σ₂) d) F = coeff d (rename _ F)
  conv_rhs => rw [eq_embDomain_equivMapDomain_symm (Equiv.sumComm σ₂ σ₁) d]
  rw [coeff_embDomain_rename]
  rfl

theorem subst_rename {σ τ ρ : Type} (e : σ → τ) [Filter.TendstoCofinite e] {a : τ → MvPowerSeries ρ L}
    (ha : HasSubst a) (F : MvPowerSeries σ L) : subst a (rename e F) = subst (fun s => a (e s)) F := by
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp e) ha]
  congr 1
  funext s
  exact subst_X ha (e s)
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem subst_rename_mapCoeffs (i : K →ₐ[k] K') {σ τ : Type} (S : σ → τ) [Filter.TendstoCofinite S]
    {a : σ → MvPowerSeries σ K} {a' : τ → MvPowerSeries τ K'} (ha : HasSubst a) (ha' : HasSubst a')
    (h : ∀ s, a' (S s) = rename S (mapCoeffs i (a s))) (F : MvPowerSeries σ K) :
    subst a' (rename S (mapCoeffs i F)) = rename S (mapCoeffs i (subst a F)) := by
  rw [subst_rename S ha', mapCoeffs_eq_map, mapCoeffs_eq_map, map_subst ha, rename_eq_subst,
    subst_comp_subst_apply (ha.map _) (HasSubst.X_comp S)]
  congr 1
  funext s
  rw [h, mapCoeffs_eq_map, rename_eq_subst]
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced
