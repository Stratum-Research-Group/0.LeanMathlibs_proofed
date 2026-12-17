import Desingularization.LogResolution.PolydiscSubstitutions.RescaledLineSubst
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {R : Type u} [CommRing R] {n : ℕ}

noncomputable def renameSumFinZeroFinOne (F : MvPowerSeries (Fin n ⊕ Fin 0) R) : MvPowerSeries (Fin n ⊕ Fin 1) R :=
  subst (Sum.elim (fun a => (X (Sum.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) R)) Fin.elim0) F

lemma constantCoeff_sumElim_X_inl_finZeroElim : ∀ v : Fin n ⊕ Fin 0, constantCoeff
    ((Sum.elim (fun a => (X (Sum.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) R)) Fin.elim0) v) = 0 := by
  intro v
  rcases v with a | a
  · simp
  · exact a.elim0

lemma hasSubst_sumElim_X_inl_finZeroElim : HasSubst (Sum.elim (fun a => (X (Sum.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) R)) Fin.elim0) :=
  hasSubst_of_constantCoeff_zero constantCoeff_sumElim_X_inl_finZeroElim

def sumFinZeroToFinOne : Fin n ⊕ Fin 0 → Fin n ⊕ Fin 1 := Sum.elim Sum.inl Fin.elim0

lemma sumFinZeroToFinOne_injective : Function.Injective (sumFinZeroToFinOne (n := n)) := by
  rintro (a | a) (b | b) h
  · simpa [sumFinZeroToFinOne] using h
  · exact b.elim0
  · exact a.elim0
  · exact a.elim0

instance instTendstoCofiniteSumFinZeroToFinOne : Filter.TendstoCofinite (sumFinZeroToFinOne (n := n)) :=
  ⟨sumFinZeroToFinOne_injective.tendsto_cofinite⟩

lemma renameSumFinZeroFinOne_eq_rename (F : MvPowerSeries (Fin n ⊕ Fin 0) R) : renameSumFinZeroFinOne F = rename sumFinZeroToFinOne F := by
  rw [rename_eq_subst, renameSumFinZeroFinOne]
  congr 1
  funext v
  rcases v with a | a
  · rfl
  · exact a.elim0

lemma coeff_embDomain_renameSumFinZeroFinOne (F : MvPowerSeries (Fin n ⊕ Fin 0) R) (K : Fin n ⊕ Fin 0 →₀ ℕ) :
    coeff (Finsupp.embDomain ⟨sumFinZeroToFinOne, sumFinZeroToFinOne_injective⟩ K) (renameSumFinZeroFinOne F) = coeff K F := by
  rw [renameSumFinZeroFinOne_eq_rename]
  exact coeff_embDomain_rename ⟨sumFinZeroToFinOne, sumFinZeroToFinOne_injective⟩ F K

lemma coeff_renameSumFinZeroFinOne_of_not_mem_range (F : MvPowerSeries (Fin n ⊕ Fin 0) R) {L : Fin n ⊕ Fin 1 →₀ ℕ}
    (hL : L ∉ Set.range (Finsupp.mapDomain sumFinZeroToFinOne)) : coeff L (renameSumFinZeroFinOne F) = 0 := by
  rw [renameSumFinZeroFinOne_eq_rename]
  exact coeff_rename_eq_zero sumFinZeroToFinOne F hL

lemma constantCoeff_renameSumFinZeroFinOne {F : MvPowerSeries (Fin n ⊕ Fin 0) R} (hF : constantCoeff F = 0) : constantCoeff (renameSumFinZeroFinOne F) = 0 :=
  constantCoeff_subst_eq_zero hasSubst_sumElim_X_inl_finZeroElim constantCoeff_sumElim_X_inl_finZeroElim hF

lemma map_renameSumFinZeroFinOne {S : Type u} [CommRing S] (h : R →+* S) (F : MvPowerSeries (Fin n ⊕ Fin 0) R) :
    map h (renameSumFinZeroFinOne F) = renameSumFinZeroFinOne (map h F) := by
  rw [renameSumFinZeroFinOne, map_subst hasSubst_sumElim_X_inl_finZeroElim, renameSumFinZeroFinOne]
  congr 1
  funext v
  rcases v with a | a
  · simp
  · exact a.elim0

lemma subst_renameSumFinZeroFinOne {τ : Fin n ⊕ Fin 1 → MvPowerSeries (Fin n ⊕ Fin 1) R}
    {τ₀ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) R} (hτ : HasSubst τ)
    (hτ₀ : ∀ m, constantCoeff (τ₀ m) = 0) (he : ∀ m, τ (Sum.inl m) = renameSumFinZeroFinOne (τ₀ (Sum.inl m)))
    (F : MvPowerSeries (Fin n ⊕ Fin 0) R) : subst τ (renameSumFinZeroFinOne F) = renameSumFinZeroFinOne (subst τ₀ F) := by
  rw [renameSumFinZeroFinOne, subst_comp_subst_apply hasSubst_sumElim_X_inl_finZeroElim hτ, renameSumFinZeroFinOne,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hτ₀) hasSubst_sumElim_X_inl_finZeroElim]
  congr 1
  funext v
  rcases v with a | a
  · simp only [Sum.elim_inl]
    rw [subst_X hτ, he]
    rfl
  · exact a.elim0

end

section
variable {Q : Type u} [NormedField Q] {n : ℕ}

lemma coeffNormLeOne_renameSumFinZeroFinOne {F : MvPowerSeries (Fin n ⊕ Fin 0) Q} (hF : CoeffNormLeOne F) : CoeffNormLeOne (renameSumFinZeroFinOne F) := by
  intro L
  by_cases hL : L ∈ Set.range (Finsupp.mapDomain sumFinZeroToFinOne)
  · obtain ⟨K, rfl⟩ := hL
    have h1 := coeff_embDomain_renameSumFinZeroFinOne F K
    rw [Finsupp.embDomain_eq_mapDomain] at h1
    rw [show (⇑(⟨sumFinZeroToFinOne, sumFinZeroToFinOne_injective⟩ : Fin n ⊕ Fin 0 ↪ Fin n ⊕ Fin 1)) = sumFinZeroToFinOne from rfl] at h1
    rw [h1]
    exact hF K
  · rw [coeff_renameSumFinZeroFinOne_of_not_mem_range F hL, norm_zero]
    exact zero_le_one

end

end Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
