import Desingularization.SemistableReduction.DerivationLifting.RescaledLineSubstitution
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerSumApproximation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {R : Type u} [CommRing R] {n : ℕ}

noncomputable def renameSumFinZeroToOne (F : MvPowerSeries (Fin n ⊕ Fin 0) R) : MvPowerSeries (Fin n ⊕ Fin 1) R :=
  subst (Sum.elim (fun a => (X (Sum.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) R)) Fin.elim0) F

lemma constantCoeff_sumElim_X_inl : ∀ v : Fin n ⊕ Fin 0, constantCoeff
    ((Sum.elim (fun a => (X (Sum.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) R)) Fin.elim0) v) = 0 := by
  intro v
  rcases v with a | a
  · simp
  · exact a.elim0

lemma hasSubst_sumElim_X_inl : HasSubst (Sum.elim (fun a => (X (Sum.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) R)) Fin.elim0) :=
  hasSubst_of_constantCoeff_zero constantCoeff_sumElim_X_inl

def embedSumFinZero : Fin n ⊕ Fin 0 → Fin n ⊕ Fin 1 := Sum.elim Sum.inl Fin.elim0

lemma embedSumFinZero_injective : Function.Injective (embedSumFinZero (n := n)) := by
  rintro (a | a) (b | b) h
  · simpa [embedSumFinZero] using h
  · exact b.elim0
  · exact a.elim0
  · exact a.elim0

instance instTendstoCofiniteEmbedSumFinZero : Filter.TendstoCofinite (embedSumFinZero (n := n)) :=
  ⟨embedSumFinZero_injective.tendsto_cofinite⟩

lemma renameSumFinZeroToOne_eq_rename (F : MvPowerSeries (Fin n ⊕ Fin 0) R) : renameSumFinZeroToOne F = rename embedSumFinZero F := by
  rw [rename_eq_subst, renameSumFinZeroToOne]
  congr 1
  funext v
  rcases v with a | a
  · rfl
  · exact a.elim0

lemma coeff_embDomain_renameSumFinZeroToOne (F : MvPowerSeries (Fin n ⊕ Fin 0) R) (K : Fin n ⊕ Fin 0 →₀ ℕ) :
    coeff (Finsupp.embDomain ⟨embedSumFinZero, embedSumFinZero_injective⟩ K) (renameSumFinZeroToOne F) = coeff K F := by
  rw [renameSumFinZeroToOne_eq_rename]
  exact coeff_embDomain_rename ⟨embedSumFinZero, embedSumFinZero_injective⟩ F K

lemma coeff_renameSumFinZeroToOne_of_not_mem_range (F : MvPowerSeries (Fin n ⊕ Fin 0) R) {L : Fin n ⊕ Fin 1 →₀ ℕ}
    (hL : L ∉ Set.range (Finsupp.mapDomain embedSumFinZero)) : coeff L (renameSumFinZeroToOne F) = 0 := by
  rw [renameSumFinZeroToOne_eq_rename]
  exact coeff_rename_eq_zero embedSumFinZero F hL

lemma constantCoeff_renameSumFinZeroToOne {F : MvPowerSeries (Fin n ⊕ Fin 0) R} (hF : constantCoeff F = 0) : constantCoeff (renameSumFinZeroToOne F) = 0 :=
  constantCoeff_subst_eq_zero hasSubst_sumElim_X_inl constantCoeff_sumElim_X_inl hF

lemma map_renameSumFinZeroToOne {S : Type u} [CommRing S] (h : R →+* S) (F : MvPowerSeries (Fin n ⊕ Fin 0) R) :
    map h (renameSumFinZeroToOne F) = renameSumFinZeroToOne (map h F) := by
  rw [renameSumFinZeroToOne, map_subst hasSubst_sumElim_X_inl, renameSumFinZeroToOne]
  congr 1
  funext v
  rcases v with a | a
  · simp
  · exact a.elim0

lemma subst_renameSumFinZeroToOne {τ : Fin n ⊕ Fin 1 → MvPowerSeries (Fin n ⊕ Fin 1) R}
    {τ₀ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) R} (hτ : HasSubst τ)
    (hτ₀ : ∀ m, constantCoeff (τ₀ m) = 0) (he : ∀ m, τ (Sum.inl m) = renameSumFinZeroToOne (τ₀ (Sum.inl m)))
    (F : MvPowerSeries (Fin n ⊕ Fin 0) R) : subst τ (renameSumFinZeroToOne F) = renameSumFinZeroToOne (subst τ₀ F) := by
  rw [renameSumFinZeroToOne, subst_comp_subst_apply hasSubst_sumElim_X_inl hτ, renameSumFinZeroToOne,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hτ₀) hasSubst_sumElim_X_inl]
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

lemma coeffsNormLeOne_renameSumFinZeroToOne {F : MvPowerSeries (Fin n ⊕ Fin 0) Q} (hF : CoeffsNormLeOne F) : CoeffsNormLeOne (renameSumFinZeroToOne F) := by
  intro L
  by_cases hL : L ∈ Set.range (Finsupp.mapDomain embedSumFinZero)
  · obtain ⟨K, rfl⟩ := hL
    have h1 := coeff_embDomain_renameSumFinZeroToOne F K
    rw [Finsupp.embDomain_eq_mapDomain] at h1
    rw [show (⇑(⟨embedSumFinZero, embedSumFinZero_injective⟩ : Fin n ⊕ Fin 0 ↪ Fin n ⊕ Fin 1)) = embedSumFinZero from rfl] at h1
    rw [h1]
    exact hF K
  · rw [coeff_renameSumFinZeroToOne_of_not_mem_range F hL, norm_zero]
    exact zero_le_one

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerSumApproximation
