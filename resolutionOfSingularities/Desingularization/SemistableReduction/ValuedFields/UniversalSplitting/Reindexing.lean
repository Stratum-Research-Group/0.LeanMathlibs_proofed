import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.OmegaSeries
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {R : Type u} [CommRing R] {n : ℕ}

noncomputable def relabel (F : MvPowerSeries (Fin n ⊕ Fin 0) R) : MvPowerSeries (Fin n ⊕ Fin 1) R :=
  subst (Sum.elim (fun a => (X (Sum.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) R)) Fin.elim0) F

lemma constantCoeff_eliminationHom : ∀ v : Fin n ⊕ Fin 0, constantCoeff
    ((Sum.elim (fun a => (X (Sum.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) R)) Fin.elim0) v) = 0 := by
  intro v
  rcases v with a | a
  · simp
  · exact a.elim0

lemma hasSubst_eliminationHom : HasSubst (Sum.elim (fun a => (X (Sum.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) R)) Fin.elim0) :=
  hasSubst_of_constantCoeff_zero constantCoeff_eliminationHom

def fieldMap : Fin n ⊕ Fin 0 → Fin n ⊕ Fin 1 := Sum.elim Sum.inl Fin.elim0

lemma ringHom_injective : Function.Injective (fieldMap (n := n)) := by
  rintro (a | a) (b | b) h
  · simpa [fieldMap] using h
  · exact b.elim0
  · exact a.elim0
  · exact a.elim0

instance instTendstoCofiniteFieldMap : Filter.TendstoCofinite (fieldMap (n := n)) :=
  ⟨ringHom_injective.tendsto_cofinite⟩

lemma reindex_eq_rename (F : MvPowerSeries (Fin n ⊕ Fin 0) R) : relabel F = rename fieldMap F := by
  rw [rename_eq_subst, relabel]
  congr 1
  funext v
  rcases v with a | a
  · rfl
  · exact a.elim0

lemma coeff_reindex_embedding (F : MvPowerSeries (Fin n ⊕ Fin 0) R) (K : Fin n ⊕ Fin 0 →₀ ℕ) :
    coeff (Finsupp.embDomain ⟨fieldMap, ringHom_injective⟩ K) (relabel F) = coeff K F := by
  rw [reindex_eq_rename]
  exact coeff_embDomain_rename ⟨fieldMap, ringHom_injective⟩ F K

lemma coeff_reindex_outside (F : MvPowerSeries (Fin n ⊕ Fin 0) R) {L : Fin n ⊕ Fin 1 →₀ ℕ}
    (hL : L ∉ Set.range (Finsupp.mapDomain fieldMap)) : coeff L (relabel F) = 0 := by
  rw [reindex_eq_rename]
  exact coeff_rename_eq_zero fieldMap F hL

lemma constantCoeff_reindex {F : MvPowerSeries (Fin n ⊕ Fin 0) R} (hF : constantCoeff F = 0) : constantCoeff (relabel F) = 0 :=
  constantCoeff_subst_eq_zero hasSubst_eliminationHom constantCoeff_eliminationHom hF

lemma map_reindex {S : Type u} [CommRing S] (h : R →+* S) (F : MvPowerSeries (Fin n ⊕ Fin 0) R) :
    map h (relabel F) = relabel (map h F) := by
  rw [relabel, map_subst hasSubst_eliminationHom, relabel]
  congr 1
  funext v
  rcases v with a | a
  · simp
  · exact a.elim0

lemma subst_reindex {τ : Fin n ⊕ Fin 1 → MvPowerSeries (Fin n ⊕ Fin 1) R}
    {τ₀ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) R} (hτ : HasSubst τ)
    (hτ₀ : ∀ m, constantCoeff (τ₀ m) = 0) (he : ∀ m, τ (Sum.inl m) = relabel (τ₀ (Sum.inl m)))
    (F : MvPowerSeries (Fin n ⊕ Fin 0) R) : subst τ (relabel F) = relabel (subst τ₀ F) := by
  rw [relabel, subst_comp_subst_apply hasSubst_eliminationHom hτ, relabel,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hτ₀) hasSubst_eliminationHom]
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

lemma isIntegral_reindex {F : MvPowerSeries (Fin n ⊕ Fin 0) Q} (hF : IntegralityCondition F) : IntegralityCondition (relabel F) := by
  intro L
  by_cases hL : L ∈ Set.range (Finsupp.mapDomain fieldMap)
  · obtain ⟨K, rfl⟩ := hL
    have h1 := coeff_reindex_embedding F K
    rw [Finsupp.embDomain_eq_mapDomain] at h1
    rw [show (⇑(⟨fieldMap, ringHom_injective⟩ : Fin n ⊕ Fin 0 ↪ Fin n ⊕ Fin 1)) = fieldMap from rfl] at h1
    rw [h1]
    exact hF K
  · rw [coeff_reindex_outside F hL, norm_zero]
    exact zero_le_one

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm
