import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResidueTranscendenceBasisExistence
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (z : Subalgebra k K)

def FixesBaseModSet {σ : Type} (J : Set K) (τ : K → MvPowerSeries σ K) : Prop :=
  ∀ c : k, ∀ d, coeff d (τ (algebraMap k K c)) - coeff d (C (algebraMap k K c) : MvPowerSeries σ K) ∈ J

private theorem mul_mem_spanIn {S : Set K} {r x : K} (hr : r ∈ z) (hx : x ∈ spanIn z S) : r * x ∈ spanIn z S := by
  have := Submodule.smul_mem (Submodule.span z S) (⟨r, hr⟩ : z) (show x ∈ Submodule.span z S from hx)
  rwa [Subalgebra.smul_def] at this

theorem hasCoeffsIn_spanIn_of_isUnitMultiple (hSA : PowerSeriesMapProperties k) {σ : Type} {S : Set K} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    (hk : Preserves τ (z : Set K)) (hsc : ∀ s ∈ S, IsUnitMultiple (z : Set K) τ s) :
    ∀ y ∈ spanIn z S, HasCoeffsIn (spanIn z S) (τ y) := by
  intro y hy
  change y ∈ Submodule.span z S at hy
  induction hy using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨u, hu, -, hτ⟩ := hsc s hs
    intro d
    rw [hτ, coeff_C_mul, mul_comm]
    exact mul_mem_spanIn z (hu d) (Submodule.subset_span hs)
  | zero => intro d; simp only [map_zero, coeff_zero]; exact (Submodule.span z S).zero_mem
  | add x y _ _ hx hy => intro d; rw [map_add, map_add]; exact (Submodule.span z S).add_mem (hx d) (hy d)
  | smul r y _ hy =>
    show HasCoeffsIn (spanIn z S) (τ ((r : K) * y))
    rw [map_mul]
    exact hSA.coefIn_mul (hk _ r.2) hy

theorem fixesBaseModSet_compExpansion (hSA : PowerSeriesMapProperties k) {σ₁ σ₂ : Type} {S : Set K} (τ₁ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ₁ K)
    (τ₂ : K → MvPowerSeries σ₂ K) (hk₁ : Preserves τ₁ (z : Set K)) (hsc : ∀ s ∈ S, IsUnitMultiple (z : Set K) τ₁ s)
    (h₁ : FixesBaseModSet (k := k) (spanIn z S) τ₁) (h₂ : FixesBaseModSet (k := k) (spanIn z S) τ₂) :
    FixesBaseModSet (k := k) (spanIn z S) (compExpansion τ₁ τ₂) := by
  classical
  intro c d
  set x := algebraMap k K c
  set d₁ := (Finsupp.sumFinsuppEquivProdFinsupp d).1
  set d₂ := (Finsupp.sumFinsuppEquivProdFinsupp d).2
  have hd : coeff d (compExpansion τ₁ τ₂ x) = coeff d₁ (τ₁ (coeff d₂ (τ₂ x))) := rfl
  have hd0 : d = 0 ↔ d₁ = 0 ∧ d₂ = 0 := by
    rw [← Prod.mk_eq_zero, ← (Finsupp.sumFinsuppAddEquivProdFinsupp).map_eq_zero_iff]; rfl
  have hj := h₂ c d₂
  set j := coeff d₂ (τ₂ x) - coeff d₂ (C x : MvPowerSeries σ₂ K)
  have hspan := hasCoeffsIn_spanIn_of_isUnitMultiple z hSA τ₁ hk₁ hsc j hj d₁
  have e : coeff d₂ (τ₂ x) = coeff d₂ (C x : MvPowerSeries σ₂ K) + j := by simp [j]
  rw [hd, e, map_add, map_add, coeff_C, coeff_C]
  by_cases h2 : d₂ = 0
  · have h1 := h₁ c d₁
    rw [coeff_C] at h1
    have hdd : (d = 0) = (d₁ = 0) := by rw [hd0]; simp [h2]
    simp only [h2, if_true]
    rw [show (if d = 0 then x else 0) = (if d₁ = 0 then x else 0) by simp only [hdd]]
    have : coeff d₁ (τ₁ x) + coeff d₁ (τ₁ j) - (if d₁ = 0 then x else 0) =
        (coeff d₁ (τ₁ x) - (if d₁ = 0 then x else 0)) + coeff d₁ (τ₁ j) := by ring
    rw [this]
    exact (Submodule.span z S).add_mem h1 hspan
  · have hdn : ¬ d = 0 := fun h => h2 (hd0.1 h).2
    simp only [h2, hdn, if_false, map_zero, coeff_zero, zero_add, sub_zero]
    exact hspan

theorem fixesBaseModSet_wordExpansion (hSA : PowerSeriesMapProperties k) {S : Set K} :
    ∀ l : List (LocalPresentation k K), (∀ p ∈ l, Preserves p.τ (z : Set K) ∧ (∀ s ∈ S, IsUnitMultiple (z : Set K) p.τ s) ∧
      FixesBaseModSet (k := k) (spanIn z S) p.τ) → FixesBaseModSet (k := k) (spanIn z S) (wordExpansion l).τ
  | [], _ => by
    intro c d
    have e : coeff d ((wordExpansion ([] : List (LocalPresentation k K))).τ (algebraMap k K c)) =
        coeff d (C (algebraMap k K c) : MvPowerSeries (wordExpansion ([] : List (LocalPresentation k K))).σ K) := rfl
    rw [e, sub_self]; exact (Submodule.span z S).zero_mem
  | p :: l, h => by
    have hp := h p List.mem_cons_self
    have hl := fixesBaseModSet_wordExpansion hSA l (fun q hq => h q (List.mem_cons_of_mem _ hq))
    exact fixesBaseModSet_compExpansion z hSA p.τ (wordExpansion l).τ hp.1 hp.2.1 hp.2.2 hl

theorem exists_mem_of_forall₂_of_mem_right {α β : Type*} {r : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ r l₁ l₂ → ∀ {b : β}, b ∈ l₂ → ∃ a ∈ l₁, r a b
  | _, _, List.Forall₂.nil, _, hb => by simp at hb
  | a :: _, _ :: _, List.Forall₂.cons hab h, _, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, hab⟩
    · obtain ⟨a', ha', h'⟩ := exists_mem_of_forall₂_of_mem_right h hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

theorem fixesBaseModMaximal_of_fixesBaseModSet [IsLocalRing z] {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    (hτ : Preserves τ (z : Set K)) {J : Set K} (hJ : J ⊆ nonUnitsIn z) (h : FixesBaseModSet (k := k) J τ) : FixesBaseModMaximal τ hτ := by
  classical
  intro c
  have hF : HasCoeffsIn (z : Set K) (τ (algebraMap k K c)) := hτ _ (z.algebraMap_mem c)
  rw [residueSeriesRingHom_apply]
  ext d
  have hl := coeff_liftCoeffsOrZero hF d
  have hdiff := (hJ (h c d)).2
  show coeff d (residueSeries z (τ (algebraMap k K c))) = coeff d (C (IsLocalRing.residue z (algebraMap k z c)))
  rw [← map_liftCoeffsOrZero hF, residueSeries_map, coeff_map, coeff_C]
  rw [coeff_C] at hdiff
  split_ifs at hdiff ⊢ with hd0
  · rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, ← isUnitIn_iff_isUnit]
    have e : (((coeff d (liftCoeffsOrZero z (τ (algebraMap k K c))) - algebraMap k z c : z)) : K) =
        coeff d (τ (algebraMap k K c)) - algebraMap k K c := by
      rw [Subalgebra.coe_sub, hl]; rfl
    rw [e]; exact hdiff
  · rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnitIn_iff_isUnit, hl]
    simpa using hdiff

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
