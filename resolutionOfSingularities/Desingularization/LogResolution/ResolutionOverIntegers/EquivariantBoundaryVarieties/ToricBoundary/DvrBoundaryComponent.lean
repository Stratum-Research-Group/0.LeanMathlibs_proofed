import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ZpowMonomialOrder
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
namespace MonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

lemma isBoundaryComponent_of_dvr (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k)
    {X V : PointSpace k K} {π₀ : IdealSheaf k K} (hGS : IsGoodLogSetting X π₀ V) {ξ : Subalgebra k K} (hξV : ξ ∈ V)
    [IsDiscreteValuationRing ξ] {f : K} (hfMξ : f ∈ boundaryMonoid (pullback X π₀) ξ) (hfξ : ¬ IsUnitIn ξ f) :
    IsBoundaryComponent (pullback X π₀) ξ := by
  obtain ⟨hX, hπ₀, hVv, hOv, hgood, hpX, hPS⟩ := id hGS
  have hVo : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : IsCoherentIdeal V (pullback X π₀) := (hI.pull_idl hX hVo hOv hπ₀).1
  have hNU := nonUnitsIn_subset_radicalIn_of_dvr hB ⟨hfMξ.1, hfξ⟩ hfMξ.2.1
  have hst : IsStratum (pullback X π₀) ξ := ⟨hgood ξ hξV, fun x hx => radicalIn_subset_of_subset (by
      intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact ⟨⟨hfMξ.1, hfξ⟩, hfMξ⟩) (hNU hx)⟩
  obtain ⟨Aξ, hAξ, hξAξ, -⟩ := hV.pt hVv hξV
  have hPtξ : IsChartPoint ξ := ⟨Aξ, hAξ, hξAξ⟩
  obtain ⟨C⟩ := hgood ξ hξV
  have hc0 : C.c = 0 := numParameters_eq_zero hB hPtξ C hst.2
  have hLξ : IsLocalSubalgebra ξ := (hB.spec_iff.mp hξAξ).1
  let T : Set K := {g | ∃ a ∈ C.Q, a ≠ 0 ∧ g = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a}
  have hmaxT : nonUnitsIn ξ = spanIn ξ T := by
    have : IsEmpty (Fin C.c) := by rw [hc0]; infer_instance
    rw [C.maxl, Set.range_eq_empty, Set.union_empty]; rfl
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible ξ
  have hϖM := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  obtain ⟨t, ⟨a₁, ha₁, ha₁0, rfl⟩, -, ht⟩ :=
    hB.gen_of_princ hLξ hϖ0 (hmaxT.symm.trans (nonUnitsIn_eq_spanIn_of_maximalIdeal_eq_span hB hϖM))
  have hmaxt : nonUnitsIn ξ = spanIn ξ {Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a₁} := hmaxT.trans ht
  have hπξ : pullback X π₀ ξ ⊆ ξ := (hI.at_pt hVo hπ hξV).1
  obtain ⟨htM, htN⟩ := monomial_mem_boundaryMonoid hπξ C ha₁
  exact ⟨hst, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a₁, htM, (htN.mpr ha₁0).2, fun m hm => exists_isUnitIn_div_pow_of_dvr hB htM.1 hmaxt hm.1 hm.2.1⟩

lemma isUnitIn_monomial_of_closure_eq_top {ξ : Subalgebra k K} {r : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
    (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (hU : ∀ b ∈ Q, IsUnitIn ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e b)) (a : Fin r → ℤ) :
    IsUnitIn ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a) := by
  have ha : a ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := by rw [hQ]; trivial
  induction ha using AddSubgroup.closure_induction with
  | mem b hb => exact hU b hb
  | zero => rw [monomial_zero]; exact isUnitIn_one ξ
  | add a b _ _ iha ihb => rw [monomial_add]; exact isUnitIn_mul iha ihb
  | neg a _ iha => rw [monomial_neg]; exact isUnitIn_inv iha

lemma exists_generator_isUnitIn_monomial_div_pow_ord {π : IdealSheaf k K} {ξ : Subalgebra k K} (hξ : IsBoundaryComponent π ξ) {r : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (hQM : ∀ b ∈ Q, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e b ∈ boundaryMonoid π ξ) :
    ∃ g ∈ boundaryMonoid π ξ, ¬ IsUnitIn ξ g ∧ (∀ m ∈ boundaryMonoid π ξ, ∃ n : ℕ, IsUnitIn ξ (m / g ^ n)) ∧
      ∀ a, IsUnitIn ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a / g ^ (ord π ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a))) := by
  obtain ⟨-, g, hg, hgU, hall⟩ := hξ
  refine ⟨g, hg, hgU, hall, fun a => ?_⟩
  obtain ⟨n, hn⟩ := exists_isUnitIn_monomial_div_zpow hg.2.1 hall hQ hQM a
  rw [ord_eq_of_isUnitIn_div_zpow hg hgU hall hn]; exact hn

lemma exists_addEquiv_nonneg_iff_of_bijective {r : ℕ} {ι : Type*} [Finite ι] (lam : (Fin r → ℤ) →+ (ι → ℤ)) (hb : Function.Bijective lam) :
    ∃ f : (Fin r → ℤ) ≃+ (Fin r → ℤ), ∀ a, (∀ i, 0 ≤ f a i) ↔ (∀ j, 0 ≤ lam a j) := by
  have := Fintype.ofFinite ι
  let L : (Fin r → ℤ) ≃ₗ[ℤ] (ι → ℤ) := (AddEquiv.ofBijective lam hb).toIntLinearEquiv
  have hcard : Fintype.card ι = r := by
    have h1 := L.finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] at h1
    exact h1.symm
  let σ : ι ≃ Fin r := Fintype.equivFinOfCardEq hcard
  refine ⟨(L.trans (LinearEquiv.funCongrLeft ℤ ℤ σ.symm)).toAddEquiv, fun a => ?_⟩
  have hfa : ∀ i, (L.trans (LinearEquiv.funCongrLeft ℤ ℤ σ.symm)).toAddEquiv a i = lam a (σ.symm i) := by
    intro i; rfl
  constructor
  · intro h j; have := h (σ j); rw [hfa, Equiv.symm_apply_apply] at this; exact this
  · intro h i; rw [hfa]; exact h _
end
end MonomialCoordinates
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization
