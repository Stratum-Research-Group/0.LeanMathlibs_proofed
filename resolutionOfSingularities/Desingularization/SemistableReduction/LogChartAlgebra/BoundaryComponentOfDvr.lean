import Desingularization.SemistableReduction.LogChartAlgebra.LaurentMonomialZpowUnits
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
namespace BoundaryComponents
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isBoundaryComponent_of_dvr (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hMonoidMonomialsAreMonomial : LogCharts.MonoidMonomialsAreMonomial k) (hNoFreeParametersOnStratum : LogCharts.NoFreeParametersOnStratum k)
    {X V : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} (hGS : IsGoodModelOver X π₀ V) {ξ : Subalgebra k K} (hξV : ξ ∈ V)
    [IsDiscreteValuationRing ξ] {f : K} (hfMξ : f ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) ξ) (hfξ : ¬ Desingularization.LogRegularModels.IsUnitIn ξ f) :
    IsBoundaryComponent (Desingularization.LogRegularModels.pullback X π₀) ξ := by
  obtain ⟨hX, hπ₀, hVv, hOv, hgood⟩ := hGS
  have hVo : Desingularization.LogRegularModels.IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : Desingularization.LogRegularModels.IsCoherentIdeal V (Desingularization.LogRegularModels.pullback X π₀) := (hI.pull_idl hX hVo hOv hπ₀).1
  have hNU := nonUnits_subset_radical_of_isDiscreteValuationRing hB ⟨hfMξ.1, hfξ⟩ hfMξ.2.1
  have hst : IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) ξ := ⟨hgood ξ hξV, fun x hx => rad_subset_rad_of_subset (by
      intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact ⟨⟨hfMξ.1, hfξ⟩, hfMξ⟩) (hNU hx)⟩
  obtain ⟨Aξ, hAξ, hξAξ, -⟩ := hV.pt hVv hξV
  have hPtξ : IsPoint ξ := ⟨Aξ, hAξ, hξAξ⟩
  obtain ⟨C⟩ := hgood ξ hξV
  have hc0 : C.c = 0 := hNoFreeParametersOnStratum K (Desingularization.LogRegularModels.pullback X π₀) ξ hPtξ C hst.2
  have hLξ : IsLocalSubalgebra ξ := (hB.spec_iff.mp hξAξ).1
  let T : Set K := {g | ∃ a ∈ C.Q, a ≠ 0 ∧ g = LogCharts.laurentMonomial C.e a}
  have hmaxT : Desingularization.LogRegularModels.nonUnits ξ = Desingularization.LogRegularModels.spanIn ξ T := by
    have : IsEmpty (Fin C.c) := by rw [hc0]; infer_instance
    rw [C.maxl, Set.range_eq_empty, Set.union_empty]; rfl
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible ξ
  have hϖM := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  obtain ⟨t, ⟨a₁, ha₁, ha₁0, rfl⟩, -, ht⟩ :=
    hB.gen_of_princ hLξ hϖ0 (hmaxT.symm.trans (nonU_eq_spanIn_of_maximalIdeal_eq_span hB hϖM))
  have hmaxt : Desingularization.LogRegularModels.nonUnits ξ = Desingularization.LogRegularModels.spanIn ξ {LogCharts.laurentMonomial C.e a₁} := hmaxT.trans ht
  have hπξ : Desingularization.LogRegularModels.pullback X π₀ ξ ⊆ ξ := (hI.at_pt hVo hπ hξV).1
  obtain ⟨htM, htN⟩ := hMonoidMonomialsAreMonomial K (Desingularization.LogRegularModels.pullback X π₀) ξ hPtξ hπξ C a₁ ha₁
  exact ⟨hst, LogCharts.laurentMonomial C.e a₁, htM, (htN.mpr ha₁0).2, fun m hm => exists_isUnitIn_div_pow_of_nonUnits_eq_spanIn hB htM.1 hmaxt hm.1 hm.2.1⟩

lemma isU_laurentMonomial_of_closure_eq_top {ξ : Subalgebra k K} {r : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
    (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (hU : ∀ b ∈ Q, Desingularization.LogRegularModels.IsUnitIn ξ (LogCharts.laurentMonomial e b)) (a : Fin r → ℤ) :
    Desingularization.LogRegularModels.IsUnitIn ξ (LogCharts.laurentMonomial e a) := by
  have ha : a ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := by rw [hQ]; trivial
  induction ha using AddSubgroup.closure_induction with
  | mem b hb => exact hU b hb
  | zero => rw [laurentMonomial_zero]; exact isUnit_one ξ
  | add a b _ _ iha ihb => rw [laurentMonomial_add]; exact isUnit_mul iha ihb
  | neg a _ iha => rw [laurentMonomial_neg]; exact isUnit_inv iha

lemma exists_generator_isU_div_pow_ord {π : Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (hξ : IsBoundaryComponent π ξ) {r : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (hQM : ∀ b ∈ Q, LogCharts.laurentMonomial e b ∈ Desingularization.LogRegularModels.monomials π ξ) :
    ∃ g ∈ Desingularization.LogRegularModels.monomials π ξ, ¬ Desingularization.LogRegularModels.IsUnitIn ξ g ∧ (∀ m ∈ Desingularization.LogRegularModels.monomials π ξ, ∃ n : ℕ, Desingularization.LogRegularModels.IsUnitIn ξ (m / g ^ n)) ∧
      ∀ a, Desingularization.LogRegularModels.IsUnitIn ξ (LogCharts.laurentMonomial e a / g ^ (ord π ξ (LogCharts.laurentMonomial e a))) := by
  obtain ⟨-, g, hg, hgU, hall⟩ := hξ
  refine ⟨g, hg, hgU, hall, fun a => ?_⟩
  obtain ⟨n, hn⟩ := exists_isU_laurentMonomial_div_zpow hg.2.1 hall hQ hQM a
  rw [ord_eq_of_isU_div_zpow hg hgU hall hn]; exact hn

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
end BoundaryComponents
end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
