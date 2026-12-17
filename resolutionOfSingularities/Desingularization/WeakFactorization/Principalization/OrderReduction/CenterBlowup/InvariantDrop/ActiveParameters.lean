import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.InvariantDrop.ChartOverCenter.ChartOverCenter
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.InvariantDrop
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.InvariantRounds Desingularization.SemistableReduction.BirationalAlgebra

universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem monomialUpToUnit_exponent {X : _root_.Desingularization.LogRegularModels.Model k K} {π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R z : Subalgebra k K} {P : LogMonomialPresentation π II R} {i : Fin P.coordinates.r}
    (D : ChartOverCenter X π C P i z) (a : Fin P.coordinates.r) : _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial D.coords ((P.coordinates.e a : Kˣ) : K) := by
  rw [D.exponent_eq a]
  have hg : _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial D.coords D.centerGenerator := by rw [D.centerGenerator_eq]; exact _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.mul _ (_root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.of_isUnitIn _ D.generatorUnit_isUnitIn) (_root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.coord _ _)
  refine _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.mul _ (_root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.mul _ ?_ (_root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.of_isUnitIn _ (D.exponentUnit_isUnitIn a))) ?_
  · split_ifs
    · exact hg
    · exact _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.one _
  · generalize D.exponentIndex a = o
    cases o with
    | none => exact _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.one _
    | some a' => exact _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.coord _ a'

theorem monomialUpToUnit_centerGenerator_mul_monomial {X : _root_.Desingularization.LogRegularModels.Model k K} {π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R z : Subalgebra k K} {P : LogMonomialPresentation π II R} {i : Fin P.coordinates.r}
    (D : ChartOverCenter X π C P i z) (μ : Fin P.coordinates.r → ℕ) : _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial D.coords (D.centerGenerator * monomial P.coordinates μ) := by
  have hg : _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial D.coords D.centerGenerator := by rw [D.centerGenerator_eq]; exact _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.mul _ (_root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.of_isUnitIn _ D.generatorUnit_isUnitIn) (_root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.coord _ _)
  refine _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.mul _ hg ?_
  unfold monomial
  exact _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.prod _ _ _ fun a _ => _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial.pow _ (monomialUpToUnit_exponent D a) _

theorem parameterIndex_ne_none {X : _root_.Desingularization.LogRegularModels.Model k K} {π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hC : IsPermissibleCenter X π C)
    {R z : Subalgebra k K} (hR : R ∈ X) {P : LogMonomialPresentation π II R} {i : Fin P.coordinates.r} (D : ChartOverCenter X π C P i z)
    (hz : z ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C) (hd : _root_.Desingularization.LogRegularModels.Dominates z R) {μ : Fin P.coordinates.r → ℕ}
    (hμ : monomialHull π II R = _root_.Desingularization.LogRegularModels.spanIn R {monomial P.coordinates μ}) (hA : ∀ j, j ∈ hullIndices P ↔ μ ∈ P.size j)
    (hsub : II R ⊆ Desingularization.SemistableReduction.BallPresentations.mulIdeal C (monomialHull π II) R)
    (hJ : _root_.Desingularization.LogRegularModels.pullback X II z ≠ monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) z) : ∀ t, D.parameterIndex t ≠ none := by
  intro t ht
  have hzL : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra z := (TowerComposition.isLocal_and_dominates_of_mem_normalizedBlowup hz).1
  have hyt := D.parameter_eq t
  rw [ht] at hyt
  by_cases htT : t ∈ activeParameters P
  · obtain ⟨j, hj, rfl⟩ := (mem_activeParameters P t).1 htT
    rw [if_pos htT] at hyt
    set M0 := monomial P.coordinates μ
    have hpII : _root_.Desingularization.LogRegularModels.pullback X II z = _root_.Desingularization.LogRegularModels.spanIn z (II R) := _root_.Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_spanIn_of_dominates hX.is_variety hzL hR hd
    have hmem : M0 * P.coordinates.y (P.unit j) ∈ II R := by
      rw [P.presentation_eq]
      exact _root_.Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_spanIn_of_mem (Or.inr (Set.mem_iUnion.2 ⟨j, ⟨μ, (hA j).1 hj, rfl⟩⟩))
    have hu := D.parameterUnit_isUnitIn (P.unit j)
    have hgM : D.centerGenerator * M0 ∈ _root_.Desingularization.LogRegularModels.spanIn z (II R) := by
      have h1 : M0 * P.coordinates.y (P.unit j) ∈ _root_.Desingularization.LogRegularModels.spanIn z (II R) := _root_.Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_spanIn_of_mem hmem
      have e : D.centerGenerator * M0 = (D.parameterUnit (P.unit j))⁻¹ * (M0 * P.coordinates.y (P.unit j)) := by
        rw [hyt]; simp only [coordinateOrOne]; field_simp [hu.2.1]
      rw [e]
      exact Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.mul_mem_spanIn hu.2.2 h1
    have hsubz : II R ⊆ _root_.Desingularization.LogRegularModels.spanIn z {D.centerGenerator * M0} := by
      intro x hx
      have hx' : x ∈ _root_.Desingularization.LogRegularModels.spanIn z (_root_.Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ C R, ∃ b ∈ monomialHull π II R, f = a * b}) :=
        _root_.Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_spanIn_of_mem (hsub hx)
      rw [MonomialIdealPairs.spanIn_spanIn hd.1] at hx'
      refine Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.spanIn_subset_spanIn_of_subset ?_ hx'
      rintro _ ⟨c, hc, m, hm, rfl⟩
      have hc' : c ∈ _root_.Desingularization.LogRegularModels.spanIn z {D.centerGenerator} := by
        rw [← D.pullback_center_eq]; exact _root_.Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_spanIn_of_mem ⟨R, hR, hd, hc⟩
      rw [hμ] at hm
      obtain ⟨α, hα, rfl⟩ := _root_.Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_spanIn_singleton_iff.1 hc'
      obtain ⟨β, hβ, rfl⟩ := _root_.Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_spanIn_singleton_iff.1 hm
      exact _root_.Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_spanIn_singleton_iff.2 ⟨α * β, mul_mem hα (hd.1 hβ), by ring⟩
    have hXn : SncSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) := (Desingularization.WeakFactorization.LogChartChanges.snc_normalizedBlowup_of_permissible k K X π C hX hC).1
    have hMono : D.centerGenerator * M0 ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) z := Transform.mem_monomials_of_monomialUpToUnit hXn hz D.coords D.coords_snc (monomialUpToUnit_centerGenerator_mul_monomial D μ)
    apply hJ
    apply Set.Subset.antisymm (_root_.Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.subset_monomialHull _ _ _)
    refine (_root_.Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.monomialHull_subset hMono ?_).trans ?_
    · rw [hpII]; exact Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.spanIn_subset_spanIn_of_subset hsubz
    · rw [hpII]; exact Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.spanIn_subset_spanIn_of_subset (Set.singleton_subset_iff.2 hgM)
  · rw [if_neg htT] at hyt
    have hN : P.coordinates.y t ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by rw [P.coordinates.maxl]; exact Submodule.subset_span (Or.inr ⟨t, rfl⟩)
    have hN' := hd.2 hN
    apply hN'.2
    rw [hyt]
    simp only [coordinateOrOne, one_mul, mul_one]
    exact D.parameterUnit_isUnitIn t

theorem card_active_le {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) : Nat.card (hullIndices P) ≤ P.coordinates.c := by
  calc Nat.card (hullIndices P) ≤ Nat.card (Fin P.coefficient') :=
        Nat.card_le_card_of_injective (fun x => x.1) Subtype.val_injective
    _ = P.coefficient' := Nat.card_eq_fintype_card.trans (Fintype.card_fin _)
    _ ≤ P.coordinates.c := by simpa using Fintype.card_le_of_injective P.unit P.unit_injective

theorem card_activeParameters {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) :
    (activeParameters P).card = Nat.card (hullIndices P) := by
  classical
  unfold activeParameters
  rw [Finset.card_image_of_injective _ P.unit_injective, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem card_le_of_parameter_map {c r' c' : ℕ} (fy : Fin c → Option (Fin r' ⊕ Fin c')) (h3 : ∀ t, fy t ≠ none)
    (h4 : ∀ t a, fy t ≠ some (Sum.inl a)) (h6 : ∀ t s, fy t = fy s → fy t ≠ none → t = s) : c ≤ c' := by
  have hY : ∀ t, ∃ t', fy t = some (Sum.inr t') := by
    intro t
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (h3 t)
    rcases x with a | t'
    · exact absurd hx (h4 t a)
    · exact ⟨t', hx⟩
  have hF : Function.Injective (fun t => (hY t).choose) := by
    intro t s e
    have h1a := (hY t).choose_spec
    have h1b := (hY s).choose_spec
    refine h6 t s ?_ ?_
    · rw [h1a, h1b]; simp only at e; rw [e]
    · rw [h1a]; exact Option.some_ne_none _
  simpa using Fintype.card_le_of_injective _ hF

theorem generic_point_chart (hU : HypothesesPreservedByBlowup k) (hGC : GenericPointCharacterization k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ}
    (h3 : ResidualPrincipalInput X π II ρ₀) (hG : GoodCenter X π II ρ₀ C) {z R : Subalgebra k K}
    (hz : z ∈ nonMonomialLocusGenericPoints (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) ρ₀) (hR : R ∈ X) (h1 : (1 : K) ∉ C R)
    (hd : _root_.Desingularization.LogRegularModels.Dominates z R) (P : LogMonomialPresentation π II R) :
    GenericCoordinates P ∧ ∃ i, ∃ D : ChartOverCenter X π C P i z, (∀ t, D.parameterIndex t ≠ none) ∧ D.coords.r = 1 ∧ D.coords.c = P.coordinates.c := by
  have hX := h3.1.1
  obtain ⟨μ, i, hμ, hle, hA, -, hCi, hsub, hρ, -⟩ := Transform.good_center_facts TowerComposition.monomialHull_eq_span_presentation h3 hG hR h1 P
  obtain ⟨D⟩ := chartOverCenter_nonempty hX hG.1 hR P i hCi hz.1 hd
  have hfy := parameterIndex_ne_none hX hG.1 hR D hz.1 hd hμ hA hsub hz.2.1.1
  have hcount := card_add_le_of_index_maps i D.exceptionalIndex D.exponentIndex D.parameterIndex (fun a ha => D.exponentIndex_ne_none a (by simpa using ha)) D.exponentIndex_ne_exceptional hfy D.parameterIndex_ne_exponent
    D.exponentIndex_injective D.parameterIndex_injective
  have hcy := card_le_of_parameter_map D.parameterIndex hfy D.parameterIndex_ne_exponent D.parameterIndex_injective
  have h3' := hU K X π II C ρ₀ h3 hG
  obtain ⟨Pz, -, hdim⟩ := generic_point_krullDim_le (MonomialIdealPairs.birational_algebra_facts k) hGC h3' hz
  have : IsLocalRing z := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).loc_iff.1 (TowerComposition.isLocal_and_dominates_of_mem_normalizedBlowup hz.1).1
  have hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint z := MonomialIdealPairs.isPoint_of_mem (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k) h3'.1.1.is_variety hz.1
  have e := _root_.Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.ringKrullDim_eq_latticeRank_add_numFreeParams (MonomialIdealPairs.birational_algebra_facts k).dimension_formula D.coords hpt
  have hle' : D.coords.r + D.coords.c ≤ 1 + ρ₀ := by
    have h := hdim
    rw [e] at h
    exact_mod_cast h
  have hcA := card_active_le P
  have hr : 0 < P.coordinates.r := Fin.pos i
  have hr' : 0 < D.coords.r := Fin.pos D.exceptionalIndex
  have hr1 : P.coordinates.r = 1 := by omega
  have hAc : Nat.card (hullIndices P) = P.coordinates.c := by omega
  refine ⟨⟨hr1, fun t => (mem_activeParameters P t).1 ?_⟩, i, D, hfy, by omega, by omega⟩
  have : activeParameters P = Finset.univ := Finset.eq_univ_of_card _ (by rw [card_activeParameters, hAc, Fintype.card_fin])
  rw [this]; exact Finset.mem_univ t

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.InvariantDrop
