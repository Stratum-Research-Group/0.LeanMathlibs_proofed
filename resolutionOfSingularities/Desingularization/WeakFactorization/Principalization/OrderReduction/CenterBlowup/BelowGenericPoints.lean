import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.CenterIndices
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
namespace Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.InvariantRounds Desingularization.SemistableReduction.BirationalAlgebra
open scoped Classical

universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (F : Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.BirationalAlgebraFacts k)
variable {K : Type u} [Field K] [Algebra k K]
include F

theorem center_facts_below_generic_point (hMH : MonomialHullEq k) (hGC : GenericPointCharacterization k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ}
    (h3 : ResidualPrincipalInput X π II ρ₀) {z : Subalgebra k K} (hz : z ∈ nonMonomialLocusGenericPoints X π II ρ₀) {R : Subalgebra k K} (hR : R ∈ X)
    (hRz : R ≤ z) (P : LogMonomialPresentation π II R) :
    II R ≠ monomialHull π II R ∧
    (∃ i, Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal z R = _root_.Desingularization.LogRegularModels.spanIn R (((↑) : R → K) '' (Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.parameterCoords P.coordinates (presentation_snc P) '' (centerIndices P i : Set _)))) ∧
    (Finset.univ.filter (fun j => j ∈ hullIndices P)).card = ρ₀ ∧
    II R ⊆ Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal z) (monomialHull π II) R := by
  obtain ⟨⟨hS, hII, -, hHP, hOrd⟩, -, -⟩ := id h3
  have hzX : z ∈ X := hz.1
  have hzne : II z ≠ monomialHull π II z := hz.2.1.1
  obtain ⟨μ, hμ, hμle⟩ := monomialHull_eq_monomial F hMH hS hR P (hHP R hR)
  have key : ∀ f, monomial P.coordinates μ * f ∈ II R →
      ¬ _root_.Desingularization.LogRegularModels.IsUnitIn z f :=
    fun f hf hfu => hzne (eq_monomialHull_of_isUnitIn F hS hII hR hzX hRz P.coordinates P.snc hμ hf hfu)
  have hμhull : monomial P.coordinates μ ∈ monomialHull π II R := by
    rw [hμ]; exact Submodule.subset_span (Set.mem_singleton _)
  have hne : II R ≠ monomialHull π II R := by
    intro h
    refine key 1 ?_ ⟨one_mem z, one_ne_zero, by rw [inv_one]; exact one_mem z⟩
    rw [mul_one, h]; exact hμhull
  have hyR : ∀ l, P.coordinates.y l ∈ R := by
    intro l
    have hl : P.coordinates.y l ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      rw [P.coordinates.maxl]; exact Submodule.subset_span (Or.inr ⟨l, rfl⟩)
    exact hl.1
  have hyB : ∀ j ∈ hullIndices P,
      ¬ _root_.Desingularization.LogRegularModels.IsUnitIn z (P.coordinates.y (P.unit j)) := by
    intro j hj
    apply key
    have h1 : monomial P.coordinates μ ∈
        _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.size j) := by
      have hj' : _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.size j) =
          monomialHull π II R := hj
      rw [hj']; exact hμhull
    have h2 := mul_mem_spanIn_image F (P.coordinates.y (P.unit j)) h1
    rw [P.presentation_eq]
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact Or.inr (Set.mem_iUnion.2 ⟨j, a, ha, rfl⟩)
  have hex : ∃ i, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn z ((P.coordinates.e i : Kˣ) : K) := by
    by_contra hall
    push Not at hall
    obtain ⟨a₀, ha₀, -, hrad⟩ := P.coordinates.bdry
    have hxR : ((∏ i, P.coordinates.e i ^ a₀ i : Kˣ) : K) ∈ R := by
      by_cases h0 : a₀ = 0
      · subst h0; simp
      · have hx : ((∏ i, P.coordinates.e i ^ a₀ i : Kˣ) : K) ∈
            _root_.Desingularization.LogRegularModels.nonUnits R := by
          rw [P.coordinates.maxl]; exact Submodule.subset_span (Or.inl ⟨a₀, ha₀, h0, rfl⟩)
        exact hx.1
    have hxrad : ((∏ i, P.coordinates.e i ^ a₀ i : Kˣ) : K) ∈
        _root_.Desingularization.LogRegularModels.radical R (π R) := by
      rw [hrad]
      exact ⟨hxR, 1, by rw [pow_one]; exact Submodule.subset_span (Set.mem_singleton _)⟩
    obtain ⟨-, n, hn⟩ := hxrad
    have hπz : π z = _root_.Desingularization.LogRegularModels.spanIn z (π R) :=
      F.coherent_ideals.gen hS.is_variety hS.is_ideal hR hzX hRz
    have hsub : ∀ v ∈ _root_.Desingularization.LogRegularModels.spanIn R (π R),
        v ∈ _root_.Desingularization.LogRegularModels.spanIn z (π R) := by
      intro v hv
      change v ∈ Submodule.span R (π R) at hv
      change v ∈ Submodule.span z (π R)
      induction hv using Submodule.span_induction with
      | mem v hv => exact Submodule.subset_span hv
      | zero => exact Submodule.zero_mem _
      | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
      | smul c v _ hv =>
        have hc : (c • v : K) = ((⟨(c : K), hRz c.2⟩ : z) • v : K) := rfl
        rw [hc]; exact Submodule.smul_mem _ _ hv
    have hxz : ((∏ i, P.coordinates.e i ^ a₀ i : Kˣ) : K) ^ n ∈ π z := by
      rw [hπz]; exact hsub _ hn
    have hnu := (generic_point_boundary_subset_nonUnits F hGC h3 hz hxz).2
    apply hnu
    have hu := isUnitIn_zpow (isUnitIn_laurentMonomial P.coordinates a₀ (Z := z) (fun j _ => hall j)) (n : ℤ)
    rw [zpow_natCast] at hu
    exact hu
  obtain ⟨i, hi⟩ := hex
  obtain ⟨Pz, -, hdimz⟩ := generic_point_krullDim_le F hGC h3 hz
  obtain ⟨A, -, hzA, -⟩ := F.normal_variety.pt hS.is_variety hzX
  have : IsLocalRing z := F.subalgebra_spectrum.loc_iff.1 (F.subalgebra_spectrum.spec_iff.1 hzA).1
  have hord : ρ₀ ≤ (Finset.univ.filter (fun j => j ∈ hullIndices P)).card := by
    have h := hOrd R hR hne P
    have e : Fintype.card {j // _root_.Desingularization.LogRegularModels.spanIn R
          (monomial P.coordinates '' P.size j) = monomialHull π II R} =
        Fintype.card {j // j ∈ hullIndices P} := Fintype.card_congr (Equiv.refl _)
    rw [e, Fintype.card_subtype] at h
    exact h
  have hT : ∀ s ∈ centerIndices P i,
      ((Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.parameterCoords
        P.coordinates (presentation_snc P) s : R) : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits z := by
    intro s hs
    have hmem : ((Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.parameterCoords
        P.coordinates (presentation_snc P) s : R) : K) ∈
        insert ((P.coordinates.e i : Kˣ) : K) ((fun j => P.coordinates.y (P.unit j)) '' hullIndices P) := by
      rw [← image_centerIndices P i]
      exact Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hs)
    refine ⟨hRz (Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.parameterCoords
      P.coordinates (presentation_snc P) s).2, ?_⟩
    rcases hmem with h | ⟨j, hj, h⟩
    · rw [h]; exact hi
    · rw [← h]; exact hyB j hj
  have hcard := card_centerIndices P i
  have hdim : ∀ [IsLocalRing z], ringKrullDim z ≤ ((centerIndices P i).card : WithBot ℕ∞) := by
    intro _
    refine hdimz.trans ?_
    rw [hcard]
    exact_mod_cast (by omega : 1 + ρ₀ ≤ (Finset.univ.filter (fun j => j ∈ hullIndices P)).card + 1)
  obtain ⟨hcl, hdimeq⟩ := closureIdeal_eq_spanIn F hS hR hzX hRz P.coordinates (presentation_snc P)
    (centerIndices P i) hT hdim
  refine ⟨hne, ⟨i, hcl⟩, ?_, ?_⟩
  · have h2 := hdimz
    rw [hdimeq, hcard] at h2
    have h3' : (Finset.univ.filter (fun j => j ∈ hullIndices P)).card + 1 ≤ 1 + ρ₀ := by exact_mod_cast h2
    omega
  · intro g hg
    rw [P.presentation_eq] at hg
    have hgen : ∀ g ∈ (monomial P.coordinates '' P.initialSize ∪
        ⋃ j, (fun a => monomial P.coordinates a * P.coordinates.y (P.unit j)) '' P.size j),
        ∃ f ∈ R, g = monomial P.coordinates μ * f := by
      rintro g (⟨a, ha, rfl⟩ | hg)
      · exact ⟨monomial P.coordinates (a - μ), monomial_mem _ P.snc _, monomial_split _ (hμle a (Or.inl ha))⟩
      · obtain ⟨j, a, ha, rfl⟩ := Set.mem_iUnion.1 hg
        refine ⟨monomial P.coordinates (a - μ) * P.coordinates.y (P.unit j),
          mul_mem (monomial_mem _ P.snc _) (hyR _), ?_⟩
        dsimp only
        rw [monomial_split _ (hμle a (Or.inr (Set.mem_iUnion.2 ⟨j, ha⟩))), mul_assoc]
    refine Submodule.span_mono ?_ hg
    intro g hg'
    obtain ⟨f, hfR, rfl⟩ := hgen g hg'
    refine ⟨f, ⟨hfR, fun _ => ⟨hRz hfR, key f ?_⟩⟩, monomial P.coordinates μ, hμhull, mul_comm _ _⟩
    rw [P.presentation_eq]; exact Submodule.subset_span hg'

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup
