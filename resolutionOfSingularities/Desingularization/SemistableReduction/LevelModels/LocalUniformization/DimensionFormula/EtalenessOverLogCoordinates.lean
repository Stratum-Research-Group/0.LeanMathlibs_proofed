import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartNearGoodPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogCoordinateIndependence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FormallyUnramifiedAtPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.UnitFaceAndNormalityDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AdjoinTermsFG
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isLocalization_away (hB : SpecLocalizationProperties vk) {A : Subalgebra vk.integer K} (f : A) (hf : (f : K) ≠ 0) :
    @IsLocalization.Away A _ f (away A (f : K)) _ (Subalgebra.inclusion (le_away A (f : K))).toRingHom.toAlgebra := by
  let _ : Algebra A (away A (f : K)) := (Subalgebra.inclusion (le_away A (f : K))).toRingHom.toAlgebra
  have hinv : (f : K)⁻¹ ∈ away A (f : K) := Algebra.subset_adjoin (Or.inr rfl)
  have hfu : IsUnit (algebraMap A (away A (f : K)) f) :=
    isUnit_iff_exists_inv.2 ⟨⟨(f : K)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hf)⟩
  rw [IsLocalization.Away, isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, n, rfl⟩
    rw [map_pow]; exact hfu.pow n
  · intro z
    obtain ⟨n, hn⟩ := (hB.mem_away f.2 hf).1 z.2
    refine ⟨(⟨(f : K) ^ n * z, hn⟩, ⟨f ^ n, n, rfl⟩), Subtype.ext ?_⟩
    show (z : K) * ((f : K) ^ n) = (f : K) ^ n * z
    ring
  · intro x y hxy
    refine ⟨1, ?_⟩
    have h1 := congrArg (fun z : away A (f : K) => (z : K)) hxy
    have h2 : (x : K) = y := h1
    rw [Subtype.ext h2]
end

theorem monoidTermAlgebra_fg {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
    (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) {r c d : ℕ} (e : Fin r → Kˣ) {Q : Set (k × (Fin r → ℤ))} (hQ : IsPolytopeMonoid vk Q) (y : Fin c → K)
    (W : Fin d → K) : (monoidTermAlgebra (vk := vk) e Q y W).FG := by
  obtain ⟨G, hG1, hG2⟩ := HomogeneousComponents.exists_finset_monomialTerm_generating hM1 e hQ
  rw [Subalgebra.fg_def]
  refine ⟨(G : Set K) ∪ Set.range y ∪ Set.range W,
    (G.finite_toSet.union (Set.finite_range y)).union (Set.finite_range W), le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_mono ?_
    rintro x ((hx | hx) | hx)
    · exact Or.inl (Or.inl (hG1 x hx))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  · refine Algebra.adjoin_le ?_
    rintro x ((⟨q, hq, rfl⟩ | hx) | hx)
    · exact hG2 _ (fun g hg => Algebra.subset_adjoin (Or.inl (Or.inl hg))) q hq
    · exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
    · exact Algebra.subset_adjoin (Or.inr hx)

set_option maxHeartbeats 850000 in
theorem chartEtaleOverLogCoordinates_of_isIntegrallyClosed (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : SpecLocalizationProperties vk) (hU : EtaleOfFormallyUnramifiedInjective vk) (hN : MonoidTermAlgebraIsIntegrallyClosed vk)
    (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) : ChartEtaleOverLogCoordinates vk := by
  intro K _ _ A R πR hA hR C h hind
  classical
  set P := monoidTermAlgebra (vk := vk) C.e C.monoid C.y C.W with hPdef
  obtain ⟨-, -, -, hAFT⟩ := hB.chart hA
  have hloc : IsLocalizationOf A R := (hB.spec_iff.1 hR).2
  have hAR : A ≤ R := hloc.1
  obtain ⟨p, hpP, hp, -, hIsLoc⟩ := hB.atPrime hAR hR
  have hPR : P ≤ R := h.trans hAR
  have hOM : IsPolytopeMonoid vk C.monoid := ⟨C.m, C.t, fun h0 => (C.hor h0).1, rfl⟩
  set G0 : Set K := {f | ∃ q ∈ C.monoid, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ C.monoid ∧ f = monomialTerm C.e q} ∪ Set.range C.y
  have hG0P : G0 ⊆ P := by
    rintro f (⟨a, ha, -, -, rfl⟩ | ⟨i, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
  have hmax : nonunitsIn R ⊆ span R G0 := C.maxl.subset
  have hWP : ∀ i, C.W i ∈ P := fun i => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  have hUR := formallyUnramified_of_isPoint hB hPR ⟨A, hA, hR⟩ hG0P (nonunitGenerators_subset_nonunitsIn C) hmax hWP C.sep
  let _ : Algebra P A := (Subalgebra.inclusion h).toRingHom.toAlgebra
  let _ : Algebra A R := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
  let _ : Algebra P R := (Subalgebra.inclusion hPR).toRingHom.toAlgebra
  have : IsScalarTower P A R := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : IsScalarTower vk.integer P A := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : Algebra.FiniteType vk.integer A := hAFT
  have : Algebra.FiniteType P A := Algebra.FiniteType.of_restrictScalars_finiteType vk.integer P A
  have : IsLocalization.AtPrime R p := hIsLoc
  let e : Localization.AtPrime p ≃ₐ[P] R :=
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) R).restrictScalars P
  have : Algebra.IsUnramifiedAt P p := Algebra.FormallyUnramified.of_equiv e.symm
  obtain ⟨f, hfp, hfU⟩ := Algebra.exists_formallyUnramified_of_isUnramifiedAt (R := P) p
  have hfR : IsUnitIn R (f : K) := by
    have := (hp f).not.1 hfp; exact not_not.1 this
  have hf0 : (f : K) ≠ 0 := hfR.2.1
  set B := away A (f : K)
  let _ : Algebra A B := (Subalgebra.inclusion (le_away A (f : K))).toRingHom.toAlgebra
  let _ : Algebra P B := (Subalgebra.inclusion (h.trans (le_away A (f : K)))).toRingHom.toAlgebra
  have : IsScalarTower P A B := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : IsLocalization.Away f B := isLocalization_away hB f hf0
  let e2 : Localization.Away f ≃ₐ[P] B :=
    (IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f) B).restrictScalars P
  have : Algebra.FormallyUnramified P B := Algebra.FormallyUnramified.of_equiv e2
  have hPfg : P.FG := monoidTermAlgebra_fg hM1 C.e hOM C.y C.W
  have : Algebra.FiniteType vk.integer P := (Subalgebra.fg_iff_finiteType P).1 hPfg
  have : IsIntegrallyClosed P := hN K C.r C.c C.d C.e C.monoid C.y C.W hOM hind
  have hBc := hB.away_chart hA f.2 hf0
  have : Algebra.FiniteType vk.integer B := (Subalgebra.fg_iff_finiteType B).1 hBc.1.1
  have : IsScalarTower vk.integer P B := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : Algebra.FiniteType P B := Algebra.FiniteType.of_restrictScalars_finiteType vk.integer P B
  have hinj : Function.Injective (algebraMap P B) := Subalgebra.inclusion_injective _
  exact ⟨f, f.2, hfR, hU P B hinj inferInstance⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints
