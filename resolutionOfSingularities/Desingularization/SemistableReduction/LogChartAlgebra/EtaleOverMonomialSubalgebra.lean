import Desingularization.SemistableReduction.LogChartAlgebra.LogChartExistence
import Desingularization.SemistableReduction.LogChartAlgebra.MonomialsIndependentOfDimension
import Desingularization.SemistableReduction.LogChartAlgebra.FormallyUnramifiedAtPoint
import Desingularization.SemistableReduction.LogChartAlgebra.UnitMonomialsAndSaturation
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isLocalizationAway_away (hB : SubalgebraSpectrumProperties k) {A : Subalgebra k K} (f : A) (hf : (f : K) ≠ 0) :
    @IsLocalization.Away A _ f (away A (f : K)) _ (Subalgebra.inclusion (le_away A (f : K))).toRingHom.toAlgebra := by
  let _ : Algebra A (away A (f : K)) := (Subalgebra.inclusion (le_away A (f : K))).toRingHom.toAlgebra
  have hinv : (f : K)⁻¹ ∈ away A (f : K) := Algebra.subset_adjoin (Or.inr rfl)
  have hfu : IsUnit (algebraMap A (away A (f : K)) f) :=
    isUnit_iff_exists_inv.2 ⟨⟨(f : K)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hf)⟩
  rw [IsLocalization.Away, isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, n, rfl⟩
    rw [map_pow]
    exact hfu.pow n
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

theorem etaleOverMonomialSubalgebra_of_saturatedIsNormal (k : Type u) [Field k] (hB : SubalgebraSpectrumProperties k) (hU : EtaleOfFormallyUnramifiedOverNormalDomain.{u}) (hN : SaturatedMonoidAlgebraIsNormal k) :
    EtaleOverMonomialSubalgebra k := by
  intro K _ _ A R πR hA hR C h hind
  classical
  set P := monomialSubalgebra (k := k) C.e C.Q C.y C.W with hPdef
  obtain ⟨-, -, -, hAFT⟩ := hB.chart hA
  have hloc : IsLocalizationOf A R := (hB.spec_iff.1 hR).2
  have hAR : A ≤ R := hloc.1
  obtain ⟨p, hpP, hp, -, hIsLoc⟩ := hB.atPrime hAR hR
  have hPR : P ≤ R := h.trans hAR
  set G0 : Set K := {f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y
  have hG0P : G0 ⊆ P := by
    rintro f (⟨a, ha, -, rfl⟩ | ⟨i, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
  have hmax : Desingularization.LogRegularModels.nonUnits R ⊆ Desingularization.LogRegularModels.spanIn R G0 := by rw [C.maxl]
  have hWP : ∀ i, C.W i ∈ P := fun i => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  have hUR := formallyUnramified_of_isPoint hB hPR ⟨A, hA, hR⟩ hG0P (generators_subset_nonunits C) hmax hWP C.sep
  let _ : Algebra P A := (Subalgebra.inclusion h).toRingHom.toAlgebra
  let _ : Algebra A R := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
  let _ : Algebra P R := (Subalgebra.inclusion hPR).toRingHom.toAlgebra
  have : IsScalarTower P A R := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : Algebra.FiniteType k A := hAFT
  have : Algebra.FiniteType P A := Algebra.FiniteType.of_restrictScalars_finiteType k P A
  have : IsLocalization.AtPrime R p := hIsLoc
  let e : Localization.AtPrime p ≃ₐ[P] R :=
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) R).restrictScalars P
  have : Algebra.IsUnramifiedAt P p := Algebra.FormallyUnramified.of_equiv e.symm
  obtain ⟨f, hfp, hfU⟩ := Algebra.exists_formallyUnramified_of_isUnramifiedAt (R := P) p
  have hfR : Desingularization.LogRegularModels.IsUnitIn R (f : K) := by
    have := (hp f).not.1 hfp
    exact not_not.1 this
  have hf0 : (f : K) ≠ 0 := hfR.2.1
  set B := away A (f : K)
  let _ : Algebra A B := (Subalgebra.inclusion (le_away A (f : K))).toRingHom.toAlgebra
  let _ : Algebra P B := (Subalgebra.inclusion (h.trans (le_away A (f : K)))).toRingHom.toAlgebra
  have : IsScalarTower P A B := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : IsLocalization.Away f B := isLocalizationAway_away hB f hf0
  let e2 : Localization.Away f ≃ₐ[P] B :=
    (IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f) B).restrictScalars P
  have : Algebra.FormallyUnramified P B := Algebra.FormallyUnramified.of_equiv e2
  have hPfg : P.FG := monomialSubalgebra_fg C.e C.fg C.y C.W
  have : Algebra.FiniteType k P := (Subalgebra.fg_iff_finiteType P).1 hPfg
  have : IsNoetherianRing P := Algebra.FiniteType.isNoetherianRing k P
  have : IsIntegrallyClosed P := hN K C.r C.c C.d C.e C.Q C.y C.W C.fg C.sat C.gen hind
  have hBc := hB.away_chart hA f.2 hf0
  have : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 hBc.1.1
  have : IsScalarTower k P B := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : Algebra.FiniteType P B := Algebra.FiniteType.of_restrictScalars_finiteType k P B
  have hinj : Function.Injective (algebraMap P B) := Subalgebra.inclusion_injective _
  exact ⟨f, f.2, hfR, hU P B hinj inferInstance⟩

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts
