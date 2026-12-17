import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.BelowGenericPoints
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

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (F : Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.BirationalAlgebraFacts k)
variable {K : Type u} [Field K] [Algebra k K]
include F

theorem idealMul_subset {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hS : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (P : LogMonomialPresentation π II R) : Desingularization.SemistableReduction.BallPresentations.mulIdeal π II R ⊆ II R := by
  classical
  have hπR : π R ⊆ (R : Set K) := by
    obtain ⟨A, hA, hRA, hAX⟩ := F.normal_variety.pt hS.is_variety hR
    obtain ⟨S, -, hSA, -, hSpan⟩ := hS.is_ideal A hA hAX
    have hAR : ∀ x ∈ A, x ∈ R := fun x hx => (F.subalgebra_spectrum.mem_local.mp hx) R hRA
    rw [hSpan R hRA]
    intro x hx
    refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun s hs => hAR s (hSA hs)) R.zero_mem
      (fun _ _ _ _ h₁ h₂ => R.add_mem h₁ h₂) (fun r _ _ h => ?_) hx
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact R.mul_mem r.2 h
  obtain ⟨N, hN⟩ : ∃ N : Submodule R K, II R = N := ⟨_, P.presentation_eq⟩
  intro f hf
  rw [hN]
  change f ∈ Submodule.span R {f | ∃ a ∈ π R, ∃ b ∈ II R, f = a * b} at hf
  refine (Submodule.span_le.mpr ?_) hf
  rintro x ⟨a, ha, b, hb, rfl⟩
  rw [hN] at hb
  have hab : a * b = (⟨a, hπR ha⟩ : R) • b := by
    rw [Subalgebra.smul_def, smul_eq_mul]
  rw [hab]
  exact N.smul_mem _ hb

theorem generic_point_ne_top (hGC : GenericPointCharacterization k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} (h3 : ResidualPrincipalInput X π II ρ₀)
    {z : Subalgebra k K} (hz : z ∈ nonMonomialLocusGenericPoints X π II ρ₀) : z ≠ ⊤ := by
  classical
  rintro rfl
  obtain ⟨P⟩ := h3.1.2.2.1 ⊤ hz.1
  have hr : P.coordinates.r = 1 := ((hGC K X π II ρ₀ h3).1 ⊤ hz P).1
  let i : Fin P.coordinates.r := ⟨0, by omega⟩
  have ha : (Pi.single i 1 : Fin P.coordinates.r → ℤ) ∈ P.coordinates.Q :=
    (P.snc _).mpr (fun j => by by_cases h : j = i <;> simp [h])
  have hne : (Pi.single i 1 : Fin P.coordinates.r → ℤ) ≠ 0 := by
    intro h
    have := congrFun h i
    simp at this
  have hprod : ((∏ j, P.coordinates.e j ^ (Pi.single i (1 : ℤ) : Fin P.coordinates.r → ℤ) j : Kˣ) : K) =
      ((P.coordinates.e i : Kˣ) : K) := by
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have hmem : ((P.coordinates.e i : Kˣ) : K) ∈ LogRegularModels.nonUnits (⊤ : Subalgebra k K) := by
    rw [P.coordinates.maxl]
    exact Submodule.subset_span (Or.inl ⟨_, ha, hne, hprod.symm⟩)
  exact hmem.2 ⟨Algebra.mem_top, Units.ne_zero _, Algebra.mem_top⟩

omit F [Desingularization.PerfectBaseField k] in
theorem centerIndices_generators {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) (i : Fin P.coordinates.r) :
    insert ((P.coordinates.e i : Kˣ) : K) ((fun j => P.coordinates.y (P.unit j)) '' hullIndices P) =
      (fun i => ((P.coordinates.e i : Kˣ) : K)) '' (({i} : Finset (Fin P.coordinates.r)) : Set (Fin P.coordinates.r)) ∪
        P.coordinates.y '' (((Finset.univ.filter (fun j => j ∈ hullIndices P)).image P.unit : Finset (Fin P.coordinates.c)) : Set (Fin P.coordinates.c)) := by
  rw [Finset.coe_singleton, Set.image_singleton, Finset.coe_image, Set.image_image, Set.singleton_union]
  congr 2
  ext j
  simp

theorem good_center_exists_of_monomialHull_eq (hMH : MonomialHullEq k) (hGC : GenericPointCharacterization k) : GoodCenterExists k := by
  classical
  intro K _ _ X π II ρ₀ h3 z hz
  have hzt : z ≠ ⊤ := generic_point_ne_top F hGC h3 hz
  have hS : SncSpace X π := h3.1.1
  have hLM : IsLogMonomial π II X := h3.1.2.2.1
  have hzX : z ∈ X := hz.1
  have hpt : ∀ R ∈ X, IsPoint R := fun R hR => by
    obtain ⟨A, hA, hRA, -⟩ := F.normal_variety.pt hS.is_variety hR
    exact ⟨A, hA, hRA⟩
  have he : ∀ {R : Subalgebra k K} (P : LogMonomialPresentation π II R) (i : Fin P.coordinates.r),
      ((P.coordinates.e i : Kˣ) : K) ∈ LogRegularModels.nonUnits R := by
    intro R P i
    have ha : (Pi.single i 1 : Fin P.coordinates.r → ℤ) ∈ P.coordinates.Q :=
      (P.snc _).mpr (fun j => by by_cases h : j = i <;> simp [h])
    have hne : (Pi.single i 1 : Fin P.coordinates.r → ℤ) ≠ 0 := by
      intro h
      have := congrFun h i
      simp at this
    have hprod : ((∏ j, P.coordinates.e j ^ (Pi.single i (1 : ℤ) : Fin P.coordinates.r → ℤ) j : Kˣ) : K) =
        ((P.coordinates.e i : Kˣ) : K) := by
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
    rw [P.coordinates.maxl]
    exact Submodule.subset_span (Or.inl ⟨_, ha, hne, hprod.symm⟩)
  have hhull : ∀ R ∈ X, ∀ (P : LogMonomialPresentation π II R), monomialHull π II R ⊆ (R : Set K) := by
    intro R hR P x hx
    rw [hMH K X π II R P hS hR] at hx
    refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun y hy => ?_) R.zero_mem
      (fun _ _ _ _ h₁ h₂ => R.add_mem h₁ h₂) (fun r _ _ h => ?_) hx
    · obtain ⟨a, -, rfl⟩ := hy
      exact Subalgebra.prod_mem R (fun i _ => Subalgebra.pow_mem R (he P i).1 _)
    · rw [Subalgebra.smul_def, smul_eq_mul]
      exact R.mul_mem r.2 h
  have facts := fun {R : Subalgebra k K} (hR : R ∈ X) (hle : R ≤ z) (P : LogMonomialPresentation π II R) =>
    center_facts_below_generic_point F hMH hGC h3 hz hR hle P
  have hnot : ∀ R : Subalgebra k K, R ≤ z → (1 : K) ∉ SemistableReduction.SingularLocusIdeals.closureIdeal z R := by
    intro R hle h
    exact (h.2 hle).2 ⟨z.one_mem, one_ne_zero, by simp⟩
  have hle_of : ∀ R : Subalgebra k K, (1 : K) ∉ SemistableReduction.SingularLocusIdeals.closureIdeal z R → R ≤ z := by
    intro R h
    by_contra hle
    exact h ⟨R.one_mem, fun h' => absurd h' hle⟩
  refine ⟨SemistableReduction.SingularLocusIdeals.closureIdeal z, ?_, hnot z le_rfl⟩
  unfold GoodCenter WeakFactorization.IsPermissibleCenter WeakFactorization.IsRegularCenter
  refine ⟨⟨⟨(F.coherent_ideals.closure hS.is_variety hzX hzt).1, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro R hR
    refine ⟨fun x hx => hx.1, ?_⟩
    by_cases hle : R ≤ z
    swap
    · exact Or.inl ⟨R.one_mem, fun h => absurd h hle⟩
    right
    obtain ⟨P⟩ := hLM R hR
    obtain ⟨i, hi⟩ := (facts hR hle P).2.1
    obtain ⟨hloc, -, -, hnoeth, -⟩ := F.subalgebra_spectrum.pt (hpt R hR)
    have : IsLocalRing R := AwaySubalgebras.isLocalRing_of_isLocalSubalgebra hloc
    have := hnoeth
    have hdim := SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.ringKrullDim_eq_latticeRank_add_numFreeParams
      F.dimension_formula P.coordinates (hpt R hR)
    have hmax := SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.span_range_parameterCoords_eq_maximalIdeal
      P.coordinates P.snc
    have hreg := MonomialIdealPairs.isRegularLocalRing_quotient_span_subset hmax hdim (centerIndices P i)
    have hideal : WeakFactorization.idealAt R (SemistableReduction.SingularLocusIdeals.closureIdeal z) =
        Ideal.span (SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.parameterCoords P.coordinates P.snc ''
          ↑(centerIndices P i)) := by
      unfold WeakFactorization.idealAt
      set S' := SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.parameterCoords P.coordinates P.snc ''
          ↑(centerIndices P i) with hS'
      have hset : {x : R | (x : K) ∈ SemistableReduction.SingularLocusIdeals.closureIdeal z R} =
          ((Ideal.span S' : Ideal R) : Set R) := by
        ext x
        rw [hi]
        have hmap : Submodule.span R (Subtype.val '' S') = Submodule.map (Algebra.linearMap R K) (Ideal.span S') := by
          rw [Submodule.map_span]
          rfl
        change (x : K) ∈ Submodule.span R (Subtype.val '' S') ↔ x ∈ Ideal.span S'
        rw [hmap, Submodule.mem_map]
        constructor
        · rintro ⟨y, hy, hyx⟩
          have : y = x := Subtype.ext hyx
          exact this ▸ hy
        · intro hx
          exact ⟨x, hx, rfl⟩
      rw [hset, Ideal.span_eq]
    rw [hideal]
    have := hreg
    exact ⟨(Ideal.Quotient.isDomain_iff_prime _).mp (RegularLocalRings.Normality.IsRegularLocalRing.isDomain _), hreg⟩
  · intro R hR h1
    have hle := hle_of R h1
    obtain ⟨P⟩ := hLM R hR
    obtain ⟨i, hi⟩ := (facts hR hle P).2.1
    refine ⟨P.coordinates, P.snc, {i}, (Finset.univ.filter (fun j => j ∈ hullIndices P)).image P.unit, ?_⟩
    rw [hi, image_centerIndices, centerIndices_generators]
  · intro R hR h1
    by_cases hle : R ≤ z
    swap
    · exact ⟨R.one_mem, fun h => absurd h hle⟩
    obtain ⟨P⟩ := hLM R hR
    obtain ⟨-, ⟨i, hi⟩, -, hsub⟩ := facts hR hle P
    have h2 := hsub (idealMul_subset F hS hR P h1)
    obtain ⟨N, hN⟩ : ∃ N : Submodule R K, SemistableReduction.SingularLocusIdeals.closureIdeal z R = N := ⟨_, hi⟩
    rw [hN]
    change (1 : K) ∈ Submodule.span R
      {f | ∃ a ∈ SemistableReduction.SingularLocusIdeals.closureIdeal z R, ∃ b ∈ monomialHull π II R, f = a * b} at h2
    refine (Submodule.span_le.mpr ?_) h2
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [hN] at ha
    have hab : a * b = (⟨b, hhull R hR P hb⟩ : R) • a := by
      rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]
    rw [hab]
    exact N.smul_mem _ ha
  · intro R hR h1
    have hle := hle_of R h1
    obtain ⟨P⟩ := hLM R hR
    obtain ⟨hne, -, hcard, -⟩ := facts hR hle P
    refine ⟨⟨hne, fun hOrd => ?_⟩, fun P' => ?_⟩
    · have h' := hOrd P
      have heq : Fintype.card {j // LogRegularModels.spanIn R (monomial P.coordinates '' P.size j) = monomialHull π II R} =
          ({j | j ∈ hullIndices P} : Finset (Fin P.coefficient')).card := by
        rw [Fintype.card_subtype]
        congr 1
      omega
    · obtain ⟨-, ⟨i, hi⟩, -, hsub⟩ := facts hR hle P'
      exact ⟨⟨i, by rw [hi, image_centerIndices]⟩, hsub⟩

end

theorem good_center_exists_of_monomialHull_eq_of_perfect {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hMH : MonomialHullEq k) (hGC : GenericPointCharacterization k) : GoodCenterExists k := by
  exact good_center_exists_of_monomialHull_eq (MonomialIdealPairs.birational_algebra_facts k) hMH hGC

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup
