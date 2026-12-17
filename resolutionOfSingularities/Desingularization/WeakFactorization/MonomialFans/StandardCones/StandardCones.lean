import Desingularization.WeakFactorization.MonomialFans.ModelComposition.ModelComposition
import Desingularization.SemistableReduction.LogChartAlgebra.FractionalWeightsOfNonSnc
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionProperties
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToroidalFans
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization Desingularization.WeakFactorization Desingularization.WeakFactorization.MonomialFans.ModelComposition

universe u

end Desingularization.WeakFactorization.ToroidalFans

namespace Desingularization.WeakFactorization.MonomialFans.StandardCones
open Desingularization.WeakFactorization.ToroidalFans
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization Desingularization.WeakFactorization ModelComposition
universe u

section
variable {m : ℕ}

def IsStandard (σ : Finset (Fin m → ℤ)) : Prop := ∀ v ∈ σ, ∃ i, v = Pi.single i 1

theorem single_one_apply_of_ne {i j : Fin m} (h : j ≠ i) : (Pi.single i (1 : ℤ) : Fin m → ℤ) j = 0 := by
  simp [Pi.single_apply, h]

theorem single_one_injective {i j : Fin m} (h : (Pi.single i (1 : ℤ) : Fin m → ℤ) = Pi.single j 1) : i = j := by
  by_contra hij
  have h1 := congrFun h i
  rw [Pi.single_eq_same, single_one_apply_of_ne hij] at h1
  exact one_ne_zero h1

theorem sum_single_mul (i : Fin m) (y : Fin m → ℤ) : ∑ l, (Pi.single i (1 : ℤ) : Fin m → ℤ) l * y l = y i := by
  simp [Pi.single_apply]

private theorem sum_smul_apply_of_isStandard {σ : Finset (Fin m → ℤ)} (h : IsStandard σ)
    (c : (Fin m → ℤ) → ℚ) (j : Fin m) :
    (∑ v ∈ σ, c v • fun i => ((v i : ℤ) : ℚ)) j =
      if (Pi.single j 1 : Fin m → ℤ) ∈ σ then c (Pi.single j 1) else 0 := by
  rw [Finset.sum_apply]
  have key : ∀ v ∈ σ, (c v • fun i => ((v i : ℤ) : ℚ)) j =
      if v = (Pi.single j 1 : Fin m → ℤ) then c v else 0 := by
    intro v hv
    obtain ⟨i, rfl⟩ := h v hv
    by_cases hij : i = j
    · subst hij
      simp
    · have h1 : (Pi.single i (1 : ℤ) : Fin m → ℤ) j = 0 := single_one_apply_of_ne (Ne.symm hij)
      have h2 : (Pi.single i (1 : ℤ) : Fin m → ℤ) ≠ Pi.single j 1 := fun e => hij (single_one_injective e)
      simp [h1, h2]
  rw [Finset.sum_congr rfl key]
  simp

theorem cone_eq_of_isStandard {σ : Finset (Fin m → ℤ)} (h : IsStandard σ) :
    rationalCone σ = {x | ∀ i, 0 ≤ x i ∧ ((Pi.single i 1 : Fin m → ℤ) ∉ σ → x i = 0)} := by
  ext x
  simp only [rationalCone, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, hc, rfl⟩ i
    rw [sum_smul_apply_of_isStandard h]
    split_ifs with hi
    · exact ⟨hc _, fun h' => absurd hi h'⟩
    · exact ⟨le_rfl, fun _ => rfl⟩
  · intro hx
    refine ⟨fun v => max 0 (∑ i, ((v i : ℤ) : ℚ) * x i), fun v => le_max_left _ _, ?_⟩
    funext j
    rw [sum_smul_apply_of_isStandard h]
    split_ifs with hj
    · have hs : ∑ i, (((Pi.single j (1 : ℤ) : Fin m → ℤ) i : ℤ) : ℚ) * x i = x j := by
        simp [Pi.single_apply]
      rw [hs]
      exact (max_eq_right (hx j).1).symm
    · exact (hx j).2 hj

theorem subset_of_cone_subset {σ τ : Finset (Fin m → ℤ)} (hσ : IsStandard σ) (hτ : IsStandard τ) (h : rationalCone σ ⊆ rationalCone τ) : σ ⊆ τ := by
  intro v hv
  obtain ⟨i, rfl⟩ := hσ v hv
  have hmem : (fun j => (((Pi.single i (1 : ℤ) : Fin m → ℤ) j : ℤ) : ℚ)) ∈ rationalCone σ := by
    rw [cone_eq_of_isStandard hσ]
    simp only [Set.mem_ofPred_eq]
    intro j
    by_cases hji : j = i
    · subst hji
      exact ⟨by simp, fun h' => absurd hv h'⟩
    · exact ⟨by simp [single_one_apply_of_ne hji], fun _ => by simp [single_one_apply_of_ne hji]⟩
  have h2 := h hmem
  rw [cone_eq_of_isStandard hτ] at h2
  simp only [Set.mem_ofPred_eq] at h2
  by_contra hn
  have h3 := (h2 i).2 hn
  simp at h3

theorem cone_inter {σ τ : Finset (Fin m → ℤ)} (hσ : IsStandard σ) (hτ : IsStandard τ) :
    rationalCone σ ∩ rationalCone τ = rationalCone (σ ∩ τ) := by
  have hστ : IsStandard (σ ∩ τ) := fun v hv => hσ v (Finset.mem_inter.1 hv).1
  rw [cone_eq_of_isStandard hσ, cone_eq_of_isStandard hτ, cone_eq_of_isStandard hστ]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_inter]
  constructor
  · rintro ⟨h1, h2⟩ i
    refine ⟨(h1 i).1, fun h => ?_⟩
    by_cases hs : (Pi.single i 1 : Fin m → ℤ) ∈ σ
    · exact (h2 i).2 (fun ht => h ⟨hs, ht⟩)
    · exact (h1 i).2 hs
  · intro h
    exact ⟨fun i => ⟨(h i).1, fun hn => (h i).2 (fun hs => hn hs.1)⟩,
      fun i => ⟨(h i).1, fun hn => (h i).2 (fun hs => hn hs.2)⟩⟩

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_localCone {m : ℕ} {ξ : Fin m → Subalgebra k K} {R : Subalgebra k K} {v : Fin m → ℤ} :
    v ∈ _root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R ↔ ∃ i, R ≤ ξ i ∧ Pi.single i 1 = v := by
  classical
  simp only [_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]

theorem isStandard_localCone {m : ℕ} (ξ : Fin m → Subalgebra k K) (R : Subalgebra k K) : IsStandard (_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R) := by
  intro v hv
  obtain ⟨i, -, rfl⟩ := mem_localCone.1 hv
  exact ⟨i, rfl⟩

theorem monomials_congr {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) : _root_.Desingularization.LogRegularModels.monomials π R = _root_.Desingularization.LogRegularModels.monomials π' R := by
  simp only [_root_.Desingularization.LogRegularModels.monomials, h]

theorem order_congr {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (h : π ξ = π' ξ) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ = Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π' ξ := by
  funext x
  unfold Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord
  rw [monomials_congr h]

theorem isComponent_congr {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (h : π ξ = π' ξ) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π ξ ↔ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π' ξ := by
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent,
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint,
    _root_.Desingularization.LogRegularModels.IsLogRegular, monomials_congr h, h]

theorem eq_of_mem_spec_of_dominates {R R' : Subalgebra k K} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) (h1 : R' ∈ _root_.Desingularization.LogRegularModels.spec R) (h2 : _root_.Desingularization.LogRegularModels.Dominates R' R) :
    R' = R := by
  rw [_root_.Desingularization.LogRegularModels.spec, Set.mem_ofPred_eq] at h1
  obtain ⟨p, -, rfl⟩ := h1
  rw [_root_.Desingularization.LogRegularModels.Dominates] at h2
  obtain ⟨hle, hnu⟩ := h2
  refine le_antisymm ?_ hle
  rw [_root_.Desingularization.LogRegularModels.localizationAt, Algebra.adjoin_le_iff]
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hx
  · by_contra hn
    have hb0 : (b : K) ≠ 0 := by
      intro h0
      apply hb
      have : b = 0 := Subtype.ext h0
      rw [this]
      exact p.zero_mem
    have hmem : (b : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      rw [_root_.Desingularization.LogRegularModels.nonUnits]
      refine ⟨b.2, fun hu => ?_⟩
      rw [_root_.Desingularization.LogRegularModels.IsUnitIn] at hu
      exact hn hu.2.2
    have h3 := hnu hmem
    rw [_root_.Desingularization.LogRegularModels.nonUnits] at h3
    apply h3.2
    rw [_root_.Desingularization.LogRegularModels.IsUnitIn]
    refine ⟨hle b.2, hb0, ?_⟩
    rw [_root_.Desingularization.LogRegularModels.localizationAt]
    exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem adjoin_union_eq_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ (R : Set K)) :
    Algebra.adjoin k ((R : Set K) ∪ S) = R := by
  rw [Set.union_eq_self_of_subset_right h, Algebra.adjoin_eq]

variable {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K}

theorem goodSet_self_of_snc (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X D X := by
  obtain ⟨hX, hD, -, hR, -, -⟩ := hS
  refine Desingularization.WeakFactorization.MonomialFans.ModelComposition.goodSet_self hI hX hD (fun R hR' => ?_)
  obtain ⟨C, -⟩ := hR R hR'
  rw [_root_.Desingularization.LogRegularModels.IsLogRegular]
  exact ⟨C⟩

theorem mem_components_iff (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R : Subalgebra k K} (i : Fin m) :
    ξ i ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components X (_root_.Desingularization.LogRegularModels.pullback X D) R ↔ R ≤ ξ i := by
  obtain ⟨hX, hD, -, -, ⟨-, hlist, -⟩, -⟩ := hS
  have hpull : _root_.Desingularization.LogRegularModels.pullback X D (ξ i) = D (ξ i) :=
    hI.pull_self hX hD (hlist i).1
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, h, -⟩
    exact h
  · intro h
    exact ⟨(hlist i).1, h, (isComponent_congr hpull).2 (hlist i).2⟩

theorem exists_index_of_mem_components (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R η : Subalgebra k K} (h : η ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components X (_root_.Desingularization.LogRegularModels.pullback X D) R) :
    ∃ i, ξ i = η := by
  obtain ⟨hX, hD, -, -, ⟨-, -, hall⟩, -⟩ := hS
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components, Set.mem_ofPred_eq] at h
  obtain ⟨hηX, -, hη⟩ := h
  exact hall η hηX ((isComponent_congr (hI.pull_self hX hD hηX)).1 hη)

theorem isComponent_of_index (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) (i : Fin m) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent (_root_.Desingularization.LogRegularModels.pullback X D) (ξ i) := by
  obtain ⟨hX, hD, -, -, ⟨-, hlist, -⟩, -⟩ := hS
  exact (isComponent_congr (hI.pull_self hX hD (hlist i).1)).2 (hlist i).2

theorem exists_monomial_with_orders (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) (hL : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.LocalToricStructure k) (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R : Subalgebra k K} (hR : R ∈ X)
    (T : Fin m → Prop) [DecidablePred T] : ∃ mo ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X D) R, ∀ i, R ≤ ξ i →
      Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) (ξ i) mo = if T i then 1 else 0 := by
  classical
  have hG := goodSet_self_of_snc hI hS
  obtain ⟨hX, hD, -, hRNC, ⟨hinj, hlist, -⟩, -⟩ := id hS
  have hpullR : _root_.Desingularization.LogRegularModels.pullback X D R = D R := hI.pull_self hX hD hR
  have hsnc : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings
      (_root_.Desingularization.LogRegularModels.pullback X D) R := by
    have h0 := hRNC R hR
    rw [_root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings] at h0 ⊢
    rw [hpullR]
    exact h0
  have htop := (hL.snc K X D X hG R hR).1 hsnc
  choose idx hidx using fun η : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components X
      (_root_.Desingularization.LogRegularModels.pullback X D) R => exists_index_of_mem_components hI hS η.2
  obtain ⟨m₁, hm₁, m₂, hm₂, hdiff⟩ :=
    OrderLattices.exists_mono_ord_sub_of_mem_monomialLattice hI hL hG hR
      (fun η => if T (idx η) then (1 : ℤ) else 0) (by rw [htop]; exact AddSubgroup.mem_top _)
  have hm₁' := hm₁
  have hm₂' := hm₂
  rw [_root_.Desingularization.LogRegularModels.monomials] at hm₁' hm₂'
  obtain ⟨-, hm₁0, hm₁π⟩ := hm₁'
  obtain ⟨hm₂R, hm₂0, -⟩ := hm₂'
  have hmoR : m₁ / m₂ ∈ R := by
    refine (hL.div K X D X hG R hR m₂ hm₂ m₁ hm₁).2 ?_
    intro η hη
    have hd := hdiff ⟨η, hη⟩
    have hnn : (0 : ℤ) ≤ if T (idx ⟨η, hη⟩) then 1 else 0 := by split_ifs <;> norm_num
    simp only at hd
    omega
  refine ⟨m₁ / m₂, ?_, ?_⟩
  · rw [_root_.Desingularization.LogRegularModels.monomials]
    refine ⟨hmoR, div_ne_zero hm₁0 hm₂0, ?_⟩
    intro f hf
    have hf' := hm₁π hf
    rw [_root_.Desingularization.LogRegularModels.radical] at hf' ⊢
    obtain ⟨hfR, n, hn⟩ := hf'
    refine ⟨hfR, n, ?_⟩
    rw [_root_.Desingularization.LogRegularModels.spanIn] at hn ⊢
    have hsub : Submodule.span R ({m₁} : Set K) ≤ Submodule.span R {m₁ / m₂} := by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      have key : (⟨m₂, hm₂R⟩ : R) • (m₁ / m₂) = m₁ := by
        rw [Subalgebra.smul_def]
        change m₂ * (m₁ / m₂) = m₁
        field_simp
      have h3 := Submodule.smul_mem (Submodule.span R {m₁ / m₂}) (⟨m₂, hm₂R⟩ : R)
        (Submodule.subset_span (Set.mem_singleton (m₁ / m₂)))
      rw [key] at h3
      exact h3
    exact hsub hn
  · intro i hi
    have hξX := (hlist i).1
    have hpt := Desingularization.SemistableReduction.SchemeModels.RegularParameters.isPoint_of_mem hX hξX
    have hc := isComponent_of_index hI hS i
    have h1 := OrderLattices.mem_mono_of_le hI hG hR hξX hi hm₁
    have h2 := OrderLattices.mem_mono_of_le hI hG hR hξX hi hm₂
    have hmem := (mem_components_iff hI hS i).2 hi
    have hd := hdiff ⟨ξ i, hmem⟩
    have hi' : idx ⟨ξ i, hmem⟩ = i := hinj (hidx ⟨ξ i, hmem⟩)
    simp only [hi'] at hd
    rw [((hL.ordF K _ (ξ i) hpt hc).1 m₁ h1 m₂ h2).2.1]
    exact hd.symm

theorem dualMonomials_subset (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) (hL : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.LocalToricStructure k) (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R : Subalgebra k K} (hR : R ∈ X) :
    _root_.Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R (_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R) ⊆ (R : Set K) := by
  have hG := goodSet_self_of_snc hI hS
  obtain ⟨hX, hD, -, -, ⟨-, hlist, -⟩, -⟩ := id hS
  intro f hf
  rw [_root_.Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials] at hf
  obtain ⟨a, ha, b, hb, rfl, hab⟩ := hf
  have hpm := Desingularization.WeakFactorization.MonomialFans.ModelComposition.monomials_pullback_eq hI hX hD hR
  rw [← hpm] at ha hb
  refine (hL.div K X D X hG R hR b hb a ha).2 ?_
  intro η hη
  obtain ⟨i, rfl⟩ := exists_index_of_mem_components hI hS hη
  have hle : R ≤ ξ i := (mem_components_iff hI hS i).1 hη
  have hv : (Pi.single i 1 : Fin m → ℤ) ∈ _root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R :=
    mem_localCone.2 ⟨i, hle, rfl⟩
  have h3 := hab _ hv
  simp only [sum_single_mul] at h3
  rw [order_congr (hI.pull_self hX hD (hlist i).1)]
  linarith

theorem localCone_eq_of_dominates (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) (hL : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.LocalToricStructure k) (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R R'' R' : Subalgebra k K} (hR : R ∈ X)
    (hc : rationalCone (_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R'') ⊆ rationalCone (_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R))
    (hsp : R' ∈ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k ((R : Set K) ∪ _root_.Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R (_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R''))))
    (hd : _root_.Desingularization.LogRegularModels.Dominates R' R) : _root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R'' = _root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R := by
  classical
  have hG := goodSet_self_of_snc hI hS
  obtain ⟨hX, hD, -, -, ⟨hinj, hlist, -⟩, -⟩ := id hS
  have hsub : _root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R'' ⊆
      _root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R :=
    subset_of_cone_subset (isStandard_localCone ξ R'') (isStandard_localCone ξ R) hc
  refine Finset.Subset.antisymm hsub ?_
  intro v hv
  obtain ⟨i, hi, rfl⟩ := mem_localCone.1 hv
  by_contra hn
  obtain ⟨u, hu, hu0⟩ := exists_monomial_with_orders hI hL hS hR (fun _ => False)
  obtain ⟨mo, hmo, hmo1⟩ := exists_monomial_with_orders hI hL hS hR (fun j => j = i)
  have hpm := Desingularization.WeakFactorization.MonomialFans.ModelComposition.monomials_pullback_eq hI hX hD hR
  have hu' := hu
  have hmo' := hmo
  rw [_root_.Desingularization.LogRegularModels.monomials] at hu' hmo'
  obtain ⟨-, hu00, -⟩ := hu'
  obtain ⟨-, hmo0, -⟩ := hmo'
  have hdual : u / mo ∈ _root_.Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R
      (_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R'') := by
    rw [_root_.Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials]
    refine ⟨u, hpm ▸ hu, mo, hpm ▸ hmo, rfl, ?_⟩
    intro w hw
    obtain ⟨j, -, rfl⟩ := mem_localCone.1 hw
    obtain ⟨j', hj', hjj⟩ := mem_localCone.1 (hsub hw)
    have hjeq : j' = j := single_one_injective hjj
    subst hjeq
    have hji : j' ≠ i := by
      rintro rfl
      exact hn hw
    simp only [sum_single_mul]
    rw [← order_congr (hI.pull_self hX hD (hlist j').1), hu0 j' hj', hmo1 j' hj']
    simp [hji]
  have hA : ∀ x ∈ Algebra.adjoin k ((R : Set K) ∪ _root_.Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R
      (_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R'')), x ∈ R' := by
    rw [_root_.Desingularization.LogRegularModels.spec, Set.mem_ofPred_eq] at hsp
    obtain ⟨p, -, hp⟩ := hsp
    intro x hx
    rw [hp, _root_.Desingularization.LogRegularModels.localizationAt]
    exact Algebra.subset_adjoin (Set.mem_union_left _ hx)
  have h1 : u / mo ∈ R' := hA _ (Algebra.subset_adjoin (Set.mem_union_right _ hdual))
  have hord : ∀ η ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components X
      (_root_.Desingularization.LogRegularModels.pullback X D) R,
      Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord
          (_root_.Desingularization.LogRegularModels.pullback X D) η u = 0 ∧
        0 ≤ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord
          (_root_.Desingularization.LogRegularModels.pullback X D) η mo := by
    intro η hη
    obtain ⟨j, rfl⟩ := exists_index_of_mem_components hI hS hη
    have hj := (mem_components_iff hI hS j).1 hη
    rw [hu0 j hj, hmo1 j hj]
    constructor
    · simp
    · split_ifs <;> norm_num
  have h2 : mo / u ∈ R := by
    refine (hL.div K X D X hG R hR u hu mo hmo).2 ?_
    intro η hη
    have := hord η hη
    omega
  have h3 : u / mo ∉ R := by
    intro h
    have h4 := (hL.div K X D X hG R hR mo hmo u hu).1 h (ξ i) ((mem_components_iff hI hS i).2 hi)
    rw [hu0 i hi, hmo1 i hi] at h4
    simp at h4
  rw [_root_.Desingularization.LogRegularModels.Dominates] at hd
  obtain ⟨hle, hnu⟩ := hd
  have h5 : mo / u ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
    rw [_root_.Desingularization.LogRegularModels.nonUnits]
    refine ⟨h2, fun hunit => ?_⟩
    rw [_root_.Desingularization.LogRegularModels.IsUnitIn] at hunit
    apply h3
    rw [← inv_div]
    exact hunit.2.2
  have h6 := hnu h5
  rw [_root_.Desingularization.LogRegularModels.nonUnits] at h6
  apply h6.2
  rw [_root_.Desingularization.LogRegularModels.IsUnitIn]
  refine ⟨hle h2, div_ne_zero hmo0 hu00, ?_⟩
  rw [inv_div]
  exact h1

end

theorem localization_property_of_infinite_perfect (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.LocalToricStructure k := by
  exact ToricProperties.localToricStructure k
    (LogCharts.LogChartProperties.existsLogChartNearPoint k)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord k)
    (LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial k)
    (LogCharts.LogChartProperties.noFreeParametersOnStratum k)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.radicalOfFaceComplementIsPrime k)
    (LogCharts.LogChartProperties.unitMonomialExponentMemUnitFaceGroup k)
    (LogCharts.LogChartProperties.sncIffMonoidFree k)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logBlowupPointReparametrization k)

end Desingularization.WeakFactorization.MonomialFans.StandardCones

namespace Desingularization.WeakFactorization.ToroidalFans
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization Desingularization.WeakFactorization Desingularization.WeakFactorization.MonomialFans.ModelComposition
universe u

open Desingularization.WeakFactorization.MonomialFans.StandardCones

variable (k : Type u) [Field k]

theorem exists_fan_of_snc [Desingularization.PerfectBaseField k] : FanExists.{u} k := by
  classical
  intro K _ _ X D m ξ hS
  have hI : CoherentIdealProperties k := ChartProperties.idealSheafAxioms k
  have hL := localization_property_of_infinite_perfect k
  have hG := goodSet_self_of_snc hI hS
  have hfin : {σ : Finset (Fin m → ℤ) | ∃ R ∈ X, σ = coneAt ξ R}.Finite := by
    refine Set.Finite.subset (Set.finite_univ.image
      (fun (s : Finset (Fin m)) => s.image (fun i => (Pi.single i 1 : Fin m → ℤ)))) ?_
    rintro σ ⟨R, -, rfl⟩
    exact ⟨_, Set.mem_univ _, (coneAt.eq_1 ξ R).symm⟩
  have hface : ∀ σ ∈ hfin.toFinset, ∀ τ ⊆ σ, τ ∈ hfin.toFinset := by
    intro σ hσ τ hτ
    rw [Set.Finite.mem_toFinset] at hσ ⊢
    obtain ⟨R, hR, rfl⟩ := hσ
    obtain ⟨mo, hmo, hord⟩ := exists_monomial_with_orders hI hL hS hR
      (fun j => (Pi.single j 1 : Fin m → ℤ) ∉ τ)
    obtain ⟨η, hηX, hRη, -, -, hiff⟩ := hL.face K X D X hG R hR mo hmo
    refine ⟨η, hηX, ?_⟩
    ext w
    rw [mem_localCone]
    constructor
    · intro hw
      obtain ⟨j, hj, rfl⟩ := mem_localCone.1 (hτ hw)
      refine ⟨j, (hiff (ξ j) ((mem_components_iff hI hS j).2 hj)).2 ?_, rfl⟩
      rw [hord j hj]
      simp [hw]
    · rintro ⟨j, hj, rfl⟩
      have hRj : R ≤ ξ j := le_trans hRη hj
      have h0 := (hiff (ξ j) ((mem_components_iff hI hS j).2 hRj)).1 hj
      rw [hord j hRj] at h0
      by_contra hn
      simp [hn] at h0
  have hbasis : ∀ σ ∈ hfin.toFinset, ∃ b : Module.Basis (Fin m) ℤ (Fin m → ℤ), ↑σ ⊆ Set.range b := by
    intro σ hσ
    rw [Set.Finite.mem_toFinset] at hσ
    obtain ⟨R, -, rfl⟩ := hσ
    refine ⟨Pi.basisFun ℤ (Fin m), fun v hv => ?_⟩
    obtain ⟨i, -, rfl⟩ := mem_localCone.1 hv
    exact ⟨i, by simp⟩
  have hinter : ∀ σ ∈ hfin.toFinset, ∀ τ ∈ hfin.toFinset,
      rationalCone σ ∩ rationalCone τ = rationalCone (σ ∩ τ) := by
    intro σ hσ τ hτ
    rw [Set.Finite.mem_toFinset] at hσ hτ
    obtain ⟨R, -, rfl⟩ := hσ
    obtain ⟨R', -, rfl⟩ := hτ
    exact cone_inter (isStandard_localCone ξ R) (isStandard_localCone ξ R')
  refine ⟨⟨hfin.toFinset, hface, hbasis, hinter⟩, ?_⟩
  intro σ
  exact Set.Finite.mem_toFinset hfin

theorem toricModel_of_own_fan [Desingularization.PerfectBaseField k] : ToricModelOfOwnFan.{u} k := by
  intro K _ _ X D m ξ Δ₀ hS hF
  have hI : CoherentIdealProperties k := ChartProperties.idealSheafAxioms k
  have hL := localization_property_of_infinite_perfect k
  have hB : SubalgebraSpectrumProperties k := subalgebraSpectrumProperties k
  have hVr : NormalVarietyProperties k := ChartProperties.normalVarietyProperties k
  obtain ⟨hX, -, -, -, -, -⟩ := id hS
  ext R'
  simp only [toricModel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨R, hR, σ, hσ, hc, hsp, hd⟩
    obtain ⟨R'', -, rfl⟩ := (hF σ).1 hσ
    have heq := localCone_eq_of_dominates hI hL hS hR hc hsp hd
    rw [heq, adjoin_union_eq_of_subset (dualMonomials_subset hI hL hS hR)] at hsp
    have hloc := Desingularization.WeakFactorization.MonomialFans.ModelComposition.isLocal_of_mem_variety hB hVr hX hR
    rw [eq_of_mem_spec_of_dominates hloc hsp hd]
    exact hR
  · intro hR
    have hloc := Desingularization.WeakFactorization.MonomialFans.ModelComposition.isLocal_of_mem_variety hB hVr hX hR
    refine ⟨R', hR, coneAt ξ R', (hF _).2 ⟨R', hR, rfl⟩, subset_rfl, ?_, ?_⟩
    · rw [adjoin_union_eq_of_subset (dualMonomials_subset hI hL hS hR)]
      exact Localizations.mem_spec_self hloc
    · rw [_root_.Desingularization.LogRegularModels.Dominates]
      exact ⟨le_rfl, subset_rfl⟩

end Desingularization.WeakFactorization.ToroidalFans
