import Desingularization.WeakFactorization.MonomialFans.ModelComposition.ModelComposition
import Desingularization.WeakFactorization.ToroidalFans.AwayFromComponents
import Desingularization.WeakFactorization.MonomialFans.MonomialElements.MonomialElements
import Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.PointsAndSubspaces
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
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallCrossing
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization Desingularization.WeakFactorization.ToroidalFans Desingularization.WeakFactorization.MonomialFans.ModelComposition

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem over_refl (X : _root_.Desingularization.LogRegularModels.Model k K) : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver X X := by
  intro R hR
  exact ⟨R, hR, le_refl R, subset_refl _⟩

theorem tower_over_base {n : ℕ} (Xs : Fin (n + 1) → _root_.Desingularization.LogRegularModels.Model k K) (Cs : Fin n → _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (h : ∀ i : Fin n, Xs i.succ = _root_.Desingularization.LogRegularModels.normalizedBlowup (Xs i.castSucc) (Cs i)) : ∀ i, Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (Xs i) (Xs 0) := by
  intro i
  induction i using Fin.induction with
  | zero => exact over_refl _
  | succ i ih =>
    rw [h i]
    exact over_trans normalizedBlowup_over ih

theorem isModel_of_zig {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {A B : _root_.Desingularization.LogRegularModels.Model k K} (h : Zigzag Y I A B) (hA : IsModel Y I A) :
    IsModel Y I B := by
  induction h with
  | refl => exact hA
  | tail _ hs _ => exact hs.2.1

private theorem coord_core {R : Subalgebra k K} {πR : Set K} (hπR : πR ⊆ (R : Set K))
    (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hCd : ∀ a, a ∈ Cd.Q ↔ ∀ i, 0 ≤ a i)
    (i : Fin Cd.r) :
    ((Cd.e i : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R ∧
      πR ⊆ _root_.Desingularization.LogRegularModels.radical R {((Cd.e i : Kˣ) : K)} := by
  classical
  have hprod : ∀ a, a ∈ Cd.Q → a ≠ 0 →
      ((∏ j, Cd.e j ^ a j : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
    intro a ha ha0
    rw [Cd.maxl]
    exact Submodule.subset_span (Or.inl ⟨a, ha, ha0, rfl⟩)
  obtain ⟨v, hv⟩ : ∃ v : Fin Cd.r → ℤ, v = Pi.single i 1 := ⟨_, rfl⟩
  have hvQ : v ∈ Cd.Q := by
    rw [hCd]
    intro j
    by_cases hj : j = i
    · subst hj; simp [hv]
    · simp [hv, hj]
  have hv0 : v ≠ 0 := by
    intro h
    have := congrFun h i
    simp [hv] at this
  have hkey : (∏ j, Cd.e j ^ v j : Kˣ) = Cd.e i := by
    rw [Fintype.prod_eq_single i (fun j hj => by simp [hv, hj])]
    simp [hv]
  have hnon : ((Cd.e i : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
    have := hprod v hvQ hv0
    rwa [hkey] at this
  refine ⟨hnon, ?_⟩
  obtain ⟨a₀, ha₀, hgen, hrad⟩ := Cd.bdry
  have ha₀nn := (hCd a₀).1 ha₀
  obtain ⟨n, hn⟩ := hgen v hvQ
  have hai : 1 ≤ a₀ i := by
    have h1 := (hCd _).1 hn i
    rw [Pi.sub_apply, Pi.smul_apply, hv, Pi.single_eq_same, nsmul_eq_mul] at h1
    by_contra hlt
    have h0 : a₀ i = 0 := by have := ha₀nn i; omega
    rw [h0, mul_zero] at h1
    omega
  obtain ⟨b, hb⟩ : ∃ b : Fin Cd.r → ℤ, b = a₀ - v := ⟨_, rfl⟩
  have hbQ : b ∈ Cd.Q := by
    rw [hCd]
    intro j
    by_cases hj : j = i
    · subst hj; simp [hb, hv]; omega
    · simp [hb, hv, hj]; exact ha₀nn j
  have hbR : ((∏ j, Cd.e j ^ b j : Kˣ) : K) ∈ R := by
    by_cases hb0 : b = 0
    · rw [hb0]
      simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one]
      exact R.one_mem
    · exact (hprod b hbQ hb0).1
  have hsplit : (∏ j, Cd.e j ^ a₀ j : Kˣ) = Cd.e i * ∏ j, Cd.e j ^ b j := by
    rw [← hkey, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [← zpow_add, hb, Pi.sub_apply]
    congr 1
    ring
  intro f hf
  have hfR : f ∈ R := hπR hf
  have hf' : f ∈ _root_.Desingularization.LogRegularModels.radical R πR :=
    ⟨hfR, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad] at hf'
  obtain ⟨-, m, hm⟩ := hf'
  refine ⟨hfR, m, ?_⟩
  have hsing : ({((∏ j, Cd.e j ^ a₀ j : Kˣ) : K)} : Set K) ⊆
      ↑(Submodule.span R ({((Cd.e i : Kˣ) : K)} : Set K)) := by
    rintro _ rfl
    rw [hsplit, Units.val_mul]
    exact Submodule.mem_span_singleton.mpr ⟨⟨_, hbR⟩, by simp [Subalgebra.smul_def, mul_comm]⟩
  exact (Submodule.span_le.mpr hsing) hm

theorem log_coordinate_monomial (F : Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.BirationalAlgebraFacts k) {V : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety V) (hπ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal V π)
    {R : Subalgebra k K} (hR : R ∈ V) (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)) (hCd : ∀ a, a ∈ Cd.Q ↔ ∀ i, 0 ≤ a i)
    (i : Fin Cd.r) : ((Cd.e i : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.monomials π R ∧ ((Cd.e i : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  have hop := Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.isOpenSubspace_self F.normal_variety hV
  have hπR : π R ⊆ (R : Set K) := (F.coherent_ideals.at_pt hop hπ hR).1
  obtain ⟨h1, h2⟩ := coord_core hπR Cd hCd i
  exact ⟨⟨h1.1, (Cd.e i).ne_zero, h2⟩, h1⟩

theorem one_mem_of_coordinateCentre (F : Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.BirationalAlgebraFacts k) {V : _root_.Desingularization.LogRegularModels.Model k K} {π C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety V)
    (hπ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal V π) (hC : CoordinateCenter k V π C) {R : Subalgebra k K} (hR : R ∈ V) (h1 : (1 : K) ∈ π R) :
    (1 : K) ∈ C R := by
  have hop := Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.isOpenSubspace_self F.normal_variety hV
  have hπR : π R ⊆ (R : Set K) := (F.coherent_ideals.at_pt hop hπ hR).1
  rcases (hC.2 R hR).2 with h | ⟨Cd, hCd, S, hS, -⟩
  · exact h
  · exfalso
    have hc := Finset.card_le_univ S
    rw [Fintype.card_fin] at hc
    have hpos : 0 < Cd.r := by omega
    obtain ⟨hnon, hrad⟩ := coord_core hπR Cd hCd ⟨0, hpos⟩
    obtain ⟨-, n, hn⟩ := hrad h1
    rw [one_pow] at hn
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hn
    apply hnon.2
    refine ⟨hnon.1, (Cd.e ⟨0, hpos⟩).ne_zero, ?_⟩
    have hmul : (a : K) * ((Cd.e ⟨0, hpos⟩ : Kˣ) : K) = 1 := by
      simpa [Subalgebra.smul_def] using ha
    rw [inv_eq_of_mul_eq_one_left hmul]
    exact a.2

theorem isMonomialIdeal_of_coordinateCentre (F : Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.BirationalAlgebraFacts k) {V : _root_.Desingularization.LogRegularModels.Model k K} {π C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety V)
    (hπ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal V π) (hC : CoordinateCenter k V π C) {R : Subalgebra k K} (hR : R ∈ V) : _root_.Desingularization.LogRegularModels.IsMonomialIdeal π C R := by
  have hop := Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.isOpenSubspace_self F.normal_variety hV
  have hπR : π R ⊆ (R : Set K) := (F.coherent_ideals.at_pt hop hπ hR).1
  obtain ⟨hCsub, hCspan, -⟩ := F.coherent_ideals.at_pt hop hC.1 hR
  have hsup : _root_.Desingularization.LogRegularModels.spanIn R
      (C R ∩ _root_.Desingularization.LogRegularModels.monomials π R) ⊆ C R := by
    intro x hx
    rw [← hCspan]
    exact Submodule.span_mono Set.inter_subset_left hx
  refine Set.Subset.antisymm ?_ hsup
  rcases (hC.2 R hR).2 with h1 | ⟨Cd, hCd, S, -, hCS⟩
  · intro x hx
    have hxR : x ∈ R := hCsub hx
    have h1m : (1 : K) ∈ C R ∩ _root_.Desingularization.LogRegularModels.monomials π R :=
      ⟨h1, Desingularization.WeakFactorization.MonomialFans.MonomialElements.one_mem_monomials hπR⟩
    have hs := Submodule.smul_mem (Submodule.span R (C R ∩ _root_.Desingularization.LogRegularModels.monomials π R))
      (⟨x, hxR⟩ : R) (Submodule.subset_span h1m)
    have hs' : x ∈ Submodule.span R (C R ∩ _root_.Desingularization.LogRegularModels.monomials π R) := by
      simpa [Subalgebra.smul_def] using hs
    exact hs'
  · have hsub : (fun i => ((Cd.e i : Kˣ) : K)) '' (S : Set (Fin Cd.r)) ⊆
        C R ∩ _root_.Desingularization.LogRegularModels.monomials π R := by
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨?_, (log_coordinate_monomial F hV hπ hR Cd hCd i).1⟩
      rw [hCS]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    intro x hx
    rw [hCS] at hx
    exact Submodule.span_mono hsub hx

end

variable (k : Type u) [Field k]

theorem wall_side [Desingularization.PerfectBaseField k] (K : Type u) [Field K] [Algebra k K] (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (W : _root_.Desingularization.LogRegularModels.Model k K)
    (D J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) (hD : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W D)
    (hG : ∀ R ∈ W, _root_.Desingularization.LogRegularModels.IsLogRegular D R) (hWM : IsModel Y I W) (hWD : ∀ R ∈ W, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I R → (1 : K) ∈ D R)
    (hBT : BarycentricTowerExists.{u} k) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J) (hJo : ∀ R ∈ W, (1 : K) ∈ D R → (1 : K) ∈ J R)
    (hreg : IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup W J)) (hsnc : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback W D) R)
    (htor : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J, ∀ R ∈ W, _root_.Desingularization.LogRegularModels.Dominates R' R → ToricChartOver k D R R') :
    ∃ (M B : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (m : ℕ) (ξ : Fin m → Subalgebra k K), _root_.Desingularization.LogRegularModels.IsCoherentIdeal W M ∧ (∀ R ∈ W, _root_.Desingularization.LogRegularModels.IsMonomialIdeal D M R) ∧
      Zigzag Y I (_root_.Desingularization.LogRegularModels.normalizedBlowup W M) (_root_.Desingularization.LogRegularModels.normalizedBlowup W J) ∧ SncSimplicial (_root_.Desingularization.LogRegularModels.normalizedBlowup W M) B ξ ∧ IsModel Y I (_root_.Desingularization.LogRegularModels.normalizedBlowup W M) ∧
      (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W M, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I R → (1 : K) ∈ B R) ∧
      (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W M, B R = _root_.Desingularization.LogRegularModels.pullback W D R) ∧
      (∀ R, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R → (∃ R₀ ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W M, _root_.Desingularization.LogRegularModels.Dominates R R₀) → _root_.Desingularization.LogRegularModels.pullback (_root_.Desingularization.LogRegularModels.normalizedBlowup W M) B R = _root_.Desingularization.LogRegularModels.pullback W D R) := by
  classical
  have F := Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.birational_algebra_facts k
  have ssp := F.subalgebra_spectrum
  have nvp := F.normal_variety
  have cip := F.coherent_ideals
  obtain ⟨M₀, hM₀c, hM₀m, hM₀eq⟩ := monomial_at_points k K W D J hW hD hG hJ hJo hreg htor
  obtain ⟨hX1n, hD'c, hD'lr⟩ := monomial_good k K W D M₀ hW hD hG hM₀c hM₀m
  rw [hM₀eq] at hX1n hD'c hD'lr
  obtain ⟨n, Xs, Cs, hXs0, hstep, hall, m, ξ, hsncS⟩ :=
    hBT K (_root_.Desingularization.LogRegularModels.normalizedBlowup W J)
      (_root_.Desingularization.LogRegularModels.pullback W D) hX1n hD'c hreg hsnc
  have hsucc : ∀ i : Fin n, Xs i.succ =
      _root_.Desingularization.LogRegularModels.normalizedBlowup (Xs i.castSucc) (Cs i) :=
    fun i => (hstep i).2.2
  have hover : ∀ i, Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (Xs i)
      (_root_.Desingularization.LogRegularModels.normalizedBlowup W J) := by
    intro i
    rw [← hXs0]
    exact tower_over_base Xs Cs hsucc i
  obtain ⟨M₁, hM₁c, hM₁m, hM₁eq⟩ :=
    tower_composition k K (_root_.Desingularization.LogRegularModels.normalizedBlowup W J)
      (_root_.Desingularization.LogRegularModels.pullback W D) n Xs Cs hX1n hD'c hD'lr hXs0
      (fun i => ⟨(hstep i).2.1.1,
        fun R hR => isMonomialIdeal_of_coordinateCentre F (hall i.castSucc).1 (hall i.castSucc).2.1 (hstep i).1 hR,
        (hstep i).2.2⟩)
  obtain ⟨M, hMc, hMm, hMeq⟩ :=
    tower_composition k K W D 2
      ![W, _root_.Desingularization.LogRegularModels.normalizedBlowup W M₀,
        _root_.Desingularization.LogRegularModels.normalizedBlowup
          (_root_.Desingularization.LogRegularModels.normalizedBlowup W M₀) M₁]
      ![M₀, M₁] hW hD hG rfl (by
        intro i
        fin_cases i
        · show _root_.Desingularization.LogRegularModels.IsCoherentIdeal W M₀ ∧
            (∀ R ∈ W, _root_.Desingularization.LogRegularModels.IsMonomialIdeal
              (_root_.Desingularization.LogRegularModels.pullback W D) M₀ R) ∧
            _root_.Desingularization.LogRegularModels.normalizedBlowup W M₀ =
              _root_.Desingularization.LogRegularModels.normalizedBlowup W M₀
          refine ⟨hM₀c, fun R hR => ?_, rfl⟩
          show M₀ R = _root_.Desingularization.LogRegularModels.spanIn R
            (M₀ R ∩ _root_.Desingularization.LogRegularModels.monomials
              (_root_.Desingularization.LogRegularModels.pullback W D) R)
          rw [monomials_pullback_eq cip hW hD hR]
          exact hM₀m R hR
        · show _root_.Desingularization.LogRegularModels.IsCoherentIdeal
              (_root_.Desingularization.LogRegularModels.normalizedBlowup W M₀) M₁ ∧
            (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W M₀,
              _root_.Desingularization.LogRegularModels.IsMonomialIdeal
                (_root_.Desingularization.LogRegularModels.pullback W D) M₁ R) ∧
            _root_.Desingularization.LogRegularModels.normalizedBlowup
                (_root_.Desingularization.LogRegularModels.normalizedBlowup W M₀) M₁ =
              _root_.Desingularization.LogRegularModels.normalizedBlowup
                (_root_.Desingularization.LogRegularModels.normalizedBlowup W M₀) M₁
          rw [hM₀eq]
          exact ⟨hM₁c, hM₁m, rfl⟩)
  have hMeq' : _root_.Desingularization.LogRegularModels.normalizedBlowup
      (_root_.Desingularization.LogRegularModels.normalizedBlowup W M₀) M₁ =
      _root_.Desingularization.LogRegularModels.normalizedBlowup W M := hMeq
  have hlast : Xs (Fin.last n) = _root_.Desingularization.LogRegularModels.normalizedBlowup W M := by
    rw [hM₁eq, ← hM₀eq]
    exact hMeq'
  have hLWY : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver W Y := by
    obtain ⟨J0, -, -, rfl⟩ := hWM
    exact normalizedBlowup_over
  have hModel1 : IsModel Y I (_root_.Desingularization.LogRegularModels.normalizedBlowup W J) :=
    model_composition k K Y I W J hY hI hWM hJ (fun R hR h1 => hJo R hR (hWD R hR h1))
  have hone1 : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J,
      (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I R →
        (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback W D R :=
    fun R hR h => one_mem_pullback_transfer ssp nvp cip hY hI hLWY normalizedBlowup_over hX1n hWD R hR h
  have hzz : Zigzag Y I (Xs (Fin.last n)) (Xs 0) :=
    tower_zigzag_of_model_composition k (model_composition k) K Y I
      (_root_.Desingularization.LogRegularModels.pullback W D) n Xs Cs hY hI
      (by rw [hXs0]; exact hModel1) (fun i => ⟨(hall i).1, (hall i).2.2.1⟩)
      (by rw [hXs0]; exact hone1)
      (fun i => ⟨(hstep i).2.1, fun R hR h1 => by
        rw [hXs0] at h1
        exact one_mem_of_coordinateCentre F (hall i.castSucc).1 (hall i.castSucc).2.1 (hstep i).1 hR h1,
        (hstep i).2.2⟩)
  rw [hlast, hXs0] at hzz
  refine ⟨M, _root_.Desingularization.LogRegularModels.pullback
      (_root_.Desingularization.LogRegularModels.normalizedBlowup W J)
      (_root_.Desingularization.LogRegularModels.pullback W D), m, ξ, hMc, hMm, hzz, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hlast]
    exact hsncS
  · exact isModel_of_zig hzz.symm hModel1
  · intro R hR h1
    rw [← hlast] at hR
    exact one_mem_pullback_transfer ssp nvp cip hY hI (over_trans normalizedBlowup_over hLWY)
      (hover _) (hall _).1 hone1 R hR h1
  · intro R hR
    rw [← hlast] at hR
    have hloc := isLocal_of_mem_variety ssp nvp (hall _).1 hR
    obtain ⟨R', hR', hdom⟩ := hover _ R hR
    exact cip.pull_pull hW hX1n normalizedBlowup_over hloc ⟨R', hR', hdom⟩
  · rintro R hloc ⟨R₀, hR₀, hdom⟩
    rw [← hlast] at hR₀ ⊢
    obtain ⟨R', hR', hdom'⟩ := hover _ R₀ hR₀
    rw [cip.pull_pull hX1n (hall _).1 (hover _) hloc ⟨R₀, hR₀, hdom⟩]
    exact cip.pull_pull hW hX1n normalizedBlowup_over hloc ⟨R', hR', dominates_trans hdom hdom'⟩

end Desingularization.WeakFactorization.WallCrossing
