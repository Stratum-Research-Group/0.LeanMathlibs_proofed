import Desingularization.WeakFactorization.BarycentricBlowups.AdmissibleStages
import Desingularization.WeakFactorization.BarycentricBlowups.LaurentMonomials
import Desingularization.WeakFactorization.CoordinateIdeals.HomogeneousInVariables
import Desingularization.WeakFactorization.CoordinateIdeals.KillingVariables
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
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
namespace Desingularization.WeakFactorization.BarycentricBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs

universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k) {K : Type u} [Field K] [Algebra k K]
include F

private theorem stage_coherent_regular {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {V : _root_.Desingularization.LogRegularModels.Model k K}
    (hSt : IsAdmissibleStage X π₀ V) :
    _root_.Desingularization.LogRegularModels.IsCoherentIdeal V (_root_.Desingularization.LogRegularModels.pullback X π₀) ∧ Desingularization.WeakFactorization.IsRegularSpace V := by
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.isIdeal_pull F.coherent_ideals hSt.good_set, ?_⟩
  intro R hR
  have hP := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.isPoint_of_isNormalVariety hSt.good_set.2.2.1 hR
  have : IsLocalRing R := F.subalgebra_spectrum.loc_iff.1 (F.subalgebra_spectrum.pt hP).1
  exact (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.isRegularLocalRing_and_exists_params_of_snc
    F.subalgebra_spectrum F.dimension_formula _ R hP (hSt.snc R hR)).1

private theorem badStrata_finite' {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {V : _root_.Desingularization.LogRegularModels.Model k K}
    (hSt : IsAdmissibleStage X π₀ V) : (badStrata X π₀ V).Finite :=
  (F.local_toric_structure.strata K X π₀ V hSt.good_set).subset (fun _ hη => ⟨hη.1, hη.2.1⟩)

private theorem exists_max_bad {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {V : _root_.Desingularization.LogRegularModels.Model k K}
    (hSt : IsAdmissibleStage X π₀ V) (hne : (badStrata X π₀ V).Nonempty) :
    ∃ η ∈ badStrata X π₀ V, ∀ R ∈ V, (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R ∩ originalComponents X π₀).ncard ≤
      (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η).ncard := by
  obtain ⟨η, hηB, hmax⟩ := Set.exists_max_image (badStrata X π₀ V)
    (fun η => (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η).ncard)
    (badStrata_finite' F hSt) hne
  refine ⟨η, hηB, fun R hR => ?_⟩
  by_cases h2 : 2 ≤ (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R ∩ originalComponents X π₀).ncard
  · obtain ⟨Cd, hCd⟩ := hSt.snc R hR
    obtain ⟨Z, hZV, -, hZs, hZc, -⟩ := face_at_point F hSt.good_set hR Cd hCd _ Set.inter_subset_left
    have hZB : Z ∈ badStrata X π₀ V := ⟨hZV, hZs, hZc ▸ Set.inter_subset_right, hZc ▸ h2⟩
    have := hmax Z hZB
    rw [hZc] at this
    exact this
  · exact le_trans (by omega) hηB.2.2.2

private theorem coneAt_le_iff {m : ℕ} {ξ : Fin m → Subalgebra k K} {R R' : Subalgebra k K}
    (h : Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R = Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R') (i : Fin m) :
    R ≤ ξ i ↔ R' ≤ ξ i := by
  classical
  have key : ∀ S : Subalgebra k K, (Pi.single i 1 : Fin m → ℤ) ∈ Desingularization.WeakFactorization.ToroidalFans.coneAt ξ S ↔ S ≤ ξ i := by
    intro S
    unfold Desingularization.WeakFactorization.ToroidalFans.coneAt
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, hji⟩
      have hj' : j = i := by
        by_contra hne
        have := congrFun hji j
        simp [hne] at this
      exact hj' ▸ hj
    · intro hS
      exact ⟨i, hS, rfl⟩
  rw [← key R, ← key R', h]

theorem tower_of_bad_ncard (hNS : CreatedStrataBlowup k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (n : ℕ) :
    ∀ V, IsAdmissibleStage X π₀ V → (badStrata X π₀ V).ncard = n →
    ∃ (m : ℕ) (Vs : Fin (m + 1) → _root_.Desingularization.LogRegularModels.Model k K) (Cs : Fin m → _root_.Desingularization.LogRegularModels.IdealSheaf k K), Vs 0 = V ∧
      (∀ i : Fin m, Desingularization.WeakFactorization.ToroidalFans.CoordinateCenter k (Vs i.castSucc) (_root_.Desingularization.LogRegularModels.pullback X π₀) (Cs i) ∧
        Desingularization.WeakFactorization.IsRegularCenter (Vs i.castSucc) (Cs i) ∧ Vs i.succ = _root_.Desingularization.LogRegularModels.normalizedBlowup (Vs i.castSucc) (Cs i)) ∧
      (∀ i, IsAdmissibleStage X π₀ (Vs i)) ∧ badStrata X π₀ (Vs (Fin.last m)) = ∅ := by
  refine Nat.strong_induction_on n ?_
  intro n ih V hSt hn
  by_cases hne : (badStrata X π₀ V).Nonempty
  · obtain ⟨η, hηB, hmax⟩ := exists_max_bad F hSt hne
    obtain ⟨hC, hReg, hSt', hsub⟩ := exists_step F hNS hSt hηB hmax
    have hfin := badStrata_finite' F hSt
    have hlt : (badStrata X π₀ (_root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η))).ncard < n := by
      rw [← hn]
      calc _ ≤ (badStrata X π₀ V \ {η}).ncard := Set.ncard_le_ncard hsub (hfin.sdiff)
        _ < (badStrata X π₀ V).ncard := Set.ncard_sdiff_singleton_lt_of_mem hηB hfin
    obtain ⟨m, Vs, Cs, h0, hsteps, hall, hlast⟩ := ih _ hlt _ hSt' rfl
    refine ⟨m + 1, Fin.cons V Vs, Fin.cons (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η) Cs, rfl, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, h0]
        exact ⟨hC, hReg, trivial⟩
      · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
        exact hsteps j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using hSt
      · simpa only [Fin.cons_succ] using hall j
    · rw [← Fin.succ_last, Fin.cons_succ]
      exact hlast
  · have hB : badStrata X π₀ V = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    exact ⟨0, fun _ => V, Fin.elim0, rfl, fun i => Fin.elim0 i, fun _ => hSt, hB⟩

theorem sncSimplicial_of_bad_empty {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {V : _root_.Desingularization.LogRegularModels.Model k K} (hSt : IsAdmissibleStage X π₀ V) (hB : badStrata X π₀ V = ∅) :
    ∃ (m : ℕ) (ξ : Fin m → Subalgebra k K), Desingularization.WeakFactorization.ToroidalFans.SncSimplicial V (_root_.Desingularization.LogRegularModels.pullback X π₀) ξ := by
  classical
  have hG := hSt.good_set
  have hLT := F.local_toric_structure
  have hSfin : {η | η ∈ V ∧ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent (_root_.Desingularization.LogRegularModels.pullback X π₀) η}.Finite :=
    (hLT.strata K X π₀ V hG).subset (fun _ hη => ⟨hη.1, hη.2.1⟩)
  let ξ : Fin hSfin.toFinset.card → Subalgebra k K := fun i => (hSfin.toFinset.equivFin.symm i).1
  have hmemξ : ∀ i, ξ i ∈ V ∧ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent (_root_.Desingularization.LogRegularModels.pullback X π₀) (ξ i) := by
    intro i
    have := (hSfin.toFinset.equivFin.symm i).2
    rw [Set.Finite.mem_toFinset] at this
    exact this
  have hsurj : ∀ η ∈ V, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent (_root_.Desingularization.LogRegularModels.pullback X π₀) η → ∃ i, ξ i = η := by
    intro η hη hc
    have hmem : η ∈ hSfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨hη, hc⟩
    exact ⟨hSfin.toFinset.equivFin ⟨η, hmem⟩, by simp [ξ]⟩
  obtain ⟨hcoh, hreg⟩ := stage_coherent_regular F hSt
  refine ⟨_, ξ, hG.2.2.1, hcoh, hreg, hSt.snc, ⟨?_, hmemξ, hsurj⟩, ?_⟩
  · intro i j hij
    exact hSfin.toFinset.equivFin.symm.injective (Subtype.ext hij)
  · intro R hR R' hR' hs hs' hcone
    have hiff := coneAt_le_iff F hcone
    have hcomp : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R =
        Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R' := by
      ext ζ
      constructor
      · rintro ⟨hζV, hRζ, hζc⟩
        obtain ⟨i, rfl⟩ := hsurj _ hζV hζc
        exact ⟨hζV, (hiff i).1 hRζ, hζc⟩
      · rintro ⟨hζV, hRζ, hζc⟩
        obtain ⟨i, rfl⟩ := hsurj _ hζV hζc
        exact ⟨hζV, (hiff i).2 hRζ, hζc⟩
    by_cases hno : ∃ ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R, ζ ∉ originalComponents X π₀
    · exact hSt.invariant R hR R' hR' hs hs' hcomp hno
    · push Not at hno
      have hlt : (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R).ncard < 2 := by
        by_contra h2
        push Not at h2
        have hRB : R ∈ badStrata X π₀ V := ⟨hR, hs, hno, h2⟩
        rw [hB] at hRB
        exact hRB
      have hfinR := hLT.fin K X π₀ V hG R hR
      have h01 : (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R).ncard = 0 ∨
          (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R).ncard = 1 := by omega
      rcases h01 with h0 | h1
      · have he : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R = ∅ :=
          (Set.ncard_eq_zero hfinR).1 h0
        rw [stratum_eq_top_of_components_empty F hG hR hs he, stratum_eq_top_of_components_empty F hG hR' hs' (hcomp ▸ he)]
      · obtain ⟨ζ, hζ⟩ := Set.ncard_eq_one.1 h1
        have hζmem : ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R := by
          rw [hζ]; exact Set.mem_singleton ζ
        obtain ⟨hζV, hRζ, hζc⟩ := hζmem
        have hζζ := components_of_component F hG hSt.snc hζV hζc
        have hR'ζ : R' ≤ ζ := by
          have : ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R' := by
            rw [← hcomp, hζ]; exact Set.mem_singleton ζ
          exact this.2.1
        have e1 : R = ζ := hLT.uniq K X π₀ V hG R hR R hR ζ hζV le_rfl hRζ hs hζc.1 (by rw [hζ, hζζ])
        have e2 : R' = ζ := hLT.uniq K X π₀ V hG R' hR' R' hR' ζ hζV le_rfl hR'ζ hs' hζc.1 (by rw [← hcomp, hζ, hζζ])
        rw [e1, e2]

end

theorem barycentricTowerExists_of_createdStrataBlowup (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hNS : CreatedStrataBlowup k) : Desingularization.WeakFactorization.ToroidalFans.BarycentricTowerExists k := by
  have F := Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.birational_algebra_facts k
  intro K _ _ X D hXn hD hreg hsnc
  have hpb : ∀ R ∈ X, _root_.Desingularization.LogRegularModels.pullback X D R = D R :=
    fun R hR => F.coherent_ideals.pull_self hXn hD hR
  have hSt : IsAdmissibleStage X D X := by
    refine ⟨⟨hXn, hD, hXn, fun R hR => ⟨R, hR, le_rfl, subset_rfl⟩, fun R hR => ?_⟩, fun R hR => ?_, fun ξ hξ => hξ.1, ?_⟩
    · obtain ⟨C, -⟩ := hsnc R hR
      unfold _root_.Desingularization.LogRegularModels.IsLogRegular
      rw [hpb R hR]
      exact ⟨C⟩
    · unfold _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings
      rw [hpb R hR]
      exact hsnc R hR
    · rintro ρ - ρ' - - - - ⟨ζ, hζ, hζo⟩
      exact (hζo ⟨hζ.1, hζ.2.2⟩).elim
  obtain ⟨m, Vs, Cs, h0, hsteps, hall, hlast⟩ := tower_of_bad_ncard F hNS (badStrata X D X).ncard X hSt rfl
  refine ⟨m, Vs, Cs, h0, hsteps, fun i => ?_, sncSimplicial_of_bad_empty F (hall _) hlast⟩
  obtain ⟨hcoh, hreg'⟩ := stage_coherent_regular F (hall i)
  exact ⟨(hall i).good_set.2.2.1, hcoh, hreg', (hall i).snc⟩

end Desingularization.WeakFactorization.BarycentricBlowups
