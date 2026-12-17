import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.DimensionFormula.ExponentSubmonoid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.SaturationOfAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.MonomialTerm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesDeformation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents
universe u

theorem monomialTerm_mul_prod_pow {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ} (e : Fin r → Kˣ) (S' : Finset (k × (Fin r → ℤ))) (nn : k × (Fin r → ℤ) → ℕ)
    (p : k × (Fin r → ℤ)) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (p.1 * ∏ s ∈ S', s.1 ^ nn s, p.2 + ∑ s ∈ S', nn s • s.2) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e p * ∏ s ∈ S', Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e s ^ nn s := by
  classical
  induction S' using Finset.induction_on generalizing p with
  | empty => simp
  | insert a S' ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have h := ih (p.1 * a.1 ^ nn a, p.2 + nn a • a.2)
    dsimp only at h
    rw [show p.1 * (a.1 ^ nn a * ∏ s ∈ S', s.1 ^ nn s) = p.1 * a.1 ^ nn a * ∏ s ∈ S', s.1 ^ nn s by ring,
      show p.2 + (nn a • a.2 + ∑ s ∈ S', nn s • s.2) = p.2 + nn a • a.2 + ∑ s ∈ S', nn s • s.2 by abel, h]
    have h2 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (p.1 * a.1 ^ nn a, p.2 + nn a • a.2) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e p * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e a ^ nn a := by
      rw [← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_pow e a (nn a)]
      exact Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul e p (a.1 ^ nn a, nn a • a.2)
    rw [h2]; ring

theorem exists_isLogChart_span_const_of_radical_eq {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
    (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hGC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint vk) {π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K} {R : Subalgebra vk.integer K} (hRpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint R)
    (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (π R)) {ϖ : k} (hϖ1 : vk ϖ < 1) (hrad : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R (π R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {algebraMap k K ϖ}) :
    ∃ A : Subalgebra vk.integer K, R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ∧ ∃ a₀ : k × (Fin C.r → ℤ),
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart (fun R'' => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R'' {algebraMap k K ϖ}) A C.e C.monoid C.y C.W a₀ := by
  have hrad0 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R (π R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R ((fun R'' => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R'' {algebraMap k K ϖ}) R) :=
    hrad.trans (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.radical_span R {algebraMap k K ϖ}).symm
  obtain ⟨A₀, hA₀, hRA₀⟩ := hRpt
  have hGen : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsGeneratedOn A₀ (fun R'' => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R'' {algebraMap k K ϖ}) {algebraMap k K ϖ} :=
    ⟨Set.singleton_subset_iff.2 (A₀.algebraMap_mem (⟨ϖ, hϖ1.le⟩ : vk.integer)), fun _ _ => rfl⟩
  obtain ⟨s, hsA, hsU, a₀', hLC⟩ := hGC K _ A₀ R hA₀ hRA₀ ⟨{algebraMap k K ϖ}, Set.finite_singleton _, hGen⟩
    (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.logCoordOfRadicalEq C hrad0)
  have hA := hB.away_chart hA₀ hsA hsU.2.1
  have hRA : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A₀ s) := by rw [hA.2]; exact ⟨hRA₀, hsU⟩
  exact ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A₀ s, hRA, a₀', hLC⟩

theorem logBlowupChartPointTaylorReparam (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties vk)
    (hGC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint vk) (hCG : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PointsOfLogChartGood vk) (hCS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartBaseChange vk) (hLogChartTaylorExistsUnique : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartTaylorExistsUnique vk) (hPowerSeriesExtensionProperties : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesExtensionProperties vk)
    (hCut : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.SaturationAdjoinIsPolytopeMonoid vk) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogBlowupChartPointTaylorReparam vk := by
  classical
  intro K _ _ π R S hRpt hSpt hπR hπRS hπSR C q n hq hS
  obtain ⟨ϖ, hϖ0, hϖ1, hrad⟩ := C.bdry
  have hgR : algebraMap k K ϖ ∈ R := R.algebraMap_mem (⟨ϖ, hϖ1.le⟩ : vk.integer)
  have hg0 : algebraMap k K ϖ ≠ 0 := (map_ne_zero _).2 hϖ0
  let π₀ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K := fun R'' => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R'' {algebraMap k K ϖ}
  have hrad0 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R (π R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R (π₀ R) := hrad.trans (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.radical_span R {algebraMap k K ϖ}).symm
  obtain ⟨A, hRA, a₀', hLC⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.exists_isLogChart_span_const_of_radical_eq hB hGC hRpt C hϖ1 hrad
  have hAR : A ≤ R := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.le_of_mem_spec hB hRA
  have hLCc := hLC
  obtain ⟨hAch, -, ⟨hPA, -⟩, -, ha₀Q, -, ha₀pow, hradA⟩ := hLCc
  have hterm_A : ∀ q' ∈ C.monoid, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e q' ∈ A := fun q' hq' =>
    hPA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨q', hq', rfl⟩)))
  have hm'R : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e a₀' ∈ R := hAR (hterm_A a₀' ha₀Q)
  have hradR : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R (π R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e a₀'} := hrad0.trans (hradA R hRA)
  set D := Algebra.adjoin vk.integer ((R : Set K) ∪
    (fun i => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e ((q i).1 / (q 0).1, (q i).2 - (q 0).2)) '' Set.Iic n) with hD
  have hRD : R ≤ D := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hDS : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization D ≤ S := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.le_of_mem_spec hB hS
  have hRS : R ≤ S := hRD.trans ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.le_normalization _).trans hDS)
  by_cases hhor : (algebraMap k K ϖ)⁻¹ ∈ S
  · have hSA : S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (A) := by
      refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.mem_spec_of_le_normalization hB hAch hS (hAR.trans (hRD.trans (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.le_normalization _))) fun R' hR'A hdom => ?_
      have hAR' : A ≤ R' := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.le_of_mem_spec hB hR'A
      have hRR' : R ≤ R' := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.le_of_dominates_of_mem_spec hB hRA hAR' hRS hdom
      have hgU : (algebraMap k K ϖ)⁻¹ ∈ R' := by
        by_contra hnu
        have hgN : algebraMap k K ϖ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R' := ⟨hRR' hgR, fun hu => hnu hu.2.2⟩
        exact (hdom.2 hgN).2 ⟨hRS hgR, hg0, hhor⟩
      have h1 : (1 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R' {Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e a₀'} := by
        rw [← hradA R' hR'A]
        refine ⟨R'.one_mem, 1, ?_⟩
        rw [pow_one]
        have : (algebraMap k K ϖ)⁻¹ * algebraMap k K ϖ = 1 := inv_mul_cancel₀ hg0
        rw [← this]
        exact Submodule.smul_mem _ (⟨_, hgU⟩ : R') (Submodule.subset_span (Submodule.subset_span rfl))
      obtain ⟨-, N, hN⟩ := h1
      rw [one_pow] at hN
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hN
      have hb' : (b : K) * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e a₀' = 1 := hb
      have ha0inv : (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e a₀')⁻¹ ∈ R' := by
        rw [← eq_inv_of_mul_eq_one_left hb']; exact b.2
      apply Algebra.adjoin_le
      rintro x (hx | ⟨i, -, rfl⟩)
      · exact hRR' hx
      · obtain ⟨M, hM⟩ := ha₀pow (q 0) (hq 0).1 (hq 0).2
        have hM' := hAR' (hterm_A _ hM)
        have hdv := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_div C.e (a₀'.1 ^ M, M • a₀'.2) (q 0)
        dsimp only at hdv
        rw [hdv, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_pow] at hM'
        have hq0inv : (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e (q 0))⁻¹ ∈ R' := by
          have e1 : (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e (q 0))⁻¹ = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e a₀' ^ M / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e (q 0) * ((Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e a₀')⁻¹) ^ M := by
            have hne : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e a₀' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hb'; exact zero_ne_one hb'
            rw [div_eq_mul_inv, mul_comm (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e a₀' ^ M), mul_assoc, ← mul_pow, mul_inv_cancel₀ hne, one_pow, mul_one]
          rw [e1]; exact mul_mem hM' (pow_mem ha0inv M)
        show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e ((q i).1 / (q 0).1, (q i).2 - (q 0).2) ∈ R'
        rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_div, div_eq_mul_inv]
        exact mul_mem (hAR' (hterm_A _ (hq i).1)) hq0inv
    obtain ⟨C'', φ, -, -, -, -, -, -, hT⟩ := hCG K π₀ (A) C.r C.c C.d C.e C.monoid C.y C.W a₀' hLC S hSA
    have hradS : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical S (π₀ S) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical S (π S) :=
      (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.radical_span S {algebraMap k K ϖ}).trans (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.radical_eq_radical_singleton_of_le hRS hπR hπRS hπSR hgR hrad).symm
    exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.logCoordOfRadicalEq C'' hradS, fun τ τ' h1 h2 => hT τ τ' h1 h2⟩
  · set S' : Finset (k × (Fin C.r → ℤ)) :=
      (Finset.range (n + 1)).image (fun i => ((q i).1 / (q 0).1, (q i).2 - (q 0).2)) with hS'
    have hS'D : ∀ s' ∈ S', Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e s' ∈ D := by
      intro s' hs'
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs'
      exact Algebra.subset_adjoin (Or.inr ⟨i, Set.mem_Iic.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), rfl⟩)
    have hS'0 : ∀ s' ∈ S', s'.1 ≠ 0 := by
      intro s' hs'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs'
      exact div_ne_zero (hq i).2 (hq 0).2
    have hgenD : ∀ (nn : k × (Fin C.r → ℤ) → ℕ) (p : k × (Fin C.r → ℤ)), p ∈ C.monoid →
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e (p.1 * ∏ s' ∈ S', s'.1 ^ nn s', p.2 + ∑ s' ∈ S', nn s' • s'.2) ∈ D := by
      intro nn p hp
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.monomialTerm_mul_prod_pow]
      exact mul_mem (hRD (hAR (hterm_A p hp))) (prod_mem fun s' hs' => pow_mem (hS'D s' hs') _)
    have hm : 0 < C.m := by
      by_contra h0
      have hk := (C.hor (by omega)).2 ϖ⁻¹
      rw [map_inv₀] at hk
      exact hhor (hRS hk)
    have hnoc : ∀ c : k, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.GeneratedByPolytopeMonoidAnd vk C.t S' (c, 0) → vk c ≤ 1 := by
      rintro c ⟨nn, p, hp, h1, h2⟩
      by_contra hc
      push_neg at hc
      have hcD : algebraMap k K c ∈ D := by
        have := hgenD nn p hp
        rwa [← h1, ← h2, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const] at this
      have hcS : algebraMap k K c ∈ S := hDS (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.le_normalization _ hcD)
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (vk ϖ⁻¹) hc
      have hc0 : c ≠ 0 := by rintro rfl; simp at hc
      have hsmall : vk (ϖ⁻¹ / c ^ N) ≤ 1 := by
        rw [map_div₀, map_pow]; exact div_le_one_of_le₀ hN.le (by positivity)
      apply hhor
      have e : (algebraMap k K ϖ)⁻¹ = algebraMap k K (ϖ⁻¹ / c ^ N) * algebraMap k K c ^ N := by
        rw [← map_inv₀, ← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero N hc0)]
      rw [e]
      exact mul_mem (S.algebraMap_mem (⟨_, hsmall⟩ : vk.integer)) (pow_mem hcS N)
    obtain ⟨m', t', hm', hQ'⟩ := hCut C.r C.m C.t S' hm hS'0 hnoc
    have hQQ' : C.monoid ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t' := fun q' hq' => (hQ' q').2 ⟨1, one_pos, fun _ => 0, q', hq', by simp, by simp⟩
    have hOM : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsPolytopeMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t') := ⟨m', t', fun h => absurd h hm'.ne', rfl⟩
    let π' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K := fun _ => {Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e a₀'}
    obtain ⟨-, hLC'⟩ := hCS K π₀ π' (A) C.r C.c C.d C.e C.monoid (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t') C.y C.W a₀' hLC hQQ' hOM
      (fun _ _ => rfl)
    have hA'ch : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (Algebra.adjoin vk.integer (((A) : Set K) ∪ {f | ∃ q' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t', f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e q'})) :=
      hLC'.1
    have hQ'int : ∀ q' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t', IsIntegral D (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e q') := by
      intro q' hq'
      obtain ⟨N, hN, nn, p, hp, h1, h2⟩ := (hQ' q').1 hq'
      have hpow : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e q' ^ N ∈ D := by
        rw [← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_pow]
        have := hgenD nn p hp
        rwa [← h1, ← h2] at this
      exact IsIntegral.of_pow hN (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.isIntegral_of_mem D hpow)
    have hA'B : Algebra.adjoin vk.integer (((A) : Set K) ∪ {f | ∃ q' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t', f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e q'}) ≤
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization D := by
      apply Algebra.adjoin_le
      rintro x (hx | ⟨q', hq', rfl⟩)
      · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.le_normalization _ (hRD (hAR hx))
      · exact Algebra.subset_adjoin (hQ'int q' hq')
    have hSA' : S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Algebra.adjoin vk.integer (((A) : Set K) ∪ {f | ∃ q' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t', f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e q'})) := by
      apply Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.mem_spec_of_le_normalization hB hA'ch hS hA'B
      intro R' hR'A' hdom
      have hA'R' := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.le_of_mem_spec hB hR'A'
      have hAA' : A ≤
          Algebra.adjoin vk.integer (((A) : Set K) ∪ {f | ∃ q' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t', f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e q'}) :=
        fun x hx => Algebra.subset_adjoin (Or.inl hx)
      have hRR' : R ≤ R' := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.le_of_dominates_of_mem_spec hB hRA (hAA'.trans hA'R') hRS hdom
      apply Algebra.adjoin_le
      rintro x (hx | ⟨i, hi, rfl⟩)
      · exact hRR' hx
      · have hs'Q : ((q i).1 / (q 0).1, (q i).2 - (q 0).2) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t' := by
          refine (hQ' _).2 ⟨1, one_pos, fun x => if x = ((q i).1 / (q 0).1, (q i).2 - (q 0).2) then 1 else 0,
            (1, 0), Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid, ?_, ?_⟩
          · have hmem : ((q i).1 / (q 0).1, (q i).2 - (q 0).2) ∈ S' :=
              Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_iff.2 (Set.mem_Iic.1 hi)), rfl⟩
            simp [Finset.prod_ite_eq', hmem]
          · have hmem : ((q i).1 / (q 0).1, (q i).2 - (q 0).2) ∈ S' :=
              Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_iff.2 (Set.mem_Iic.1 hi)), rfl⟩
            simp [ite_smul, Finset.sum_ite_eq', hmem]
        exact hA'R' (Algebra.subset_adjoin (Or.inr ⟨_, hs'Q, rfl⟩))
    obtain ⟨C'', φ, -, -, -, -, -, -, hT⟩ := hCG K π' _ C.r C.c C.d C.e (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t') C.y C.W a₀' hLC' S hSA'
    have hradS : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical S (π' S) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical S (π S) := (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.radical_eq_radical_singleton_of_le hRS hπR hπRS hπSR hm'R hradR).symm
    exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.logCoordOfRadicalEq C'' hradS, fun τ τ' h1 h2 => hT τ τ' h1 h2⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts
