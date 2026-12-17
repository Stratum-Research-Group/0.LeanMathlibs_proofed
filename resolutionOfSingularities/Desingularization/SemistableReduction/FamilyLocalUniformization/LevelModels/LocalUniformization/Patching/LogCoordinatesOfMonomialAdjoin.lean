import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.DimensionFormula.ExponentSubmonoid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesDeformation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.SaturationOfAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.LogBlowupOfIntegralClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_monomialTerm_eq_mul_prod_pow {r m : ℕ} (e : Fin r → Kˣ) {t : Fin m → Fin r → kˣ} {S' : Finset (k × (Fin r → ℤ))} {q : k × (Fin r → ℤ)}
    (h : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.GeneratedByPolytopeMonoidAnd vk t S' q) : ∃ (n : k × (Fin r → ℤ) → ℕ) (p : k × (Fin r → ℤ)), p ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t ∧
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e p * ∏ s ∈ S', Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e s ^ n s := by
  obtain ⟨n, p, hp, h1, h2⟩ := h
  refine ⟨n, p, hp, ?_⟩
  obtain ⟨c, a⟩ := q
  simp only at h1 h2
  subst h1 h2
  have h := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.monomialTerm_mul e p (1 * ∏ s ∈ S', s.1 ^ n s, ∑ s ∈ S', n s • s.2)
  rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.monomialTerm_mul_prod_pow, map_one, one_mul] at h
  dsimp only at h
  rw [one_mul] at h
  exact h

theorem exists_polytopeMonoid_superset_pow_mem (hSaturationAdjoin : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.SaturationAdjoinIsPolytopeMonoid vk) {R : Subalgebra vk.integer K} {πR : Set K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) {D : Set (k × (Fin C.r → ℤ))}
    (hDf : D.Finite) (hD0 : ∀ d ∈ D, d.1 ≠ 0) {B : Subalgebra vk.integer K} (hRB : R ≤ B) (hDB : ∀ d ∈ D, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e d ∈ B)
    (hnc : C.m ≠ 0 → ∀ c : k, algebraMap k K c ∈ B → vk c ≤ 1) :
    ∃ Q' : Set (k × (Fin C.r → ℤ)), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsPolytopeMonoid vk Q' ∧ C.monoid ⊆ Q' ∧ D ⊆ Q' ∧ ∀ q ∈ Q', ∃ n : ℕ, 0 < n ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e q ^ n ∈ B := by
  classical
  have hgen : ∀ q, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.GeneratedByPolytopeMonoidAnd vk C.t hDf.toFinset q → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e q ∈ B := by
    intro q hq
    obtain ⟨n, p, hp, h⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.exists_monomialTerm_eq_mul_prod_pow C.e hq
    rw [h]
    exact B.mul_mem (hRB (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.monomialTerm_mem C hp))
      (Subalgebra.prod_mem _ fun s hs => B.pow_mem (hDB s (hDf.mem_toFinset.1 hs)) _)
  by_cases hm : C.m = 0
  · exact ⟨C.monoid, ⟨C.m, C.t, fun h => (C.hor h).1, rfl⟩, subset_rfl,
      fun d _ s => absurd s.2 (by omega),
      fun q hq => ⟨1, one_pos, by rw [pow_one]; exact hRB (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.monomialTerm_mem C hq)⟩⟩
  · obtain ⟨m', t', hm', hiff⟩ := hSaturationAdjoin C.r C.m C.t hDf.toFinset (Nat.pos_of_ne_zero hm)
      (fun s hs => hD0 s (hDf.mem_toFinset.1 hs))
      (fun c hc => hnc hm c (by have := hgen _ hc; rwa [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.monomialTerm_const] at this))
    refine ⟨Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t', ⟨m', t', fun h => absurd h hm'.ne', rfl⟩, ?_, ?_, ?_⟩
    · intro q hq
      exact (hiff q).2 ⟨1, one_pos, fun _ => 0, q, hq, by simp, by simp⟩
    · intro d hd
      have hdS : d ∈ hDf.toFinset := hDf.mem_toFinset.2 hd
      refine (hiff d).2 ⟨1, one_pos, fun s => if s = d then 1 else 0, (1, 0), Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid, ?_, ?_⟩
      · show d.1 ^ 1 = 1 * ∏ s ∈ hDf.toFinset, s.1 ^ (if s = d then 1 else 0)
        rw [pow_one, one_mul, Finset.prod_eq_single d (fun b _ hb => by rw [if_neg hb, pow_zero])
          (fun h => absurd hdS h), if_pos rfl, pow_one]
      · show 1 • d.2 = 0 + ∑ s ∈ hDf.toFinset, (if s = d then 1 else 0) • s.2
        rw [one_smul, zero_add, Finset.sum_eq_single d (fun b _ hb => by rw [if_neg hb, zero_smul])
          (fun h => absurd hdS h), if_pos rfl, one_smul]
    · intro q hq
      obtain ⟨n, hn, hg⟩ := (hiff q).1 hq
      exact ⟨n, hn, by rw [← Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.monomialTerm_pow]; exact hgen _ hg⟩

theorem valuation_le_one_of_algebraMap_mem_of_dominates {R S : Subalgebra vk.integer K} {πR : Set K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (hdom : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates S R) (hm : C.m ≠ 0)
    (c : k) (hc : algebraMap k K c ∈ S) : vk c ≤ 1 := by
  by_contra hlt
  have hlt' : 1 < vk c := not_le.1 hlt
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hlt'
    exact absurd hlt' (not_lt.2 zero_le_one)
  have hci : vk c⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hlt'
  have hQ : (c⁻¹, (0 : Fin C.r → ℤ)) ∈ C.monoid := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid hci.le
  have hnQ : ((c⁻¹)⁻¹, -(0 : Fin C.r → ℤ)) ∉ C.monoid := by
    intro h
    have hs := h ⟨0, Nat.pos_of_ne_zero hm⟩
    simp only [inv_inv, neg_zero, Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one] at hs
    exact hlt hs
  have h1 := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.monomialTerm_mem_nonunitsIn_of_inv_not_mem_monoid C hQ (inv_ne_zero hc0) hnQ
  rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.monomialTerm_const] at h1
  have h2 := hdom.2 h1
  refine h2.2 ⟨h2.1, ?_, ?_⟩
  · rw [map_inv₀]; exact inv_ne_zero (by rwa [Ne, map_eq_zero])
  · rw [map_inv₀, inv_inv]; exact hc
end

theorem exists_logCoordinates_of_mem_spec_adjoin_monomialTerm {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk)
    (hSaturationAdjoin : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.SaturationAdjoinIsPolytopeMonoid vk) (hGC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint vk) (hCG : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PointsOfLogChartGood vk) (hCS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartBaseChange vk)
    {K : Type u} [Field K] [Algebra k K] {π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K} {R S : Subalgebra vk.integer K} (hRpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint R) (hdom : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates S R)
    (hπR : π R ⊆ R) (hπRS : ∀ f ∈ π R, f ∈ π S) (hπSR : π S ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S (π R)) (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (π R))
    (D : Set (k × (Fin C.r → ℤ))) (hDf : D.Finite) (hD0 : ∀ d ∈ D, d.1 ≠ 0)
    (hS : S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((R : Set K) ∪ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e '' D)))) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint S ∧ ∃ (C' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates S (π S)) (φ : (Fin C.r → ℤ) →+ (Fin C'.r → ℤ)), Function.Surjective φ ∧
      (∀ a, ∃ c : k, c ≠ 0 ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial C.e a / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C'.e (c, φ a))) ∧
      ∀ τ τ', Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsTaylorMap (k := k) C.e C.y C.W 1 τ → Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsTaylorMap (k := k) C'.e C'.y C'.W 1 τ' →
        ∃ cc : (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) → MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K,
          Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsReparametrization S cc ∧ ∀ f, τ f = MvPowerSeries.subst cc (τ' f) := by
  obtain ⟨ϖ, -, hϖ1, hrad1⟩ := C.bdry
  have hmR : algebraMap k K ϖ ∈ R := R.algebraMap_mem (⟨ϖ, hϖ1.le⟩ : vk.integer)
  let π₀ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K := fun R'' => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R'' {algebraMap k K ϖ}
  have hrad0 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R (π R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R (π₀ R) := hrad1.trans (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.radical_span R {algebraMap k K ϖ}).symm
  let C₀ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (π₀ R) := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.logCoordOfRadicalEq C hrad0
  obtain ⟨A₀, hA₀, hRA₀⟩ := hRpt
  obtain ⟨f, hfA₀, hfU, hmf⟩ :=
    hB.spread hRA₀ (Set.finite_singleton (algebraMap k K ϖ)) (Set.singleton_subset_iff.2 hmR)
  have hA₁ := hB.away_chart hA₀ hfA₀ hfU.2.1
  have hRA₁ : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A₀ f) := by rw [hA₁.2]; exact ⟨hRA₀, hfU⟩
  have hGen : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsGeneratedOn (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A₀ f) π₀ {algebraMap k K ϖ} := ⟨hmf, fun _ _ => rfl⟩
  obtain ⟨s, hsA₁, hsU, a₀', hLC⟩ :=
    hGC K π₀ (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A₀ f) R hA₁.1 hRA₁ ⟨{algebraMap k K ϖ}, Set.finite_singleton _, hGen⟩ C₀
  have hA := hB.away_chart hA₁.1 hsA₁ hsU.2.1
  have hRA : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A₀ f) s) := by rw [hA.2]; exact ⟨hRA₁, hsU⟩
  have hAR : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A₀ f) s ≤ R := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.le_of_mem_spec hB hRA
  have hLCc := hLC
  obtain ⟨-, -, -, -, ha₀'Q, -, -, hradA⟩ := hLCc
  have hm'R : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e a₀' ∈ R := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.monomialTerm_mem C ha₀'Q
  have hradR : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R (π R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e a₀'} := hrad0.trans (hradA R hRA)
  have hRD : R ≤ Algebra.adjoin vk.integer ((R : Set K) ∪ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e '' D) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hDS : Algebra.adjoin vk.integer ((R : Set K) ∪ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e '' D) ≤ S := (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.le_normalize _).trans (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.le_of_mem_spec hB hS)
  obtain ⟨Q', hOM', hQQ', hgen, hint⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.exists_polytopeMonoid_superset_pow_mem hSaturationAdjoin C hDf hD0 hRD
    (fun d hd => Algebra.subset_adjoin (Or.inr ⟨d, hd, rfl⟩))
    (fun hm c hc => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.valuation_le_one_of_algebraMap_mem_of_dominates C hdom hm c (hDS hc))
  let π' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K := fun _ => {Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e a₀'}
  obtain ⟨-, hLC'⟩ := hCS K π₀ π' (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A₀ f) s) C.r C.c C.d C.e C.monoid Q' C.y C.W a₀' hLC hQQ'
    hOM' (fun _ _ => rfl)
  have hLCc' := hLC'
  obtain ⟨hA'ch, -⟩ := hLCc'
  have hA'B : Algebra.adjoin vk.integer ((Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A₀ f) s : Set K) ∪ {f | ∃ q ∈ Q', f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e q}) ≤
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((R : Set K) ∪ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e '' D)) := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨q, hq, rfl⟩)
    · exact Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.le_normalize _ (hRD (hAR hx))
    · obtain ⟨n, hn, hqn⟩ := hint q hq
      exact Algebra.subset_adjoin (IsIntegral.of_pow hn (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.isIntegral_of_mem _ hqn))
  have hRS : R ≤ S := hdom.1
  have hSA' : S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Algebra.adjoin vk.integer ((Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A₀ f) s : Set K) ∪ {f | ∃ q ∈ Q', f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e q})) := by
    apply Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.mem_spec_of_le_normalization hB hA'ch hS hA'B
    intro R' hR'A' hdom'
    have hA'R' := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.le_of_mem_spec hB hR'A'
    have hAA' : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A₀ f) s ≤
        Algebra.adjoin vk.integer ((Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A₀ f) s : Set K) ∪ {f | ∃ q ∈ Q', f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e q}) :=
      fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hRR' : R ≤ R' := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.le_of_dominates_of_mem_spec hB hRA (hAA'.trans hA'R') hRS hdom'
    apply Algebra.adjoin_le
    rintro x (hx | ⟨d, hd, rfl⟩)
    · exact hRR' hx
    · exact hA'R' (Algebra.subset_adjoin (Or.inr ⟨_, hgen hd, rfl⟩))
  obtain ⟨C'', φ, hφs, -, -, -, -, hφu, hT⟩ := hCG K π' _ C.r C.c C.d C.e Q' C.y C.W a₀' hLC' S hSA'
  have hradS : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical S (π' S) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical S (π S) := (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.radical_eq_radical_singleton_of_le hRS hπR hπRS hπSR hm'R hradR).symm
  exact ⟨⟨_, hA'ch, hSA'⟩, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents.logCoordOfRadicalEq C'' hradS, φ, hφs, hφu, fun τ τ' h1 h2 => hT τ τ' h1 h2⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints
