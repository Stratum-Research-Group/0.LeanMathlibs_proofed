import Desingularization.LogResolution.StableChartRefinement.MonomialDenominatorCharts
import Desingularization.LogResolution.StableChartRefinement.IsometricGaussPoints
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
namespace AdaptedTowerDatum
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.DominatingCharts

theorem le_of_forall_le_succ {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {𝒜 : ChartAtlas k K v}
    {j : ℕ → 𝒜.ι} (hj : ∀ l, 𝒜.le (j l) (j (l+1))) {l l' : ℕ} (h : l ≤ l') : 𝒜.le (j l) (j l') := by
  induction l', h using Nat.le_induction with
  | base => exact 𝒜.le_refl _
  | succ l' _ ih => exact 𝒜.le_trans _ _ _ ih (hj l')

theorem existsTowerDatumAdaptedToAffine : ExistsTowerDatumAdaptedToAffine.{u} := by
  classical
  intro k Ω _ _ κg _ _ p _ _ _ _ _ hB hHenselProductCharts hDV K hV hE hF hPC N a hG n FF nA ℓA hℓ e Θ Θi TH Lt S A hA S₁ hS₁ θ₀ hθ₀
  have hw : Henselization.IsTrivialOn k Ω (normValuation Ω) := normValuation_algebraMap_eq_one hB
  have hK : IsSmallFiniteTypeOverGround κg K := hV.1
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq : 0 < p ^ TH.D := pos_of_ne_zero (pow_ne_zero _ (by omega))
  obtain ⟨hEx, hLo, θW, hθW, z₀, hz₀, hN⟩ := wordsHoldForAll k Ω κg p hB K hV N a hG n FF nA ℓA hℓ e Θ Θi TH Lt
  obtain ⟨C₁, hDen, hSees, hEps⟩ := exists_valuationChart_hasMonomialDenominators hw hE hF hA S₁ hS₁ (max_lt hθ₀ hθW)
  obtain ⟨θ', hθ'1, hθ'2⟩ := exists_between hEps
  haveI : Fact (C₁.IsCenterOfFiniteType κg) := ⟨isCenterOfFiniteType_of_hasMonomialDenominators hA hDen⟩
  have hLarge : HasIsometricGaussPoints k (adjoinValuation K a) Ω := LeadingTermTrivialLetterExtends.hasIsometricGaussPoints_of_isLargeHahnField hB (adjoinTuple K a) (hK.2.adjoinTuple a)
  have hdense : ∀ x y : ℝ≥0, x < y → y ≤ 1 → ∃ r : adjoinTuple K a, x < adjoinValuation K a r ∧ adjoinValuation K a r < y := by
    intro x y hxy hy
    obtain ⟨r, hr, h1, h2⟩ := hDV κg hB K hV hE hF hPC x y hxy hy
    exact ⟨⟨r, (le_sup_left : K ≤ adjoinTuple K a) hr⟩, h1, h2⟩
  obtain ⟨tt, htt⟩ : ∃ tt : Finset (adjoinTuple K a), ∀ i (f : adjoinTuple K a), (f : Ω) = Sum.elim C₁.y C₁.W i → f ∈ tt := by
    have hyW : ∀ i, Sum.elim C₁.y C₁.W i ∈ adjoinTuple K a := by
      rintro (i | i)
      · exact (le_sup_left : K ≤ adjoinTuple K a) (mem_of_mem_centerRing C₁ _ (C₁.y_mem i).1)
      · exact (le_sup_left : K ≤ adjoinTuple K a) (mem_of_mem_centerRing C₁ _ (C₁.W_mem i))
    exact ⟨Finset.univ.image fun i => (⟨Sum.elim C₁.y C₁.W i, hyW i⟩ : adjoinTuple K a),
      fun i f hf => Finset.mem_image.2 ⟨i, Finset.mem_univ _, Subtype.ext hf.symm⟩⟩
  obtain ⟨ψs, hψs0, hψs⟩ : ∃ ψs : Finset (adjoinTuple K a), (0 : adjoinTuple K a) ∉ ψs ∧ ∀ t l jj i,
      (TH.ψ t l jj).coeff i ≠ 0 → (⟨(TH.ψ t l jj).coeff i, (TH.ψ_mem t l jj i).1⟩ : adjoinTuple K a) ∈ ψs := by
    refine ⟨(Finset.univ.biUnion fun x : Fin n × Fin e × (Fin e ⊕ Fin e) =>
      (Finset.range (TH.D + 1)).image fun i =>
        (⟨(TH.ψ x.1 x.2.1 x.2.2).coeff i, (TH.ψ_mem x.1 x.2.1 x.2.2 i).1⟩ : adjoinTuple K a)).filter (· ≠ 0),
      by simp, fun t l jj i h0 => ?_⟩
    have hi : i ≤ TH.D := (Polynomial.le_natDegree_of_ne_zero h0).trans (TH.ψ_deg t l jj)
    refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨(t, l, jj), Finset.mem_univ _,
      Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩⟩, fun h => h0 ?_⟩
    exact congrArg (fun y : adjoinTuple K a => (y : Ω)) h
  obtain ⟨j, ρ, m, hj0, hρ, hj, hind, hΨ, hex, Lo', hLo', hnear⟩ :=
    wordRelations_liftToTower k (adjoinTuple K a) (adjoinValuation K a) Ω S.𝒜 (numLetters n nA) e (e + e) e 4 (wordSystem TH Lt hq hEx hLo θW hθW z₀ hz₀ hN)
      (fun c => by rw [S.groundField_eq]; exact letterOfIndex_groundField Lt c) hLarge hdense (S.index C₁) tt θ' (lt_of_le_of_lt (le_max_right _ _) hθ'1) 31 (fun _ _ => ψs)
      (by norm_num) (fun _ _ => hψs0)
  have hC1 : S.chart (j 0) = C₁ := by rw [hj0, S.chart_index]
  subst hC1
  have ψR : ∀ t l jj i, ∃ f : S.𝒜.R (j 5), ((f : adjoinTuple K a) : Ω) = (TH.ψ t l jj).coeff i := by
    intro t l jj i
    by_cases h0 : (TH.ψ t l jj).coeff i = 0
    · exact ⟨0, by simp [h0]⟩
    · have h1 : adjoinValuation K a ⟨(TH.ψ t l jj).coeff i, (TH.ψ_mem t l jj i).1⟩ ≤ 1 := by
        change ‖(TH.ψ t l jj).coeff i‖₊ ≤ 1
        exact_mod_cast (TH.ψ_mem t l jj i).2
      exact ⟨⟨_, (hΨ 4 (by norm_num) _ (hψs t l jj i h0)).1 h1⟩, rfl⟩
  obtain ⟨Ctop, htop, hg, hψg⟩ := exists_isDominatedBy_mem_localHenselization hw hHenselProductCharts hV hE hG TH (S.chart (j 0)) (S.chart (j 31)) (S.isCenterOfFiniteType_chart _) (S.isCenterOfFiniteType_chart _)
  have h5 : (S.chart (j 5)).IsDominatedBy Ctop :=
    ValuationChart.IsDominatedBy.trans ((S.chartIndex_le_iff_isDominatedBy _ _).1 (le_of_forall_le_succ hj (by norm_num : 5 ≤ 31))) htop
  refine ⟨
    { hB := hB
      hK := hK
      hG := hG
      hL := hLarge
      grA := fun l => by obtain ⟨t, j', h⟩ := hℓ l; exact h.2.2.2
      j := j
      ρ := ρ
      ρ_gt := hρ
      m := m
      hj := hj
      ind := hind
      ex := hex
      θ := θ'
      tt := tt
      tt_mem := htt
      Lo' := Lo'
      hLo := hLo'
      near := hnear
      ψR := ψR
      Ctop := Ctop
      top := htop
      g_mem := hg
      ψ_mem := fun t l jj i => ⟨?_, hψg t l jj i⟩ },
    hDen, hSees, lt_of_le_of_lt (le_max_left _ _) hθ'1, hθ'2⟩
  obtain ⟨f, hf⟩ := ψR t l jj i
  rw [← hf]
  exact centerSubalgebraAdjoin_mono h5 a (((S.chartRing_eq_centerSubalgebraAdjoin (j 5)).mem f).1 f.2)

end AdaptedTowerDatum

theorem existsTowerDatumAdaptedToAffine : ExistsTowerDatumAdaptedToAffine.{u} := Desingularization.LogResolution.PushedBall.ChartPointTower.AdaptedTowerDatum.existsTowerDatumAdaptedToAffine

end Desingularization.LogResolution.PushedBall.ChartPointTower
