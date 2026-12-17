import Desingularization.SemistableReduction.PolydiscInvariance.MonomialCoordinates
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem coord_mem_ring {η : Desingularization.LogRegularModels.SeminormPoint k K} (Cr : LogCoordinateSystem η) (i : Cr.CoordinateIndex) : Cr.coord i ∈ Cr.R := by
  rcases i with a | b | c
  · have : Cr.x a ∈ Desingularization.LogRegularModels.nonUnits Cr.R := by
      rw [Cr.maxl]; exact Submodule.subset_span (Or.inl ⟨a, rfl⟩)
    exact this.1
  · have : Cr.y b ∈ Desingularization.LogRegularModels.nonUnits Cr.R := by
      rw [Cr.maxl]; exact Submodule.subset_span (Or.inr ⟨b, rfl⟩)
    exact this.1
  · have := Cr.res.1 (MvPolynomial.X c) (MvPolynomial.X_ne_zero c)
    rw [MvPolynomial.aeval_X] at this
    exact this.1

structure IsMaximalFixingPush {σ : Type} (η : Desingularization.LogRegularModels.SeminormPoint k K) (R : Subalgebra k K) (P : List (LocalPresentation k K)) (q : SeriesAlgHom k K σ) (h : K) (m₀ : ℝ)
    (η₁ : Desingularization.LogRegularModels.SeminormPoint k K) : Prop where
  top : η₁.R = ⊤
  push : IsGaussPointOfBall η q R m₀ η₁
  cen : η₁.HasCenter R
  fixq : IsInvariantUnderPolydisc η₁ (fun _ => m₀) q
  eq : ∀ f ∈ R, f ≠ 0 → h / f ∈ R → η₁.v f = η.v f
  nfix : ∀ m', m₀ < m' → ¬ IsInvariantUnderPolydisc η₁ (fun _ => m') q
  fixes_presentations : ∀ q' ∈ P, IsInvariantUnderUnitPolydisc η₁ q'.τ

theorem toFun_pow_of_mem_ring (w : Desingularization.LogRegularModels.SeminormPoint k K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (w.R.pow_mem hx n) _ hx, ih, pow_succ]

theorem exists_isMaximalFixingPush_of_not_isInvariantUnderPolydisc (hR : RegularChartLogCoordCorrespondence k) (hDeformationExtensionProperties : DeformationExtensionProperties k) (hD : PreservesCoeffsAfterScaling k) (hBallGaussPointProperties : BallGaussPointProperties k) (hAC : BallIsProductOfAxes k)
    {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : Desingularization.LogRegularModels.SeminormPoint k K) (R : Subalgebra k K)
    (P : List (LocalPresentation k K)) (p : K) (Γ : Type) [Finite Γ] (σ : Γ → LogCoordinateSystem η) (α : ∀ γ, (σ γ).CoordinateIndex → SeriesAlgHom k K Unit)
    (gen : ∀ γ, (σ γ).CoordinateIndex → Prop) (D m : ℝ) (τ : LogCoordinateSystem η) (q : SeriesAlgHom k K τ.CoordinateIndex)
    (hIn : DirectionHypotheses K₀ χ η R P p σ α gen D m τ q) (hnf : ∀ r, 0 < r → ¬ IsInvariantUnderPolydisc η (fun _ => r) q) :
    ∃ (M : ℕ) (cap m₀ : ℝ) (η₁ : Desingularization.LogRegularModels.SeminormPoint k K), 1 ≤ M ∧ 0 < η.v (p ^ M) ∧ η.v (p ^ M) ≤ 1 ∧
      (0 < cap ∧ cap < η.v (p ^ M) ^ 4 ∧ D * cap ≤ 1 ∧ cap < 1 ∧ 0 < m₀ ∧
        D ^ 2 * (2 * m₀ / η.v (p ^ M) ^ 2) * 2 ≤ cap ∧ m₀ < η.v (p ^ M) ^ 2 ∧ 2 * m₀ / η.v (p ^ M) ^ 2 ≤ 1 ∧
        m₀ ≤ η.v (p ^ M) ∧ m₀ < 1) ∧
      PreservesCoeffs (rescaleSeries (fun _ => p ^ M) q) (R : Set K) ∧ (∀ γ l, PreservesCoeffs (rescaleSeries (fun _ => p ^ M) (α γ l)) (R : Set K)) ∧
      IsMaximalFixingPush η R P q (p ^ M) m₀ η₁ ∧
      ∀ γ, ∃ l, ¬ IsInvariantUnderPolydisc η₁ (fun _ => 2 * m₀ / η.v (p ^ M) ^ 2) (α γ l) := by
  classical
  have hd := hIn.data
  have hp0 : p ≠ 0 := hd.p_unit.2.1
  have hq_k : τ.PreservesChart q := preservesChart_of_isCoordinateBall hR hDeformationExtensionProperties τ hIn.ball
  obtain ⟨Mq, hMq⟩ := exists_preservesCoeffs_rescaleSeries_pow hD τ hIn.belowτ q hIn.ball.1 hq_k
  have hax : ∀ g : Σ γ, (σ γ).CoordinateIndex, ∃ M₀ : ℕ, ∀ M ≥ M₀, PreservesCoeffs (rescaleSeries (fun _ => p ^ M) (α g.1 g.2)) (R : Set K) :=
    fun g => exists_preservesCoeffs_rescaleSeries_pow hD (σ g.1) (hIn.below g.1) _ (hIn.axis g.1 g.2).1 (preservesChart_of_isCoordinateTranslation hR hDeformationExtensionProperties _ (hIn.axis g.1 g.2))
  choose Ma hMa using hax
  haveI : Finite (Σ γ, (σ γ).CoordinateIndex) := inferInstance
  obtain ⟨Mb, hMb⟩ := exists_forall_le Ma
  set M := max 1 (max Mq Mb) with hMdef
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMq' : Mq ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMb' : Mb ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hkq : PreservesCoeffs (rescaleSeries (fun _ => p ^ M) q) (R : Set K) := hMq M hMq'
  have hka : ∀ γ l, PreservesCoeffs (rescaleSeries (fun _ => p ^ M) (α γ l)) (R : Set K) :=
    fun γ l => hMa ⟨γ, l⟩ M (le_trans (hMb ⟨γ, l⟩) hMb')
  set h := p ^ M with hh
  have hpR : p ∈ R := hd.p_mem.1
  have hhR : h ∈ R := R.pow_mem hpR M
  have hhu : Desingularization.LogRegularModels.IsUnitIn η.R h := ExtendedPresentation.isUnitIn_pow hd.p_unit M
  have ht0 : 0 < η.v h := by
    rcases (η.nonneg h).lt_or_eq with h1 | h1
    · exact h1
    · exact absurd ((η.supp h hhu.1).1 h1.symm) (not_not.2 hhu)
  have ht1 : η.v h ≤ 1 := (hd.cen.2 h hhR).1
  obtain ⟨cap, m₀, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := exists_pos_constants_of_le_one ht0 ht1 hIn.D_ge
  have hxu : ∀ i, Desingularization.LogRegularModels.IsUnitIn η.R (τ.x i) := isUnitIn_monomialCoord_of_isUnitIn hR τ hIn.belowτ hd.loc.1 hd.p_unit
  have hm7 : m₀ < η.v h ^ 2 := c7
  obtain ⟨η₁, hpush, hcen, hfix, heq, hnfix, hfixP⟩ := hBallGaussPointProperties.ex τ q R h m₀ hIn.ball hxu hIn.belowτ.1 hd.pt
    hd.cen hhR hhu hkq c5 hm7
  have hnf' : ∀ m', m₀ < m' → ¬ IsInvariantUnderPolydisc η₁ (fun _ => m') q := hnfix hd.loc (hnf m₀ c5)
  have hE : IsMaximalFixingPush η R P q h m₀ η₁ := ⟨hpush.1, hpush, hcen, hfix, heq, hnf',
    fun q' hq' => hfixP q'.τ q'.id0 (hd.fam q' hq').choose_spec.fixes_valuation (hIn.kept q' hq')⟩
  refine ⟨M, cap, m₀, η₁, hM1, ht0, ht1, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩, hkq, hka, hE, fun γ => ?_⟩
  by_contra hcon
  push Not at hcon
  set r := 2 * m₀ / η.v h ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  obtain ⟨⟨qg, hqg, -⟩, -⟩ := hR.ball (σ γ)
  have hAx := hAC qg (σ γ).coord (σ γ).isMonomialIndex (α γ) hqg (fun l => ⟨(hIn.axis γ l).1, (hIn.axis γ l).2⟩)
  have hfg : IsInvariantUnderPolydisc η₁ (fun _ => r) qg := hAx.2.1 η₁ (fun _ => r) (fun _ => hr0) hcon
  have hη₁h : η₁.v h = η.v h := heq h hhR hhu.2.1 (by rw [div_self hhu.2.1]; exact R.one_mem)
  have hxR : ∀ i, (σ γ).coord i ∈ R ∧ ((σ γ).isMonomialIndex i = true → h / (σ γ).coord i ∈ R) := by
    intro i
    refine ⟨(hIn.below γ).1 (coord_mem_ring _ i), fun he => ?_⟩
    rcases i with a | b
    · exact pow_div_monomialCoord_mem hR (σ γ) (hIn.below γ) hM1 a
    · simp [LogCoordinateSystem.isMonomialIndex] at he
  have hu1 : Desingularization.LogRegularModels.IsUnitIn η₁.R h := by rw [hpush.1]; exact ExtendedPresentation.isUnitIn_top hhu.2.1
  have hr' : 2 * m₀ ≤ r * η₁.v h ^ 2 := by
    rw [hη₁h, hr]; field_simp; rfl
  have hfq := hBallGaussPointProperties.cmp η₁ qg (σ γ).coord (σ γ).isMonomialIndex q R h r (2 * m₀) hqg hIn.ball.1 hcen hhR hu1 hxR hkq (by positivity) c8
    hr' hfg
  exact hnf' (2 * m₀) (by linarith) hfq

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
