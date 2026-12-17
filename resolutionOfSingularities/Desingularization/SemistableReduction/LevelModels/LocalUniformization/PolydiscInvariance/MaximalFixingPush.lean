import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FrameAndBoundaryCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem coord_mem_ring {η : SeminormPoint vk K} (Cr : FramedSemistableRing η) (i : Cr.CoordIndex) : Cr.coord i ∈ Cr.R := by
  rcases i with a | b | c | e
  · have : Cr.x a ∈ nonunitsIn Cr.R := by
      rw [Cr.maxl]; exact Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨a, rfl⟩)))
    exact this.1
  · have : Cr.y b ∈ nonunitsIn Cr.R := by
      rw [Cr.maxl]; exact Submodule.subset_span (Or.inl (Or.inr ⟨b, rfl⟩))
    exact this.1
  · have hp : IsPrimitive vk (MvPolynomial.X c : MvPolynomial (Fin Cr.d) k) := by
      classical
      refine ⟨fun m => ?_, ⟨Finsupp.single c 1, by rw [MvPolynomial.coeff_X', if_pos rfl, map_one]⟩⟩
      rw [MvPolynomial.coeff_X']
      split_ifs <;> simp
    have := Cr.res.1 (MvPolynomial.X c) hp
    rw [MvPolynomial.aeval_X] at this
    exact this.1
  · have : Cr.x' e ∈ nonunitsIn Cr.R := by
      rw [Cr.maxl]; exact Submodule.subset_span (Or.inr ⟨e, rfl⟩)
    exact this.1

structure IsMaximalFixingPush {σ : Type} (η : SeminormPoint vk K) (R : Subalgebra vk.integer K) (P : List (LocalPresentation vk K)) (q : PowerSeriesHom vk K σ) (h : K) (m₀ : ℝ)
    (η₁ : SeminormPoint vk K) : Prop where
  top : η₁.R = ⊤
  push : IsGaussPointOfBall η q R m₀ η₁
  cen : η₁.HasCenter R
  fixq : IsInvariantUnderPolydisc η₁ (fun _ => m₀) q
  eq : ∀ f ∈ R, f ≠ 0 → h / f ∈ R → η₁.v f = η.v f
  nfix : ∀ m', m₀ < m' → ¬ IsInvariantUnderPolydisc η₁ (fun _ => m') q
  fixes_presentations : ∀ q' ∈ P, IsInvariantUnderUnitPolydisc η₁ q'.τ

theorem seminormPoint_toFun_pow (w : SeminormPoint vk K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (w.R.pow_mem hx n) _ hx, ih, pow_succ]

theorem exists_pow_isMaximalFixingPush_of_coordinateDirectionData (hR : SemistableChartLogCoordinates vk) (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) (hD : ScaledMapsCoeffsIntoOfDenominatorDividingPow vk) (hBallGaussPointProperties : BallGaussPointProperties vk) (hAC : BallIsProductOfAxes vk)
    {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : SeminormPoint vk K) (R : Subalgebra vk.integer K)
    (P : List (LocalPresentation vk K)) (p : K) (Γ : Type) [Finite Γ] (σ : Γ → FramedSemistableRing η) (α : ∀ γ, (σ γ).CoordIndex → PowerSeriesHom vk K Unit)
    (gen : ∀ γ, (σ γ).CoordIndex → Prop) (D m : ℝ) (τ : FramedSemistableRing η) (q : PowerSeriesHom vk K τ.CoordIndex)
    (hIn : CoordinateDirectionData K₀ χ η R P p σ α gen D m τ q) (hnf : ∀ r, 0 < r → ¬ IsInvariantUnderPolydisc η (fun _ => r) q) :
    ∃ (M : ℕ) (cap m₀ : ℝ) (η₁ : SeminormPoint vk K), 1 ≤ M ∧ 0 < η.v (p ^ M) ∧ η.v (p ^ M) ≤ 1 ∧
      (0 < cap ∧ cap < η.v (p ^ M) ^ 4 ∧ D * cap ≤ 1 ∧ cap < 1 ∧ 0 < m₀ ∧
        D ^ 2 * (2 * m₀ / η.v (p ^ M) ^ 2) * 2 ≤ cap ∧ m₀ < η.v (p ^ M) ^ 2 ∧ 2 * m₀ / η.v (p ^ M) ^ 2 ≤ 1 ∧
        m₀ ≤ η.v (p ^ M) ∧ m₀ < 1) ∧
      MapsCoeffsInto (rescaleBy (fun _ => p ^ M) q) (R : Set K) ∧ (∀ γ l, MapsCoeffsInto (rescaleBy (fun _ => p ^ M) (α γ l)) (R : Set K)) ∧
      IsMaximalFixingPush η R P q (p ^ M) m₀ η₁ ∧
      (∀ γ, ∃ l, ¬ IsInvariantUnderPolydisc η₁ (fun _ => 2 * m₀ / η.v (p ^ M) ^ 2) (α γ l)) ∧
      (∀ i, τ.isMultiplicative i = true → p ^ M / τ.coord i ∈ R) ∧ ∀ γ i, (σ γ).isMultiplicative i = true → p ^ M / (σ γ).coord i ∈ R := by
  classical
  have hd := hIn.data
  have hp0 : p ≠ 0 := hd.p_unit.2.1
  have hq_k : τ.PreservesCoordinates q := preservesCoordinates_of_isTranslationBall hR hPowerSeriesExtensionProperties τ hIn.ball
  obtain ⟨Mq, hMq⟩ := exists_rescaleBy_pow_mapsCoeffsInto_of_preservesCoordinates hD τ hIn.belowτ q hIn.ball.1 hq_k
  have hax : ∀ g : Σ γ, (σ γ).CoordIndex, ∃ M₀ : ℕ, ∀ M ≥ M₀, MapsCoeffsInto (rescaleBy (fun _ => p ^ M) (α g.1 g.2)) (R : Set K) :=
    fun g => exists_rescaleBy_pow_mapsCoeffsInto_of_preservesCoordinates hD (σ g.1) (hIn.below g.1) _ (hIn.axis g.1 g.2).1 (preservesCoordinates_of_isCoordinateTranslation hR hPowerSeriesExtensionProperties _ (hIn.axis g.1 g.2))
  choose Ma hMa using hax
  haveI : Finite (Σ γ, (σ γ).CoordIndex) := inferInstance
  obtain ⟨Mb, hMb⟩ := exists_forall_le_of_finite Ma
  obtain ⟨nτ, hnτ⟩ := exists_pow_div_coord_mem hR τ hIn.belowτ
  have hdx : ∀ γ, ∃ n₀ : ℕ, ∀ M ≥ n₀, ∀ i : (σ γ).CoordIndex, (σ γ).isMultiplicative i = true → p ^ M / (σ γ).coord i ∈ R :=
    fun γ => exists_pow_div_coord_mem hR (σ γ) (hIn.below γ)
  choose nσ hnσ using hdx
  obtain ⟨nb, hnb⟩ := exists_forall_le_of_finite nσ
  set M := max 1 (max (max Mq Mb) (max nτ nb)) with hMdef
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMq' : Mq ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hMb' : Mb ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hnτ' : nτ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hnb' : nb ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hdτ : ∀ i, τ.isMultiplicative i = true → p ^ M / τ.coord i ∈ R := hnτ M hnτ'
  have hdσ : ∀ γ i, (σ γ).isMultiplicative i = true → p ^ M / (σ γ).coord i ∈ R := fun γ => hnσ γ M (le_trans (hnb γ) hnb')
  have hkq : MapsCoeffsInto (rescaleBy (fun _ => p ^ M) q) (R : Set K) := hMq M hMq'
  have hka : ∀ γ l, MapsCoeffsInto (rescaleBy (fun _ => p ^ M) (α γ l)) (R : Set K) :=
    fun γ l => hMa ⟨γ, l⟩ M (le_trans (hMb ⟨γ, l⟩) hMb')
  set h := p ^ M with hh
  have hpR : p ∈ R := hd.p_mem.1
  have hhR : h ∈ R := R.pow_mem hpR M
  have hhu : IsUnitIn η.R h := ExtensionFixing.isUnitIn_pow hd.p_unit M
  have ht0 : 0 < η.v h := by
    rcases (η.nonneg h).lt_or_eq with h1 | h1
    · exact h1
    · exact absurd ((η.supp h hhu.1).1 h1.symm) (not_not.2 hhu)
  have ht1 : η.v h ≤ 1 := (hd.cen.2 h hhR).1
  obtain ⟨cap, m₀, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := exists_pos_bounds_of_pos_of_le_one ht0 ht1 hIn.D_ge
  have hxu : ∀ i, IsUnitIn η.R (τ.x i) := isUnitIn_boundaryCoord_of_isUnitIn hR τ hIn.belowτ hd.loc.1 hd.p_unit
  have hm7 : m₀ < η.v h ^ 2 := c7
  obtain ⟨η₁, hpush, hcen, hfix, heq, hnfix, hfixP⟩ := hBallGaussPointProperties.ex τ q R h m₀ hIn.ball hxu hIn.belowτ.1 hd.pt
    hd.cen hhR hhu hkq c5 hm7
  have hnf' : ∀ m', m₀ < m' → ¬ IsInvariantUnderPolydisc η₁ (fun _ => m') q := hnfix hd.loc (hnf m₀ c5)
  have hE : IsMaximalFixingPush η R P q h m₀ η₁ := ⟨hpush.1, hpush, hcen, hfix, heq, hnf',
    fun q' hq' => hfixP q'.τ q'.id0 (hd.fam q' hq').choose_spec.isInvariantUnderUnitPolydisc (hIn.kept q' hq')⟩
  refine ⟨M, cap, m₀, η₁, hM1, ht0, ht1, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩, hkq, hka, hE, fun γ => ?_, hdτ, hdσ⟩
  by_contra hcon
  push Not at hcon
  set r := 2 * m₀ / η.v h ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  obtain ⟨⟨qg, hqg, -⟩, -⟩ := hR.ball (σ γ)
  have hAx := hAC qg (σ γ).coord (σ γ).isMultiplicative (α γ) hqg (fun l => ⟨(hIn.axis γ l).1, (hIn.axis γ l).2.2⟩)
  have hfg : IsInvariantUnderPolydisc η₁ (fun _ => r) qg := hAx.2.1 η₁ (fun _ => r) (fun _ => hr0) hcon
  have hη₁h : η₁.v h = η.v h := heq h hhR hhu.2.1 (by rw [div_self hhu.2.1]; exact R.one_mem)
  have hxR : ∀ i, (σ γ).coord i ∈ R ∧ ((σ γ).isMultiplicative i = true → h / (σ γ).coord i ∈ R) := by
    intro i
    exact ⟨(hIn.below γ).1 (coord_mem_ring _ i), hdσ γ i⟩
  have hu1 : IsUnitIn η₁.R h := by rw [hpush.1]; exact ExtensionFixing.isUnitIn_top hhu.2.1
  have hr' : 2 * m₀ ≤ r * η₁.v h ^ 2 := by
    rw [hη₁h, hr]; field_simp; rfl
  have hfq := hBallGaussPointProperties.cmp η₁ qg (σ γ).coord (σ γ).isMultiplicative q R h r (2 * m₀) hqg hIn.ball.1 hcen hhR hu1 hxR hkq (by positivity) c8
    hr' hfg
  exact hnf' (2 * m₀) (by linarith) hfq

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
