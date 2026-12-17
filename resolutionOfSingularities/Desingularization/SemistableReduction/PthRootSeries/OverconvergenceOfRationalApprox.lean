import Desingularization.SemistableReduction.PthRootSeries.PolynomialClosureEvalMem
open Filter Polynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PolynomialClosureGaussPoint

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [IsAlgClosed P] [CompleteSpace P]
  [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {ι : P →+* Q}

theorem isGaussPoint_of_pow_eq (hι : ∀ x, ‖ι x‖ = ‖x‖) {p : ℕ} [Fact p.Prime] [CharP Q p] {b₀ T : Q} {e : ℕ}
    (hTb : T ^ p ^ e = b₀) (hb₀ : ∀ c : P, ‖c‖ ≤ 1 → ‖b₀ - ι c‖ = 1) : IsGaussPoint ι T := by
  intro c hc
  have hq0 : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h1 : ‖T - ι c‖ ^ p ^ e = 1 := by
    rw [← norm_pow, sub_pow_char_pow, hTb, ← map_pow]
    exact hb₀ _ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq0).1 h1

theorem isOverconvergent_of_rational_approx (hι : ∀ x, ‖ι x‖ = ‖x‖) (hP : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    {p : ℕ} [Fact p.Prime] [CharP Q p]
    {j : ℕ} (β : Fin j → MvPowerSeries (Fin j) P) (i : Fin j) (lam : P)
    (φ : Fin j → MvPowerSeries (Option (Fin j)) P) {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ m I, ‖MvPowerSeries.coeff I (β m)‖ ≤ B) (hlam : ‖lam‖ ≤ B) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    (hinjQ : ∀ x x' : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x' →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map ι (β m)) = Desingularization.NonarchimedeanAnalysis.evalTsum x' (MvPowerSeries.map ι (β m))) → x = x')
    (hflowQ : ∀ w : Option (Fin j) → Q, (∀ o, ‖w o‖ < 1) →
      (∀ l, ‖Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map ι (φ l))‖ < 1) ∧
      ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map ι (φ l))) (MvPowerSeries.map ι (β m)) =
        Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => w (some l)) (MvPowerSeries.map ι (β m)) + if m = i then ι lam * w none else 0)
    (hφ : ∀ l I, ‖MvPowerSeries.coeff I (φ l)‖ ≤ 1) (b₀ : Q)
    (hb₀ : ∀ c : P, ‖c‖ ≤ 1 → ‖b₀ - ι c‖ = 1) (a : Fin j → Q) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    (hsol : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map ι (β m)) =
      ι (MvPowerSeries.constantCoeff (β m)) + if m = i then ι lam * b₀ else 0)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (e : ℕ) (T : Q) (G : Fin j → P[X]) (H : P[X]),
      T ^ p ^ e = b₀ ∧ H.eval₂ ι T ≠ 0 ∧ ∀ m, ‖a m - (G m).eval₂ ι T / H.eval₂ ι T‖ ≤ ε)
    (hfin : ∀ ρ₀ : ℝ, 0 ≤ ρ₀ → ρ₀ < 1 → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (T : Q), IsGaussPoint ι T → ∀ (q : ℕ), 1 ≤ q →
      ∀ (a : Fin j → Q), (∀ m, ‖a m‖ ≤ ρ₀) → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map ι (β m)) =
        ι (MvPowerSeries.constantCoeff (β m)) + if m = i then ι lam * T ^ q else 0) →
      ∀ (G : Fin j → P[X]) (H : P[X]), H ≠ 0 → (∀ z ∈ H.roots, 1 < ‖z‖) →
        (∀ m, ‖a m - (G m).eval₂ ι T / H.eval₂ ι T‖ ≤ ε₀) → Desingularization.SemistableReduction.ArtinSchreierDiscs.IsOverconvergent φ) :
    Desingularization.SemistableReduction.ArtinSchreierDiscs.IsOverconvergent φ := by
  classical
  obtain ⟨ρa, hρa0, hρa1, hρa⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  set ρ₀ := (1 + ρa) / 2 with hρ₀
  have hρ₀0 : 0 < ρ₀ := by rw [hρ₀]; linarith
  have hρ₀1 : ρ₀ < 1 := by rw [hρ₀]; linarith
  have haρ : ∀ m, ‖a m‖ ≤ ρ₀ := fun m => (hρa m).trans (by rw [hρ₀]; linarith)
  obtain ⟨π₂, hπ₂⟩ := hP ((1 + ρ₀) / 2) (by linarith)
  have hπ₂1 : ‖π₂‖ < 1 := by rw [hπ₂]; linarith
  have hρπ : ρ₀ < ‖π₂‖ := by rw [hπ₂]; linarith
  have hρ₂0 : 0 < ‖π₂‖ := by linarith
  have hπ₂0 : π₂ ≠ 0 := norm_pos_iff.1 hρ₂0
  obtain ⟨ε₀, hε₀, hfin'⟩ := hfin ρ₀ hρ₀0.le hρ₀1
  set J := ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ with hJdef
  have hJ0 : 0 < J := norm_pos_iff.2 hJ.1
  set L := B ^ j / (‖π₂‖ ^ j * J) with hL
  have hL0 : 0 < L := by positivity
  have hB0 : 0 < B := by linarith
  set ε := min (min ρ₀ ε₀) (min (ε₀ / (2 * B * L)) (min (‖π₂‖ / (2 * B * L)) (‖π₂‖ / (4 * B ^ 2 * L ^ 2))))
    with hεdef
  have hε0 : 0 < ε := by
    simp only [hεdef, lt_min_iff]; refine ⟨⟨hρ₀0, hε₀⟩, by positivity, by positivity, by positivity⟩
  have hε1 : ε ≤ ρ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ ε₀ / (2 * B * L) := (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : ε ≤ ‖π₂‖ / (2 * B * L) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε5 : ε ≤ ‖π₂‖ / (4 * B ^ 2 * L ^ 2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hL1 : L * (2 * B * ε / ‖π₂‖) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hε4
    rw [mul_div_assoc', div_le_one hρ₂0]; nlinarith
  have hL2 : B * L ^ 2 * (2 * B * ε / ‖π₂‖) ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hε5
    rw [mul_div_assoc', div_le_iff₀ hρ₂0]; nlinarith
  have hbd : ‖π₂‖ * (L * (2 * B * ε / ‖π₂‖)) ≤ ε₀ := by
    have : ‖π₂‖ * (L * (2 * B * ε / ‖π₂‖)) = 2 * B * L * ε := by field_simp
    rw [this]
    rw [le_div_iff₀ (by positivity)] at hε3; linarith
  obtain ⟨e, T, G, H, hTb, hEvalDenomNeZero, happ⟩ := happrox ε hε0
  have hT : IsGaussPoint ι T := isGaussPoint_of_pow_eq hι hTb hb₀
  have hH : H ≠ 0 := by rintro rfl; exact hEvalDenomNeZero (by simp)
  have hsolY : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map ι (β m)) = (targetPolynomial β i lam (p ^ e) m).eval₂ ι T := by
    intro m; rw [hsol m, targetPolynomial_eval₂, hTb]
  obtain ⟨G', H', hH', hroots, hclose⟩ := exists_approx_roots_norm_gt_one hι hT G H hH (δ := ‖π₂‖ * (L * (2 * B * ε / ‖π₂‖)))
    (by positivity) (fun c hc Q₁ H₂ G₁ G₂ hdec => norm_eval₂_div_le_of_residueClassDecomposition hι hP hT (e := e) β i lam φ hB1 hB hlam hJ
      hinjQ hflowQ hφ hπ₂0 hπ₂1 hρπ a haρ hsolY G H hH hε0 happ hε1 hL1 hL2 hc hdec)
  refine hfin' T hT (p ^ e) (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos) a haρ
    (fun m => by rw [hsol m, hTb]) G' H' hH' hroots fun m => ?_
  have e1 : a m - (G' m).eval₂ ι T / H'.eval₂ ι T = (a m - (G m).eval₂ ι T / H.eval₂ ι T) +
      ((G m).eval₂ ι T / H.eval₂ ι T - (G' m).eval₂ ι T / H'.eval₂ ι T) := by ring
  rw [e1]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((happ m).trans hε2) ((hclose m).trans hbd))

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.PolynomialClosureGaussPoint
