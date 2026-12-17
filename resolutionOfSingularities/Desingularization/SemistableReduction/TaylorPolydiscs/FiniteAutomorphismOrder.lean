import Desingularization.SemistableReduction.TaylorPolydiscs.OpenDiscTupleGroup
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.SubstitutionGroup

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {ρ : ℝ}

lemma pointMap_idTuple_zero : pointMap (idTuple : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) 0 = 0 := by
  rw [pointMap_zero]; funext m; simp [idTuple]

lemma norm_evalAt_sub_sub_constantCoeff_le (hΔ : IsFreeAutGroup Δ ρ) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : δ ∈ Δ) {R : ℝ} (hR0 : 0 ≤ R)
    (hR1 : R ≤ 1) (hρ0 : 0 ≤ ρ) {y : Fin j → P} (hyD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) (hy : ∀ m, ‖y m‖ ≤ R) (m : Fin j) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum y (δ m) - y m - constantCoeff (δ m)‖ ≤ ρ * R := by
  set c := constantCoeff (δ m) with hc
  set g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := δ m - X m - C c with hg
  have hδb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m) := isBounded_of_isIntegral ((hΔ.aut δ hδ).1.1 m).1
  have hD : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m - X m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hδb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
  have hgb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hD (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c)
  have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow R ρ 1 g := by
    intro J
    by_cases hJ : J = 0
    · subst hJ
      have : coeff (0 : Fin j →₀ ℕ) g = 0 := by
        rw [hg, coeff_zero_eq_constantCoeff_apply]; simp [hc]
      rw [this, norm_zero]; positivity
    · have hdeg : 1 - J.degree = 0 := by
        have : J.degree ≠ 0 := by
          intro h0; exact hJ ((Finsupp.degree_eq_zero_iff J).1 h0)
        omega
      rw [hdeg, pow_zero, mul_one]
      have : coeff J g = coeff J (δ m - X m) := by
        rw [hg, map_sub, coeff_C, if_neg hJ, sub_zero]
      rw [this]
      exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hD J).trans ((hΔ.aut δ hδ).2 m)
  have hev : Desingularization.NonarchimedeanAnalysis.evalTsum y (δ m) = y m + c + Desingularization.NonarchimedeanAnalysis.evalTsum y g := by
    have e : δ m = (X m + C c) + g := by rw [hg]; ring
    rw [e, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hyD (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c)) hgb,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hyD (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  rw [hev, show y m + c + Desingularization.NonarchimedeanAnalysis.evalTsum y g - y m - c = Desingularization.NonarchimedeanAnalysis.evalTsum y g by ring]
  simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hR0 hR1 hy hρ0 hfil

lemma radius_nonneg_of_mem (hΔ : IsFreeAutGroup Δ ρ) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : δ ∈ Δ) (m : Fin j) :
    0 ≤ ρ := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _).trans ((hΔ.aut δ hδ).2 m)

theorem natCast_eq_zero_of_pow_eq_one (hΔ : IsFreeAutGroup Δ ρ) (hρ : ρ < 1) (x : Δ) (n : ℕ)
    (hx : letI := compGroup hΔ; x ≠ 1) (hn : letI := compGroup hΔ; x ^ n = 1)
    (htriv : ∀ n : ℕ, (n : P) ≠ 0 → ‖(n : P)‖ = 1) : (n : P) = 0 := by
  letI := compGroup hΔ
  set π : Fin j → P := fun m => constantCoeff (x.1 m) with hπ
  have hne : ∃ m, π m ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    apply Subtype.ext
    rw [val_one]
    exact hΔ.free x.1 x.2 h
  obtain ⟨m₁, hm₁⟩ := hne
  haveI : Nonempty (Fin j) := ⟨m₁⟩
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun m => ‖π m‖
  set R := ‖π a₀‖ with hR
  have hRpos : 0 < R := lt_of_lt_of_le (norm_pos_iff.2 hm₁) (ha₀ m₁)
  have hρ0 : 0 ≤ ρ := radius_nonneg_of_mem hΔ x.2 m₁
  have hR1 : R < 1 := by
    have := (hΔ.aut x.1 x.2).1.1 a₀
    exact this.2
  have hπR : ∀ m, ‖π m‖ ≤ R := ha₀
  have hρR : ρ * R ≤ R := by nlinarith
  have key : ∀ t : ℕ, (∀ m, ‖pointMap (x ^ t).1 0 m‖ ≤ R) ∧
      ‖pointMap (x ^ t).1 0 a₀ - (t : P) * π a₀‖ ≤ ρ * R := by
    intro t
    induction t with
    | zero =>
      rw [pow_zero, val_one, pointMap_idTuple_zero]
      refine ⟨fun m => by simp [hRpos.le], by simp; positivity⟩
    | succ t ih =>
      rw [pointMap_pow]
      set y := pointMap (x ^ t).1 0 with hy
      have hyD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y := fun m => (ih.1 m).trans_lt hR1
      have he := fun m => norm_evalAt_sub_sub_constantCoeff_le hΔ x.2 hRpos.le hR1.le hρ0 hyD ih.1 m
      refine ⟨fun m => ?_, ?_⟩
      · show ‖Desingularization.NonarchimedeanAnalysis.evalTsum y (x.1 m)‖ ≤ R
        have e : Desingularization.NonarchimedeanAnalysis.evalTsum y (x.1 m) = y m + π m + (Desingularization.NonarchimedeanAnalysis.evalTsum y (x.1 m) - y m - π m) := by ring
        rw [e]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (ih.1 m) (hπR m))) ((he m).trans hρR))
      · show ‖Desingularization.NonarchimedeanAnalysis.evalTsum y (x.1 a₀) - ((t + 1 : ℕ) : P) * π a₀‖ ≤ ρ * R
        have e : Desingularization.NonarchimedeanAnalysis.evalTsum y (x.1 a₀) - ((t + 1 : ℕ) : P) * π a₀ =
            (y a₀ - (t : P) * π a₀) + (Desingularization.NonarchimedeanAnalysis.evalTsum y (x.1 a₀) - y a₀ - π a₀) := by
          push_cast; ring
        rw [e]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih.2 (he a₀))
  have hn' := (key n).2
  rw [hn, val_one, pointMap_idTuple_zero] at hn'
  by_contra hne0
  have : ‖(0 : Fin j → P) a₀ - (n : P) * π a₀‖ = R := by
    simp [norm_mul, htriv n hne0, hR]
  rw [this] at hn'
  have : ρ * R < R := by nlinarith
  linarith

theorem card_eq_prime_pow (hΔ : IsFreeAutGroup Δ ρ) (hρ : ρ < 1) {p : ℕ} [Fact p.Prime] [CharP P p]
    (htriv : ∀ n : ℕ, (n : P) ≠ 0 → ‖(n : P)‖ = 1) : ∃ N : ℕ, Nat.card Δ = p ^ N := by
  letI := compGroup hΔ
  haveI : Finite Δ := hΔ.fin.to_subtype
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {d} hd hdvd => ?_⟩
  haveI := Fact.mk hd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' d hdvd
  have h1 : x ≠ 1 := by
    intro h; rw [h, orderOf_one] at hx; exact hd.one_lt.ne hx
  have h2 : x ^ d = 1 := hx ▸ pow_orderOf_eq_one x
  have h3 := natCast_eq_zero_of_pow_eq_one hΔ hρ x d h1 h2 htriv
  rw [CharP.cast_eq_zero_iff P p] at h3
  exact ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hd).1 h3).symm

end

end Desingularization.SemistableReduction.UniversalPolydiscs.SubstitutionGroup
