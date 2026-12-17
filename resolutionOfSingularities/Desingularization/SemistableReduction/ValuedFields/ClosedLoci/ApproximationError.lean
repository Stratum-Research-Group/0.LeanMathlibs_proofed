import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AdmissibleMaps
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {Δ : Set (Fin j → series j P)} {ρ : ℝ}

lemma map_id_zero : point (identity : Fin j → series j P) 0 = 0 := by
  rw [map_zero]; funext m; simp [identity]

lemma approximation_error_le (hΔ : FreeFiniteAction Δ ρ) {δ : Fin j → series j P} (hδ : δ ∈ Δ) {R : ℝ} (hR0 : 0 ≤ R)
    (hR1 : R ≤ 1) (hρ0 : 0 ≤ ρ) {y : Fin j → P} (hyD : IsInDomain y) (hy : ∀ m, ‖y m‖ ≤ R) (m : Fin j) :
    ‖evalAt y (δ m) - y m - constantCoeff (δ m)‖ ≤ ρ * R := by
  set c := constantCoeff (δ m) with hc
  set g : series j P := δ m - X m - C c with hg
  have hδb : IsBounded (δ m) := hasBoundedCoeffs_of_hasIntegralCoeffs ((hΔ.aut δ hδ).1.1 m).1
  have hD : IsBounded (δ m - X m) := hasBoundedCoeffs_sub hδb (hasBoundedCoeffs_X m)
  have hgb : IsBounded g := hasBoundedCoeffs_sub hD (hasBoundedCoeffs_C c)
  have hfil : filtration R ρ 1 g := by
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
      exact (norm_coeff_le_supNorm hD J).trans ((hΔ.aut δ hδ).2 m)
  have hev : evalAt y (δ m) = y m + c + evalAt y g := by
    have e : δ m = (X m + C c) + g := by rw [hg]; ring
    rw [e, eval_add hyD (hasBoundedCoeffs_add (hasBoundedCoeffs_X m) (hasBoundedCoeffs_C c)) hgb,
      eval_add hyD (hasBoundedCoeffs_X m) (hasBoundedCoeffs_C c), eval_X, eval_C]
  rw [hev, show y m + c + evalAt y g - y m - c = evalAt y g by ring]
  simpa using norm_evalAt_of_mem_filtration hR0 hR1 hy hρ0 hfil

lemma norm_coeff_le (hΔ : FreeFiniteAction Δ ρ) {δ : Fin j → series j P} (hδ : δ ∈ Δ) (m : Fin j) :
    0 ≤ ρ := (supNorm_nonneg _).trans ((hΔ.aut δ hδ).2 m)

theorem natCast_eq_zero_of_pow (hΔ : FreeFiniteAction Δ ρ) (hρ : ρ < 1) (x : Δ) (n : ℕ)
    (hx : letI := group hΔ; x ≠ 1) (hn : letI := group hΔ; x ^ n = 1)
    (htriv : ∀ n : ℕ, (n : P) ≠ 0 → ‖(n : P)‖ = 1) : (n : P) = 0 := by
  letI := group hΔ
  set π : Fin j → P := fun m => constantCoeff (x.1 m) with hπ
  have hne : ∃ m, π m ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    apply Subtype.ext
    rw [valuation_one]
    exact hΔ.free x.1 x.2 h
  obtain ⟨m₁, hm₁⟩ := hne
  haveI : Nonempty (Fin j) := ⟨m₁⟩
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun m => ‖π m‖
  set R := ‖π a₀‖ with hR
  have hRpos : 0 < R := lt_of_lt_of_le (norm_pos_iff.2 hm₁) (ha₀ m₁)
  have hρ0 : 0 ≤ ρ := norm_coeff_le hΔ x.2 m₁
  have hR1 : R < 1 := by
    have := (hΔ.aut x.1 x.2).1.1 a₀
    exact this.2
  have hπR : ∀ m, ‖π m‖ ≤ R := ha₀
  have hρR : ρ * R ≤ R := by nlinarith
  have key : ∀ t : ℕ, (∀ m, ‖point (x ^ t).1 0 m‖ ≤ R) ∧
      ‖point (x ^ t).1 0 a₀ - (t : P) * π a₀‖ ≤ ρ * R := by
    intro t
    induction t with
    | zero =>
      rw [pow_zero, valuation_one, map_id_zero]
      refine ⟨fun m => by simp [hRpos.le], by simp; positivity⟩
    | succ t ih =>
      rw [map_pow]
      set y := point (x ^ t).1 0 with hy
      have hyD : IsInDomain y := fun m => (ih.1 m).trans_lt hR1
      have he := fun m => approximation_error_le hΔ x.2 hRpos.le hR1.le hρ0 hyD ih.1 m
      refine ⟨fun m => ?_, ?_⟩
      · show ‖evalAt y (x.1 m)‖ ≤ R
        have e : evalAt y (x.1 m) = y m + π m + (evalAt y (x.1 m) - y m - π m) := by ring
        rw [e]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (ih.1 m) (hπR m))) ((he m).trans hρR))
      · show ‖evalAt y (x.1 a₀) - ((t + 1 : ℕ) : P) * π a₀‖ ≤ ρ * R
        have e : evalAt y (x.1 a₀) - ((t + 1 : ℕ) : P) * π a₀ =
            (y a₀ - (t : P) * π a₀) + (evalAt y (x.1 a₀) - y a₀ - π a₀) := by
          push_cast; ring
        rw [e]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih.2 (he a₀))
  have hn' := (key n).2
  rw [hn, valuation_one, map_id_zero] at hn'
  by_contra hne0
  have : ‖(0 : Fin j → P) a₀ - (n : P) * π a₀‖ = R := by
    simp [norm_mul, htriv n hne0, hR]
  rw [this] at hn'
  have : ρ * R < R := by nlinarith
  linarith

theorem card_eq_pow (hΔ : FreeFiniteAction Δ ρ) (hρ : ρ < 1) {p : ℕ} [Fact p.Prime] [CharP P p]
    (htriv : ∀ n : ℕ, (n : P) ≠ 0 → ‖(n : P)‖ = 1) : ∃ N : ℕ, Nat.card Δ = p ^ N := by
  letI := group hΔ
  haveI : Finite Δ := hΔ.fin.to_subtype
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {d} hd hdvd => ?_⟩
  haveI := Fact.mk hd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' d hdvd
  have h1 : x ≠ 1 := by
    intro h; rw [h, orderOf_one] at hx; exact hd.one_lt.ne hx
  have h2 : x ^ d = 1 := hx ▸ pow_orderOf_eq_one x
  have h3 := natCast_eq_zero_of_pow hΔ hρ x d h1 h2 htriv
  rw [CharP.cast_eq_zero_iff P p] at h3
  exact ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hd).1 h3).symm

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction
