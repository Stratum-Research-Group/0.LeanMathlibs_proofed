import Desingularization.SemistableReduction.PthRootSeries.DistinguishedCoordPow
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
  [Infinite P] {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}

lemma add_two_le_pow_succ (l : ℕ) : l + 2 ≤ p ^ (l + 1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction l with
  | zero => simpa using hp2
  | succ l ih =>
    calc l + 1 + 2 ≤ 2 * (l + 2) := by omega
      _ ≤ p * p ^ (l + 1) := Nat.mul_le_mul hp2 ih
      _ = p ^ (l + 1 + 1) := by ring

variable (H : TaylorMapHypotheses β T p) (i : Fin j) (N₀ : ℕ) (L : LevelCoordinates T i p N₀) (hst : StableNormBound T i p N₀ L.κ)
include H hst

lemma exists_eq_add_distinguished_coord_pow_mul (l : ℕ) (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hx : x ∈ integralLevelSubring T i p (N₀ + l)) :
    ∃ c r : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, c ∈ integralLevelSubring T i p (N₀ + (l + 1)) ∧ r ∈ integralLevelSubring T i p (N₀ + l) ∧
      x = c + L.e L.m₀ ^ p ^ l * r := by
  haveI : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p := mvPowerSeries_charP p
  obtain ⟨c, r, hc, hdc, hr, hx'⟩ := exists_eq_add_mul_of_deriv_eq_one (integralLevelSubring T i p (N₀ + l))
    (normalizedIterDeriv T i p (N₀ + l) (L.κ ^ p ^ l)) (normalizedIterDeriv_mem_integralLevelSubring _ _ H.isTaylor H.uniq (norm_coeff_hasseDerivAlong_le_normalizingConstant_pow H i N₀ L hst l))
    (fun x hx y hy => normalizedIterDeriv_mul _ _ H.isTaylor x y hx hy) (fun x _ => normalizedIterDeriv_iterate_p_eq_zero _ _ H.isTaylor H.uniq x) _
    (distinguished_coord_pow_mem_integralLevelSubring H i N₀ L hst l) (normalizedIterDeriv_distinguished_coord_pow H i N₀ L hst l) x hx
  exact ⟨c, r, mem_integralLevelSubring_succ_of_normalizedIterDeriv_eq_zero H i N₀ L hst l c hc hdc, hr, hx'⟩

theorem exists_add_distinguished_coord_mul_mem_forall_level (W : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hW : W ∈ integralLevelSubring T i p (N₀ + 1)) :
    ∃ t : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, t ∈ integralLevelSubring T i p N₀ ∧ ∀ l, W + L.e L.m₀ * t ∈ integralLevelSubring T i p (N₀ + l) := by
  classical
  have hp := (Fact.out : p.Prime)
  set Hh := L.e L.m₀ with hHh
  have hH0 : constantCoeff Hh = 0 := (L.crd.1.1 L.m₀).2
  have hHmem : Hh ∈ integralLevelSubring T i p N₀ := isIntegralInLevel_of_isIntegralCoordinateSystem L.crd L.m₀
  choose! cF rF hcF hrF hxF using exists_eq_add_distinguished_coord_pow_mul H i N₀ L hst
  let w : ℕ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun l => Nat.rec W (fun l x => cF (l + 1) x) l
  have hws : ∀ l, w (l + 1) = cF (l + 1) (w l) := fun l => rfl
  have hwmem : ∀ l, w l ∈ integralLevelSubring T i p (N₀ + (l + 1)) := by
    intro l
    induction l with
    | zero => exact hW
    | succ l ih => rw [hws]; exact hcF (l + 1) (w l) ih
  have hwrel : ∀ l, w l = w (l + 1) + Hh ^ p ^ (l + 1) * rF (l + 1) (w l) := fun l => by
    rw [hws]; exact hxF (l + 1) (w l) (hwmem l)
  let tt : ℕ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun l => -(Hh ^ (p ^ (l + 1) - 1) * rF (l + 1) (w l))
  have hpow : ∀ l, Hh ^ p ^ (l + 1) = Hh * Hh ^ (p ^ (l + 1) - 1) := fun l => by
    rw [← pow_succ']; congr 1; have := add_two_le_pow_succ (p := p) l; omega
  have hstep : ∀ l, w (l + 1) = w l + Hh * tt l := fun l => by
    have h := hwrel l
    rw [hpow] at h
    simp only [tt]
    linear_combination (-1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * h
  let TT : ℕ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun l => ∑ k ∈ Finset.range l, tt k
  have hwT : ∀ l, w l = W + Hh * TT l := by
    intro l
    induction l with
    | zero => simp [TT, w]
    | succ l ih => rw [hstep, ih]; simp only [TT, Finset.sum_range_succ]; ring
  have httmem : ∀ l, tt l ∈ integralLevelSubring T i p N₀ := fun l =>
    (integralLevelSubring T i p N₀).neg_mem ((integralLevelSubring T i p N₀).mul_mem ((integralLevelSubring T i p N₀).pow_mem hHmem _)
      (mem_integralLevelSubring_base_of_mem_add H i N₀ L hst (l + 1) _ (hrF (l + 1) (w l) (hwmem l))))
  have hTTmem : ∀ l, TT l ∈ integralLevelSubring T i p N₀ := fun l =>
    (integralLevelSubring T i p N₀).sum_mem (fun k _ => httmem k)
  have httord : ∀ l, ∀ I : Fin j →₀ ℕ, I.degree < l → coeff I (tt l) = 0 := by
    intro l I hI
    simp only [tt, map_neg, neg_eq_zero]
    apply coeff_pow_mul_eq_zero_of_degree_lt hH0
    have := add_two_le_pow_succ (p := p) l
    omega
  obtain ⟨t, ht⟩ := exists_degreewise_limit TT (fun l I hI => by
    simp only [TT, Finset.sum_range_succ, add_sub_cancel_left]; exact httord l I hI)
  have htmem : t ∈ integralLevelSubring T i p N₀ :=
    ⟨isIntegral_of_degreewise_limit t TT (fun l => (hTTmem l).1) ht,
      isKilledByHasseDerivs_of_degreewise_limit T H.isTaylor.1 i _ t TT (fun l => (hTTmem l).2) ht⟩
  refine ⟨t, htmem, fun l => ⟨coeffsNormLeOne_add hW.1 (CoeffsNormLeOneSubstitution.coeffsNormLeOne_mul hHmem.1 htmem.1), ?_⟩⟩
  apply isKilledByHasseDerivs_of_degreewise_limit T H.isTaylor.1 i _ _ (fun k => w (l + k))
  · intro k
    exact isKilledByHasseDerivs_mono i (Nat.pow_le_pow_right hp.pos (by omega)) (hwmem (l + k)).2
  · intro k I hI
    show coeff I (W + Hh * t - w (l + k)) = 0
    rw [hwT, show W + Hh * t - (W + Hh * TT (l + k)) = Hh * t - Hh * TT (l + k) by ring]
    exact degreewise_limit_mul_left Hh t TT ht (l + k) I (by omega)
end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong
