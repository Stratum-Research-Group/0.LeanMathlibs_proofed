import Desingularization.SemistableReduction.PthRootSeries.IntegralLevelSubring
import Desingularization.SemistableReduction.PthRootSeries.ZeroAtVar
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
  [Infinite P] {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}

def StableNormBound (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (p N₀ : ℕ) (κ : P) : Prop :=
  ∀ l, ∀ f, IsIntegralInLevel T i p (N₀ + l) f → ∀ I, ‖coeff I (hasseDerivAlong T i (p ^ (N₀ + l)) f)‖ ≤ ‖κ‖ ^ (p ^ l)

lemma coeff_pow_mul_eq_zero_of_degree_lt {H : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hH : constantCoeff H = 0) (n : ℕ) (r : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (I : Fin j →₀ ℕ) (hI : I.degree < n) : coeff I (H ^ n * r) = 0 := by
  apply coeff_of_lt_order
  have h1 : (n : ℕ∞) ≤ (H ^ n).order := le_order_pow_of_constantCoeff_eq_zero n hH
  have h2 := le_order_mul (f := H ^ n) (g := r)
  calc (I.degree : ℕ∞) < n := by exact_mod_cast hI
    _ ≤ (H ^ n).order := h1
    _ ≤ (H ^ n).order + r.order := le_self_add
    _ ≤ (H ^ n * r).order := h2

variable (H : TaylorMapHypotheses β T p) (i : Fin j) (N₀ : ℕ) (L : LevelCoordinates T i p N₀) (hst : StableNormBound T i p N₀ L.κ)
include H hst

lemma distinguished_coord_pow_mem_integralLevelSubring (l : ℕ) : L.e L.m₀ ^ p ^ l ∈ integralLevelSubring T i p (N₀ + l) := by
  induction l with
  | zero => rw [pow_zero, pow_one, add_zero]; exact isIntegralInLevel_of_isIntegralCoordinateSystem L.crd L.m₀
  | succ l ih =>
    rw [pow_succ, pow_mul]
    refine ⟨CoeffsNormLeOneSubstitution.coeffsNormLeOne_pow ih.1 _, ?_⟩
    show IsKilledByHasseDerivs T i (p ^ (N₀ + (l + 1))) _
    rw [← add_assoc]
    exact isKilledByHasseDerivs_pow_char i _ _ ih.2

lemma hasseDerivAlong_distinguished_coord_pow (l : ℕ) : hasseDerivAlong T i (p ^ (N₀ + l)) (L.e L.m₀ ^ p ^ l) = C (L.κ ^ p ^ l) := by
  rw [pow_add, mul_comm, hasseDerivAlong_pow_char_pow, L.hH, map_pow]

lemma normalizingConstant_pow_ne_zero (l : ℕ) : L.κ ^ p ^ l ≠ 0 := pow_ne_zero _ L.hκ

lemma norm_coeff_hasseDerivAlong_le_normalizingConstant_pow (l : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hf : IsIntegralInLevel T i p (N₀ + l) f) (I : Fin j →₀ ℕ) :
    ‖coeff I (hasseDerivAlong T i (p ^ (N₀ + l)) f)‖ ≤ ‖L.κ ^ p ^ l‖ := by
  rw [norm_pow]; exact hst l f hf I

lemma normalizedIterDeriv_distinguished_coord_pow (l : ℕ) : normalizedIterDeriv T i p (N₀ + l) (L.κ ^ p ^ l) (L.e L.m₀ ^ p ^ l) = 1 := by
  rw [normalizedIterDeriv_apply, hasseDerivAlong_distinguished_coord_pow H i N₀ L hst, smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ (normalizingConstant_pow_ne_zero H i N₀ L hst l),
    map_one]

lemma mem_integralLevelSubring_succ_of_normalizedIterDeriv_eq_zero (l : ℕ) (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hx : x ∈ integralLevelSubring T i p (N₀ + l))
    (hd : normalizedIterDeriv T i p (N₀ + l) (L.κ ^ p ^ l) x = 0) : x ∈ integralLevelSubring T i p (N₀ + (l + 1)) := by
  refine ⟨hx.1, ?_⟩
  rw [← add_assoc]
  refine isKilledByHasseDerivs_succ_of_hasseDerivAlong_eq_zero H.isTaylor H.uniq i _ x hx.2 ?_
  rw [normalizedIterDeriv_apply] at hd
  exact (smul_eq_zero.1 hd).resolve_left (inv_ne_zero (normalizingConstant_pow_ne_zero H i N₀ L hst l))

lemma normalizedIterDeriv_eq_zero_of_mem_succ (l : ℕ) (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hx : x ∈ integralLevelSubring T i p (N₀ + (l + 1))) :
    normalizedIterDeriv T i p (N₀ + l) (L.κ ^ p ^ l) x = 0 := by
  rw [normalizedIterDeriv_apply, ← add_assoc] at *
  rw [(isKilledByHasseDerivs_of_char_pow_succ H.isTaylor H.uniq i _ x hx.2).2, smul_zero]

lemma mem_integralLevelSubring_base_of_mem_add (l : ℕ) (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hx : x ∈ integralLevelSubring T i p (N₀ + l)) : x ∈ integralLevelSubring T i p N₀ := by
  refine ⟨hx.1, isKilledByHasseDerivs_mono i ?_ hx.2⟩
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)

theorem eq_zero_of_forall_level_of_eq_distinguished_coord_mul (F s : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hF : ∀ l, IsIntegralInLevel T i p (N₀ + l) F) (hs : IsIntegralInLevel T i p N₀ s)
    (hFs : F = L.e L.m₀ * s) : F = 0 := by
  haveI : IsDomain (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := NoZeroDivisors.to_isDomain _
  haveI : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p := mvPowerSeries_charP p
  have key : ∀ l, ∃ s', s' ∈ integralLevelSubring T i p (N₀ + l) ∧ F = L.e L.m₀ ^ p ^ l * s' := by
    intro l
    induction l with
    | zero => exact ⟨s, hs, by simpa using hFs⟩
    | succ l ih =>
      obtain ⟨s', hs', hF'⟩ := ih
      have hd : normalizedIterDeriv T i p (N₀ + l) (L.κ ^ p ^ l) (L.e L.m₀ ^ p ^ l * s') = 0 := by
        rw [← hF']; exact normalizedIterDeriv_eq_zero_of_mem_succ H i N₀ L hst l F (hF (l + 1))
      obtain ⟨x', hx', hdx', heq⟩ := exists_mul_eq_pow_mul_of_deriv_mul_eq_zero (integralLevelSubring T i p (N₀ + l)) (normalizedIterDeriv T i p (N₀ + l) (L.κ ^ p ^ l))
        (normalizedIterDeriv_mem_integralLevelSubring _ _ H.isTaylor H.uniq (norm_coeff_hasseDerivAlong_le_normalizingConstant_pow H i N₀ L hst l)) (fun x hx y hy => normalizedIterDeriv_mul _ _ H.isTaylor x y hx hy)
        (fun x _ => normalizedIterDeriv_iterate_p_eq_zero _ _ H.isTaylor H.uniq x) _ (distinguished_coord_pow_mem_integralLevelSubring H i N₀ L hst l) (normalizedIterDeriv_distinguished_coord_pow H i N₀ L hst l) s' hs' hd
      refine ⟨x', mem_integralLevelSubring_succ_of_normalizedIterDeriv_eq_zero H i N₀ L hst l x' hx' hdx', ?_⟩
      rw [hF', heq, ← pow_mul, ← pow_succ]
  ext I
  obtain ⟨s', -, hF'⟩ := key (I.degree + 1)
  rw [hF', map_zero]
  apply coeff_pow_mul_eq_zero_of_degree_lt (L.crd.1.1 L.m₀).2
  calc I.degree < I.degree + 1 := Nat.lt_succ_self _
    _ < p ^ (I.degree + 1) := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong
