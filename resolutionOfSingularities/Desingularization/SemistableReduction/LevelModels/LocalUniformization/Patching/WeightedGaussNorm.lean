import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNormMultiplicative
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.FormalGroupLawGaussNorm
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNormMultiplicativity
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

section
variable {σ : Type} {R : Subalgebra vk.integer K} {ν : K → ℝ} {r : ℝ}

noncomputable def weightedGaussNorm (ν : K → ℝ) (r : ℝ) (F : MvPowerSeries σ K) : ℝ := ⨆ d, ν (coeff d F) * r ^ d.degree

lemma coeff_mul_pow_nonneg (h : IsBoundedMulSeminorm R ν) (hr0 : 0 ≤ r) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    0 ≤ ν (coeff d F) * r ^ d.degree := mul_nonneg (h.nonneg _) (pow_nonneg hr0 _)

lemma coeff_mul_pow_le_one {F : MvPowerSeries σ K} (h : IsBoundedMulSeminorm R ν) (hF : HasCoeffsIn R F) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (d : σ →₀ ℕ) :
    ν (coeff d F) * r ^ d.degree ≤ 1 :=
  mul_le_one₀ (h.le_one _ (hF d)) (pow_nonneg hr0 _) (pow_le_one₀ hr0 hr1)

lemma coeff_mul_pow_le_pow {F : MvPowerSeries σ K} (h : IsBoundedMulSeminorm R ν) (hF : HasCoeffsIn R F) (hr0 : 0 ≤ r) (d : σ →₀ ℕ) :
    ν (coeff d F) * r ^ d.degree ≤ r ^ d.degree := by
  calc ν (coeff d F) * r ^ d.degree ≤ 1 * r ^ d.degree :=
        mul_le_mul_of_nonneg_right (h.le_one _ (hF d)) (pow_nonneg hr0 _)
    _ = r ^ d.degree := one_mul _

lemma coeff_mul_pow_le_weightedGaussNorm_of_forall_le {F : MvPowerSeries σ K} {t : ℝ} (hb : ∀ d, ν (coeff d F) * r ^ d.degree ≤ t) (d : σ →₀ ℕ) :
    ν (coeff d F) * r ^ d.degree ≤ weightedGaussNorm ν r F :=
  le_ciSup (f := fun d => ν (coeff d F) * r ^ d.degree) ⟨t, by rintro _ ⟨d, rfl⟩; exact hb d⟩ d

lemma weightedGaussNorm_le_of_forall_le {F : MvPowerSeries σ K} {t : ℝ} (hb : ∀ d, ν (coeff d F) * r ^ d.degree ≤ t) :
    weightedGaussNorm ν r F ≤ t := ciSup_le hb

lemma coeff_mul_pow_le_weightedGaussNorm {F : MvPowerSeries σ K} (h : IsBoundedMulSeminorm R ν) (hF : HasCoeffsIn R F) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (d : σ →₀ ℕ) :
    ν (coeff d F) * r ^ d.degree ≤ weightedGaussNorm ν r F := coeff_mul_pow_le_weightedGaussNorm_of_forall_le (coeff_mul_pow_le_one h hF hr0 hr1) d

lemma weightedGaussNorm_nonneg {F : MvPowerSeries σ K} (h : IsBoundedMulSeminorm R ν) (hF : HasCoeffsIn R F) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ weightedGaussNorm ν r F := (coeff_mul_pow_nonneg h hr0 F 0).trans (coeff_mul_pow_le_weightedGaussNorm h hF hr0 hr1 0)

lemma weightedGaussNorm_le_one {F : MvPowerSeries σ K} (h : IsBoundedMulSeminorm R ν) (hF : HasCoeffsIn R F) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    weightedGaussNorm ν r F ≤ 1 := weightedGaussNorm_le_of_forall_le (coeff_mul_pow_le_one h hF hr0 hr1)

lemma exists_weightedGaussNorm_eq_coeff_mul_pow [Finite σ] {F : MvPowerSeries σ K} (h : IsBoundedMulSeminorm R ν) (hF : HasCoeffsIn R F) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ d₀, weightedGaussNorm ν r F = ν (coeff d₀ F) * r ^ d₀.degree := by
  classical
  set a : (σ →₀ ℕ) → ℝ := fun d => ν (coeff d F) * r ^ d.degree with ha
  suffices hs : ∃ d₀, ∀ d, a d ≤ a d₀ by
    obtain ⟨d₀, hd₀⟩ := hs
    exact ⟨d₀, le_antisymm (weightedGaussNorm_le_of_forall_le hd₀) (coeff_mul_pow_le_weightedGaussNorm h hF hr0 hr1.le d₀)⟩
  by_cases hz : ∀ d, a d ≤ 0
  · exact ⟨0, fun d => (hz d).trans (coeff_mul_pow_nonneg h hr0 F 0)⟩
  push Not at hz
  obtain ⟨d₁, hd₁⟩ := hz
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hd₁ hr1
  have hsmall : ∀ d, N ≤ d.degree → a d < a d₁ := fun d hd =>
    lt_of_le_of_lt ((coeff_mul_pow_le_pow h hF hr0 d).trans (pow_le_pow_of_le_one hr0 hr1.le hd)) hN
  have : Fintype σ := Fintype.ofFinite σ
  let M : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => N)
  have hin : ∀ d, d.degree < N → d ∈ Finset.Icc 0 M := by
    intro d hd
    rw [Finset.mem_Icc]
    refine ⟨zero_le, fun i => ?_⟩
    show d i ≤ N
    exact ((Finsupp.le_degree i d).trans hd.le)
  have hd₁N : d₁.degree < N := by
    by_contra hc; exact lt_irrefl _ (hsmall d₁ (not_lt.1 hc))
  obtain ⟨d₀, -, hd₀⟩ := Finset.exists_max_image (Finset.Icc 0 M) a ⟨d₁, hin d₁ hd₁N⟩
  refine ⟨d₀, fun d => ?_⟩
  by_cases hdN : d.degree < N
  · exact hd₀ d (hin d hdN)
  · exact (hsmall d (not_lt.1 hdN)).le.trans (hd₀ d₁ (hin d₁ hd₁N))

lemma exists_monomialOrder_min_weightedGaussNorm_eq [Finite σ] (m : MonomialOrder σ) {F : MvPowerSeries σ K} (h : IsBoundedMulSeminorm R ν) (hF : HasCoeffsIn R F)
    (hr0 : 0 ≤ r) (hr1 : r < 1) : ∃ d₀, ν (coeff d₀ F) * r ^ d₀.degree = weightedGaussNorm ν r F ∧
      ∀ d, m.toSyn d < m.toSyn d₀ → ν (coeff d F) * r ^ d.degree < weightedGaussNorm ν r F := by
  obtain ⟨d, hd⟩ := exists_weightedGaussNorm_eq_coeff_mul_pow h hF hr0 hr1
  have hwf : WellFounded (InvImage (· < ·) m.toSyn) := InvImage.wf _ wellFounded_lt
  obtain ⟨d₀, hd₀, hmin⟩ := hwf.has_min {d | ν (coeff d F) * r ^ d.degree = weightedGaussNorm ν r F} ⟨d, hd.symm⟩
  refine ⟨d₀, hd₀, fun d' hd' => lt_of_le_of_ne (coeff_mul_pow_le_weightedGaussNorm h hF hr0 hr1.le d') ?_⟩
  intro heq
  exact hmin d' heq hd'

end

section
variable {σ : Type} {R : Subalgebra vk.integer K} {ν : K → ℝ} {r : ℝ}

lemma weightedGaussNorm_one (F : MvPowerSeries σ K) : weightedGaussNorm ν 1 F = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.gaussNorm ν F := by
  simp [weightedGaussNorm, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.gaussNorm]

lemma coeff_mul_mul_pow_le_weightedGaussNorm_mul {F G : MvPowerSeries σ K} (h : IsBoundedMulSeminorm R ν) (hF : HasCoeffsIn R F) (hG : HasCoeffsIn R G) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (d : σ →₀ ℕ) :
    ν (coeff d (F * G)) * r ^ d.degree ≤ weightedGaussNorm ν r F * weightedGaussNorm ν r G := by
  classical
  have hA := weightedGaussNorm_nonneg h hF hr0 hr1
  have hB := weightedGaussNorm_nonneg h hG hr0 hr1
  rcases (pow_nonneg hr0 d.degree).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact mul_nonneg hA hB
  rw [← le_div_iff₀ hpos, coeff_mul]
  refine (sum_mem_and_map_sum_le h _ _ (div_nonneg (mul_nonneg hA hB) hpos.le) (fun p _ => R.mul_mem (hF p.1) (hG p.2)) ?_).2
  intro p hp
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [le_div_iff₀ hpos, h.mul _ (hF p.1) _ (hG p.2), ← hsum, map_add, pow_add]
  calc ν (coeff p.1 F) * ν (coeff p.2 G) * (r ^ p.1.degree * r ^ p.2.degree)
      = (ν (coeff p.1 F) * r ^ p.1.degree) * (ν (coeff p.2 G) * r ^ p.2.degree) := by ring
    _ ≤ weightedGaussNorm ν r F * weightedGaussNorm ν r G :=
      mul_le_mul (coeff_mul_pow_le_weightedGaussNorm h hF hr0 hr1 _) (coeff_mul_pow_le_weightedGaussNorm h hG hr0 hr1 _) (coeff_mul_pow_nonneg h hr0 G _) hA

lemma weightedGaussNorm_mul_of_monomialOrder [Finite σ] (m : MonomialOrder σ) {F G : MvPowerSeries σ K} (h : IsBoundedMulSeminorm R ν)
    (hF : HasCoeffsIn R F) (hG : HasCoeffsIn R G) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    weightedGaussNorm ν r (F * G) = weightedGaussNorm ν r F * weightedGaussNorm ν r G := by
  classical
  have hFG : HasCoeffsIn R (F * G) := hasCoeffsIn_mul h hF hG
  have hup := coeff_mul_mul_pow_le_weightedGaussNorm_mul h hF hG hr0 hr1.le
  apply le_antisymm (weightedGaussNorm_le_of_forall_le hup)
  have hA := weightedGaussNorm_nonneg h hF hr0 hr1.le
  have hB := weightedGaussNorm_nonneg h hG hr0 hr1.le
  rcases hA.eq_or_lt with h0 | hFpos
  · rw [← h0, zero_mul]; exact weightedGaussNorm_nonneg h hFG hr0 hr1.le
  rcases hB.eq_or_lt with h0 | hGpos
  · rw [← h0, mul_zero]; exact weightedGaussNorm_nonneg h hFG hr0 hr1.le
  obtain ⟨d₀, hd₀, hd₀min⟩ := exists_monomialOrder_min_weightedGaussNorm_eq m h hF hr0 hr1
  obtain ⟨e₀, he₀, he₀min⟩ := exists_monomialOrder_min_weightedGaussNorm_eq m h hG hr0 hr1
  set A := weightedGaussNorm ν r F with hAdef
  set B := weightedGaussNorm ν r G with hBdef
  have hpos : 0 < A * B := mul_pos hFpos hGpos
  have hw1 : 0 < r ^ d₀.degree := by
    rcases (pow_nonneg hr0 d₀.degree).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hd₀; linarith
    · exact h0
  have hw2 : 0 < r ^ e₀.degree := by
    rcases (pow_nonneg hr0 e₀.degree).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at he₀; linarith
    · exact h0
  have hw : 0 < r ^ (d₀ + e₀).degree := by rw [map_add, pow_add]; exact mul_pos hw1 hw2
  let f : (σ →₀ ℕ) × (σ →₀ ℕ) → K := fun p => coeff p.1 F * coeff p.2 G
  set t := A * B / r ^ (d₀ + e₀).degree with ht
  have htpos : 0 < t := div_pos hpos hw
  have hmem : (d₀, e₀) ∈ Finset.HasAntidiagonal.antidiagonal (d₀ + e₀) :=
    Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
  have hrest : ∀ p ∈ (Finset.HasAntidiagonal.antidiagonal (d₀ + e₀)).erase (d₀, e₀),
      f p ∈ R ∧ ν (f p) < t := by
    intro p hp
    obtain ⟨hne, hp⟩ := Finset.mem_erase.1 hp
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    refine ⟨R.mul_mem (hF p.1) (hG p.2), ?_⟩
    simp only [f]
    rw [ht, lt_div_iff₀ hw, h.mul _ (hF p.1) _ (hG p.2), ← hsum, map_add, pow_add]
    have e1 : ν (coeff p.1 F) * ν (coeff p.2 G) * (r ^ p.1.degree * r ^ p.2.degree) =
        (ν (coeff p.1 F) * r ^ p.1.degree) * (ν (coeff p.2 G) * r ^ p.2.degree) := by ring
    rw [e1]
    have hsyn : m.toSyn p.1 + m.toSyn p.2 = m.toSyn d₀ + m.toSyn e₀ := by
      rw [← map_add, ← map_add, hsum]
    rcases lt_trichotomy (m.toSyn p.1) (m.toSyn d₀) with hlt | heq | hgt
    · have h1 := hd₀min _ hlt
      calc (ν (coeff p.1 F) * r ^ p.1.degree) * (ν (coeff p.2 G) * r ^ p.2.degree)
          ≤ (ν (coeff p.1 F) * r ^ p.1.degree) * B :=
            mul_le_mul_of_nonneg_left (coeff_mul_pow_le_weightedGaussNorm h hG hr0 hr1.le _) (coeff_mul_pow_nonneg h hr0 F _)
        _ < A * B := mul_lt_mul_of_pos_right h1 hGpos
    · exfalso
      have h1 : p.1 = d₀ := m.toSyn.injective heq
      have h2 : m.toSyn p.2 = m.toSyn e₀ := by rw [heq] at hsyn; exact add_left_cancel hsyn
      exact hne (Prod.ext h1 (m.toSyn.injective h2))
    · have hlt2 : m.toSyn p.2 < m.toSyn e₀ := by
        by_contra hc
        rw [not_lt] at hc
        have := add_lt_add_of_lt_of_le hgt hc
        rw [hsyn] at this
        exact lt_irrefl _ this
      have h1 := he₀min _ hlt2
      calc (ν (coeff p.1 F) * r ^ p.1.degree) * (ν (coeff p.2 G) * r ^ p.2.degree)
          ≤ A * (ν (coeff p.2 G) * r ^ p.2.degree) :=
            mul_le_mul_of_nonneg_right (coeff_mul_pow_le_weightedGaussNorm h hF hr0 hr1.le _) (coeff_mul_pow_nonneg h hr0 G _)
        _ < A * B := mul_lt_mul_of_pos_left h1 hFpos
  have hValEq : ν (f (d₀, e₀)) = t := by
    simp only [f]
    rw [h.mul _ (hF d₀) _ (hG e₀), ht, eq_div_iff hw.ne', map_add, pow_add, ← hd₀, ← he₀]
    ring
  have hsR := (sum_mem_and_map_sum_le h _ f htpos.le (fun p hp => (hrest p hp).1) (fun p hp => (hrest p hp).2.le)).1
  have hslt := map_sum_lt h _ f htpos (fun p hp => (hrest p hp).1) (fun p hp => (hrest p hp).2)
  have hc : coeff (d₀ + e₀) (F * G) = f (d₀, e₀) +
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (d₀ + e₀)).erase (d₀, e₀), f p := by
    rw [coeff_mul, Finset.add_sum_erase _ _ hmem]
  have hv : ν (coeff (d₀ + e₀) (F * G)) = t := by
    rw [hc, map_add_eq_of_lt h (R.mul_mem (hF d₀) (hG e₀)) hsR (hValEq ▸ hslt), hValEq]
  have := coeff_mul_pow_le_weightedGaussNorm h hFG hr0 hr1.le (d₀ + e₀)
  rw [hv, ht, div_mul_cancel₀ _ hw.ne'] at this
  exact this

theorem weightedGaussNorm_mul [Finite σ] {F G : MvPowerSeries σ K} (h : IsBoundedMulSeminorm R ν) (hF : HasCoeffsIn R F) (hG : HasCoeffsIn R G)
    (hr0 : 0 ≤ r) (hr1 : r < 1) : weightedGaussNorm ν r (F * G) = weightedGaussNorm ν r F * weightedGaussNorm ν r G := by
  let _ : LinearOrder σ := LinearOrder.lift' (Finite.equivFin σ) (Finite.equivFin σ).injective
  have : WellFoundedGT σ := Finite.to_wellFoundedGT
  exact weightedGaussNorm_mul_of_monomialOrder MonomialOrder.lex h hF hG hr0 hr1

theorem weightedGaussNorm_add_le {F G : MvPowerSeries σ K} (h : IsBoundedMulSeminorm R ν) (hF : HasCoeffsIn R F) (hG : HasCoeffsIn R G)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : weightedGaussNorm ν r (F + G) ≤ max (weightedGaussNorm ν r F) (weightedGaussNorm ν r G) := by
  apply weightedGaussNorm_le_of_forall_le
  intro d
  rw [map_add]
  calc ν (coeff d F + coeff d G) * r ^ d.degree ≤ max (ν (coeff d F)) (ν (coeff d G)) * r ^ d.degree :=
        mul_le_mul_of_nonneg_right (h.add _ (hF d) _ (hG d)) (pow_nonneg hr0 _)
    _ = max (ν (coeff d F) * r ^ d.degree) (ν (coeff d G) * r ^ d.degree) :=
        max_mul_of_nonneg _ _ (pow_nonneg hr0 _)
    _ ≤ max (weightedGaussNorm ν r F) (weightedGaussNorm ν r G) := max_le_max (coeff_mul_pow_le_weightedGaussNorm h hF hr0 hr1 d) (coeff_mul_pow_le_weightedGaussNorm h hG hr0 hr1 d)

theorem isBoundedMulSeminorm_weightedGaussNorm_comp [Finite σ] (τ : PowerSeriesHom vk K σ) (h : IsBoundedMulSeminorm R ν) (hk : MapsCoeffsInto τ R) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsBoundedMulSeminorm R fun f => weightedGaussNorm ν r (τ f) where
  nonneg := fun x => Real.iSup_nonneg fun d => coeff_mul_pow_nonneg h hr0 _ d
  zero := by simp [weightedGaussNorm, h.zero]
  one := by
    classical
    simp only [map_one]
    have hb : ∀ d, ν (coeff d (1 : MvPowerSeries σ K)) * r ^ d.degree ≤ 1 := by
      intro d; rw [coeff_one]; split_ifs with hd
      · subst hd; simp [h.one]
      · simp [h.zero]
    refine le_antisymm (weightedGaussNorm_le_of_forall_le hb) ?_
    have := coeff_mul_pow_le_weightedGaussNorm_of_forall_le hb 0
    simpa [h.one] using this
  mul := fun x hx y hy => by simp only [map_mul]; exact weightedGaussNorm_mul h (hk x hx) (hk y hy) hr0 hr1
  add := fun x hx y hy => by simp only [map_add]; exact weightedGaussNorm_add_le h (hk x hx) (hk y hy) hr0 hr1.le
  le_one := fun x hx => weightedGaussNorm_le_one h (hk x hx) hr0 hr1.le

end
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.FormalGroupLawGaussNorm
