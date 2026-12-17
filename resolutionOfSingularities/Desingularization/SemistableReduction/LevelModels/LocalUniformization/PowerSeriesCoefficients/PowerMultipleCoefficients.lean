import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LexLowestCoefficient
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.KrullDomainAndTubeDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizationAndDomination
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeriesSubring
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {K : Type u} [Field K] {σ : Type}

theorem exists_mul_pow_mem_of_not_hasCoeffsIn [Finite σ] (O : Subring K) {D F : MvPowerSeries σ K} (hD : D ≠ 0)
    (hF : ¬ HasCoeffsIn (O : Set K) F) (h : ∀ n : ℕ, HasCoeffsIn (O : Set K) (D * F ^ n)) :
    ∃ c x : K, c ≠ 0 ∧ x ∉ O ∧ ∀ n : ℕ, c * x ^ n ∈ O := by
  classical
  letI : LinearOrder σ := LinearOrder.lift' (Finite.equivFin σ) (Finite.equivFin σ).injective
  have wf : WellFounded (fun a b : σ →₀ ℕ => toLex a < toLex b) :=
    InvImage.wf toLex (Finsupp.Lex.wellFoundedLT_of_finite (α := σ) (N := ℕ))
  let F' : MvPowerSeries σ K := fun d => if coeff d F ∈ O then 0 else coeff d F
  have hF'd : ∀ d, coeff d F' = if coeff d F ∈ O then 0 else coeff d F := fun d => rfl
  let G := F - F'
  have hG : G ∈ (seriesSubring O : Subring (MvPowerSeries σ K)) := fun d => by
    show coeff d (F - F') ∈ O
    rw [map_sub, hF'd]; split_ifs with h1
    · simpa using h1
    · simp [O.zero_mem]
  have hDF : ∀ n, D * F ^ n ∈ (seriesSubring O : Subring (MvPowerSeries σ K)) := h
  have hDF' : ∀ n, D * F' ^ n ∈ (seriesSubring O : Subring (MvPowerSeries σ K)) := by
    intro n
    have : F' = F + -G := by simp only [G]; ring
    rw [this, add_pow, Finset.mul_sum]
    refine Subring.sum_mem _ fun m _ => ?_
    rw [show D * (F ^ m * (-G) ^ (n - m) * (n.choose m : MvPowerSeries σ K)) =
      (D * F ^ m) * ((-G) ^ (n - m) * (n.choose m : MvPowerSeries σ K)) by ring]
    exact Subring.mul_mem _ (hDF m)
      (Subring.mul_mem _ (Subring.pow_mem _ (Subring.neg_mem _ hG) _) (natCast_mem _ _))
  obtain ⟨e, he, hmin⟩ := wf.has_min {d | coeff d F ∉ O} (by
    by_contra h0; apply hF; intro d; by_contra hd; exact h0 ⟨d, hd⟩)
  obtain ⟨a0, ha0⟩ := exists_coeff_ne_zero hD
  obtain ⟨a, ha, amin⟩ := wf.has_min {d | coeff d D ≠ 0} ⟨a0, ha0⟩
  have hM : ∀ x ∈ (⊤ : Subring K), ∀ y ∈ (⊥ : AddSubmonoid K), x * y ∈ (⊥ : AddSubmonoid K) := by
    intro x _ y hy; rw [AddSubmonoid.mem_bot] at hy ⊢; simp [hy]
  have htop : ∀ P : MvPowerSeries σ K, HasCoeffsIn ((⊤ : Subring K) : Set K) P :=
    fun P d => Subring.mem_top _
  have hF'low : ∀ e', toLex e' < toLex e → coeff e' F' ∈ (⊥ : AddSubmonoid K) := by
    intro e' he'
    rw [AddSubmonoid.mem_bot, hF'd, if_pos]
    by_contra hc; exact hmin e' hc he'
  have hDlow : ∀ a', toLex a' < toLex a → coeff a' D ∈ (⊥ : AddSubmonoid K) := by
    intro a' ha'
    rw [AddSubmonoid.mem_bot]; by_contra hc; exact amin a' hc ha'
  refine ⟨coeff a D, coeff e F, ha, he, fun n => ?_⟩
  obtain ⟨p1, p2⟩ := coeff_pow_of_lex_lowest ⊤ ⊥ hM (htop F') e hF'low n
  obtain ⟨-, m, hm, hmeq⟩ := coeff_mul_of_lex_lowest ⊤ ⊥ hM (htop D) (htop (F' ^ n)) a (n • e) hDlow p1
  obtain ⟨m', hm', hm'eq⟩ := p2
  rw [AddSubmonoid.mem_bot] at hm hm'
  have := hDF' n (a + n • e)
  rw [hmeq, hm'eq, hm, hm', hF'd, if_neg he] at this
  simpa using this

theorem mem_of_forall_mul_pow_mem_of_isRankOneValuation {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Algebra k K] {O : Subalgebra vk.integer K} (hO : IsRankOneValuation O)
    {c x : K} (hc : c ≠ 0) (h : ∀ n : ℕ, c * x ^ n ∈ O) : x ∈ O := by
  by_contra hx
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ O.zero_mem)
  have hxi : x⁻¹ ∈ O := (hO.1 x).resolve_left hx
  have hle : O ≤ Algebra.adjoin vk.integer ((O : Set K) ∪ {x}) := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  have hform : ∀ y ∈ Algebra.adjoin vk.integer ((O : Set K) ∪ {x}), ∃ n : ℕ, y * x⁻¹ ^ n ∈ O := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · exact ⟨0, by simpa using hy⟩
      · refine ⟨1, ?_⟩
        rw [Set.mem_singleton_iff.1 hy, pow_one, mul_inv_cancel₀ hx0]
        exact O.one_mem
    | algebraMap r => exact ⟨0, by simpa using O.algebraMap_mem r⟩
    | add y z _ _ hy hz =>
      obtain ⟨n, hn⟩ := hy
      obtain ⟨m, hm⟩ := hz
      refine ⟨n + m, ?_⟩
      have e : (y + z) * x⁻¹ ^ (n + m) = y * x⁻¹ ^ n * x⁻¹ ^ m + z * x⁻¹ ^ m * x⁻¹ ^ n := by rw [pow_add]; ring
      rw [e]
      exact O.add_mem (O.mul_mem hn (O.pow_mem hxi m)) (O.mul_mem hm (O.pow_mem hxi n))
    | mul y z _ _ hy hz =>
      obtain ⟨n, hn⟩ := hy
      obtain ⟨m, hm⟩ := hz
      refine ⟨n + m, ?_⟩
      have e : y * z * x⁻¹ ^ (n + m) = y * x⁻¹ ^ n * (z * x⁻¹ ^ m) := by rw [pow_add]; ring
      rw [e]
      exact O.mul_mem hn hm
  rcases hO.2.2 _ (fun y => (hO.1 y).imp (fun h => hle h) (fun h => hle h)) hle with h1 | h1
  · apply hx
    rw [← h1]
    exact Algebra.subset_adjoin (Or.inr rfl)
  · obtain ⟨n, hn⟩ := hform c⁻¹ (by rw [h1]; exact Algebra.mem_top)
    apply hx
    have e : c * x ^ (n + 1) * (c⁻¹ * x⁻¹ ^ n) = x := by
      calc c * x ^ (n + 1) * (c⁻¹ * x⁻¹ ^ n) = (c * c⁻¹) * (x * x⁻¹) ^ n * x := by rw [pow_succ, mul_pow]; ring
        _ = x := by rw [mul_inv_cancel₀ hc, mul_inv_cancel₀ hx0, one_pow, one_mul, one_mul]
    rw [← e]
    exact O.mul_mem (h (n + 1)) hn

theorem mem_spec_normalization_of_isLocalizationOf {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Algebra k K] (hB : SpecLocalizationProperties vk)
    {A N R : Subalgebra vk.integer K} (hAN : IsLocalizationOf A N) (hNn : IsNormal N) (hR : R ∈ spec N) : R ∈ spec (GlobalPrincipalization.normalization A) := by
  obtain ⟨hRl, hNR, hloc⟩ := hB.spec_iff.1 hR
  refine hB.spec_iff.2 ⟨hRl, (CommutativeAlgebra.NormalizedBlowupProperties.normalization_le hB hAN.1 hNn).trans hNR, fun x hx => ?_⟩
  obtain ⟨n, hn, m, hm, hmU, rfl⟩ := hloc x hx
  obtain ⟨a₁, ha₁, b₁, hb₁, hb₁U, rfl⟩ := hAN.2 n hn
  obtain ⟨a₂, ha₂, b₂, hb₂, hb₂U, rfl⟩ := hAN.2 m hm
  have hAR : A ≤ R := hAN.1.trans hNR
  have hb₁0 : b₁ ≠ 0 := hb₁U.2.1
  have hb₂0 : b₂ ≠ 0 := hb₂U.2.1
  have hq0 : a₂ / b₂ ≠ 0 := hmU.2.1
  have ha₂0 : a₂ ≠ 0 := fun h0 => hq0 (by rw [h0, zero_div])
  refine ⟨a₁ * b₂, CommutativeAlgebra.NormalizedBlowupProperties.le_normalization A (A.mul_mem ha₁ hb₂), b₁ * a₂, CommutativeAlgebra.NormalizedBlowupProperties.le_normalization A (A.mul_mem hb₁ ha₂),
    ⟨R.mul_mem (hAR hb₁) (hAR ha₂), mul_ne_zero hb₁0 ha₂0, ?_⟩, ?_⟩
  · have e : (b₁ * a₂)⁻¹ = b₁⁻¹ * ((a₂ / b₂)⁻¹ * b₂⁻¹) := by field_simp
    rw [e]
    exact R.mul_mem (hNR hb₁U.2.2) (R.mul_mem hmU.2.2 (hNR hb₂U.2.2))
  · field_simp

theorem mem_of_forall_mul_pow_mem {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Algebra k K] (hB : SpecLocalizationProperties vk) (hK : KrullDomainProperty vk)
    (hNF : NormalizationFinite vk) {N : Subalgebra vk.integer K}
    (hN : ∃ A : Subalgebra vk.integer K, A.FG ∧ IsFractionSubalgebra A ∧ IsLocalizationOf A N) (hNn : IsNormal N)
    {c x : K} (hc : c ≠ 0) (h : ∀ n : ℕ, c * x ^ n ∈ N) : x ∈ N := by
  obtain ⟨A, hAfg, hAfr, hAN⟩ := hN
  have hC := (hNF hAfg hAfr).1
  refine hB.mem_local.2 fun R hR => ?_
  have hRpt : IsPoint R := ⟨GlobalPrincipalization.normalization A, hC, mem_spec_normalization_of_isLocalizationOf hB hAN hNn hR⟩
  exact (hK.mem hRpt).2 fun ξ hξ hr => mem_of_forall_mul_pow_mem_of_isRankOneValuation hr hc fun n => (hB.spec_iff.1 hξ).2.1 ((hB.spec_iff.1 hR).2.1 (h n))

theorem hasCoeffsIn_of_hasCoeffsIn_mul_pow {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Algebra k K] [Finite σ] (hB : SpecLocalizationProperties vk) (hK : KrullDomainProperty vk)
    (hNF : NormalizationFinite vk) {N : Subalgebra vk.integer K} {D F : MvPowerSeries σ K}
    (hN : ∃ A : Subalgebra vk.integer K, A.FG ∧ IsFractionSubalgebra A ∧ IsLocalizationOf A N) (hNn : IsNormal N) (hD : D ≠ 0)
    (h : ∀ n : ℕ, HasCoeffsIn (N : Set K) (D * F ^ n)) : HasCoeffsIn (N : Set K) F := by
  by_contra hF
  obtain ⟨c, x, hc, hx, hcx⟩ := exists_mul_pow_mem_of_not_hasCoeffsIn N.toSubring hD hF h
  exact hx (mem_of_forall_mul_pow_mem hB hK hNF hN hNn hc hcx)

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeriesSubring
