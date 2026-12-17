import Desingularization.SemistableReduction.StableCharts.MonomialActionSeries
open Set MvPolynomial IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

namespace MonomialActionSeries

theorem norm_fourthNormalizer_mul_normalizedParameter_le_one (Y : PushedEmbedding X) (i : Fin X.e) : ‖((X.ν₄ : K) : Ω) * normalizedParameter Y i‖ ≤ 1 := by
  have h1 := X.ν_le.2.2
  have h2 : ‖((X.ν₄ : K) : Ω) * normalizedParameter Y i‖₊ ≤ 1 := by
    rw [nnnorm_mul]
    calc ‖((X.ν₄ : K) : Ω)‖₊ * ‖normalizedParameter Y i‖₊ ≤ ‖((X.ν₄ : K) : Ω)‖₊ * X.ρ :=
          mul_le_mul_of_nonneg_left (nnnorm_normalizedParameter_le_radius Y i) zero_le
      _ = X.ρ * ‖((X.ν₄ : K) : Ω)‖₊ := mul_comm _ _
      _ ≤ 1 := h1
  exact_mod_cast h2

theorem mul_pow_degree_eq_of_hasSum_eq_on_polydisc (hB : LargeField k Ω) (hG : RestrictedPowerSeriesGaussNorm.{u}) (X : ChartTowerData p K a FF ℓA) (c₂ c₄ : (Fin X.e →₀ ℕ) → Ω)
    (ν₂ ν₄ : Ω) (hν₂ : ν₂ ∈ K) (hν₄ : ν₄ ∈ K) (h₂ : ‖ν₂‖ ≤ 1) (h₄ : ‖ν₄‖ ≤ 1)
    (ht₂ : Tendsto c₂ cofinite (𝓝 0)) (ht₄ : Tendsto c₄ cofinite (𝓝 0))
    (hm₂ : ∀ d, c₂ d ∈ K.toSubfield.topologicalClosure) (hm₄ : ∀ d, c₄ d ∈ K.toSubfield.topologicalClosure)
    (F₂ F₄ : (Fin X.e → Ω) → Ω)
    (hs₂ : ∀ s : Fin X.e → Ω, (∀ i, ‖ν₂ * s i‖ ≤ 1) → HasSum (fun d => c₂ d * ∏ i, (ν₂ * s i) ^ d i) (F₂ s))
    (hs₄ : ∀ s : Fin X.e → Ω, (∀ i, ‖ν₄ * s i‖ ≤ 1) → HasSum (fun d => c₄ d * ∏ i, (ν₄ * s i) ^ d i) (F₄ s))
    (hag : ∀ s : Fin X.e → Ω, (∀ i, ‖s i‖ ≤ 1) → F₂ s = F₄ s) :
    ∀ d, c₂ d * ν₂ ^ d.degree = c₄ d * ν₄ ^ d.degree := by
  obtain ⟨s₀, hs₀⟩ := hB.gauss K (PushedEmbedding.finite_trdeg X) X.e (fun _ => 1) (fun _ => one_pos)
  have hGO : IsGaussTupleOver (K.toSubfield : Set Ω) s₀ (1 : ℝ) := by
    simpa using PushedEmbedding.isGaussTupleOver_of_isGaussTuple hs₀
  have hn : ∀ i, ‖s₀ i‖ ≤ 1 := fun i => by simp [(EquivariantActions.ShiftAction.norm_eq_and_norm_coeff_le_of_isGaussTuple hs₀).1 i]
  have hnu : ∀ (ν : Ω), ‖ν‖ ≤ 1 → ∀ i, ‖ν * s₀ i‖ ≤ 1 := fun ν hν i => by
    rw [norm_mul]; exact mul_le_one₀ hν (norm_nonneg _) (hn i)
  let γ : (Fin X.e →₀ ℕ) → Ω := fun d => c₂ d * ν₂ ^ d.degree - c₄ d * ν₄ ^ d.degree
  have hpow : ∀ (ν : Ω), ‖ν‖ ≤ 1 → ∀ (c : Ω) (m : ℕ), ‖c * ν ^ m‖ ≤ ‖c‖ := fun ν hν c m => by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hν)
  have hγt : Tendsto γ cofinite (𝓝 0) := by
    refine squeeze_zero_norm (fun d => (norm_sub_le _ _).trans (add_le_add (hpow ν₂ h₂ _ _) (hpow ν₄ h₄ _ _))) ?_
    simpa using ht₂.norm.add ht₄.norm
  let E := K.toSubfield.topologicalClosure
  have hKE : ∀ z ∈ K, z ∈ E := fun z hz => Subfield.le_topologicalClosure _ hz
  have hγm : ∀ d, γ d ∈ E := fun d =>
    E.sub_mem (E.mul_mem (hm₂ d) (E.pow_mem (hKE _ hν₂) _)) (E.mul_mem (hm₄ d) (E.pow_mem (hKE _ hν₄) _))
  have hsum : HasSum (fun d => γ d * ∏ i, s₀ i ^ d i) 0 := by
    have := (hs₂ s₀ (hnu ν₂ h₂)).sub (hs₄ s₀ (hnu ν₄ h₄))
    rw [hag s₀ hn, sub_self] at this
    refine (funext fun d => ?_ : (fun d => γ d * ∏ i, s₀ i ^ d i) = _) ▸ this
    show (c₂ d * ν₂ ^ d.degree - c₄ d * ν₄ ^ d.degree) * _ = _
    rw [prod_const_mul_pow_eq_pow_degree_mul, prod_const_mul_pow_eq_pow_degree_mul]; ring
  obtain ⟨d₀, hd₀, hle⟩ := hG Ω K.toSubfield X.e s₀ 1 one_pos le_rfl hGO hn γ hγt hγm
  rw [hsum.tsum_eq, norm_zero] at hd₀
  intro d
  have := hle d
  simp only [one_pow, mul_one] at this hd₀
  have h0 : ‖γ d‖ = 0 := le_antisymm (this.trans hd₀.symm.le) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

end MonomialActionSeries
end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions
