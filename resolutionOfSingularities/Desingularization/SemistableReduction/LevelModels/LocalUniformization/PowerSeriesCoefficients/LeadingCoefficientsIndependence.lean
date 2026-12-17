import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BoxExponents
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BoxExponents
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

noncomputable def pairMonomial {σ : Type} {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ K) (D : ℕ) (α : Fin ρ →₀ ℕ) :
    MvPowerSeries σ K := ∏ i, F i ^ α i * G i ^ (D - α i)

theorem hasCoeffsIn_pairMonomial {σ : Type} {z : Subalgebra vk.integer K} {ρ : ℕ} {F G : Fin ρ → MvPowerSeries σ K}
    (hF : ∀ i, HasCoeffsIn (z : Set K) (F i)) (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (D : ℕ)
    (α : Fin ρ →₀ ℕ) : HasCoeffsIn (z : Set K) (pairMonomial F G D α) := by
  rw [hasCoeffsIn_iff_mem_seriesWithCoeffsIn]
  exact Subring.prod_mem _ fun i _ => Subring.mul_mem _
    (Subring.pow_mem _ ((hasCoeffsIn_iff_mem_seriesWithCoeffsIn _ _).1 (hF i)) _) (Subring.pow_mem _ ((hasCoeffsIn_iff_mem_seriesWithCoeffsIn _ _).1 (hG i)) _)

theorem coeff_sum_support_eq_sum_boxExponent {σ : Type} {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ K) (D : ℕ)
    (p : MvPolynomial (Fin ρ) K) (hp : ∀ i, p.degreeOf i ≤ D) (d : σ →₀ ℕ) :
    coeff d (∑ α ∈ p.support, C (p.coeff α) * pairMonomial F G D α) =
      ∑ b : Fin ρ → Fin (D + 1), p.coeff (boxExponent b) * coeff d (pairMonomial F G D (boxExponent b)) := by
  rw [map_sum, sum_support_eq_sum_boxExponent p _ (fun α h0 => by simp [h0]) (le_of_mem_support_of_degreeOf_le p hp)]
  simp only [coeff_C_mul]

theorem leadingCoeffsAlgIndependent_of_reductionsAlgebraicallyIndependent {σ : Type} {w : SeminormPoint vk K} {z : Subalgebra vk.integer K} (hc : w.HasCenter z) {ρ : ℕ}
    {F G : Fin ρ → MvPowerSeries σ K} (h : ReductionsAlgebraicallyIndependent z F G) : LeadingCoeffsAlgIndependent w F G := by
  classical
  have := isLocalRing_of_hasCenter hc
  intro D q hq hα₀ hdeg
  show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w (∑ α ∈ q.support, C (q.coeff α) * pairMonomial F G D α) = 1
  have hHz : ∀ α d, coeff d (pairMonomial F G D α) ∈ z :=
    fun α => hasCoeffsIn_pairMonomial (fun i => (h.1 i).1) (fun i => (h.1 i).2.1) D α
  let hh : (Fin ρ → Fin (D + 1)) → (σ →₀ ℕ) → z := fun b d => ⟨coeff d (pairMonomial F G D (boxExponent b)), hHz _ d⟩
  obtain ⟨e, he⟩ := exists_isUnit_det_of_forall_exists_isUnit_sum hh (by
    rintro c ⟨b₁, hb₁⟩
    let qc : MvPolynomial (Fin ρ) K := ∑ b, MvPolynomial.monomial (boxExponent b) (c b : K)
    have hqc : ∀ b, qc.coeff (boxExponent b) = c b := by
      intro b
      simp only [qc, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'
        rw [if_neg (fun h => hb' (boxExponent_injective h))]
      · simp
    have hqc0 : ∀ α, (∀ b : Fin ρ → Fin (D + 1), boxExponent b ≠ α) → qc.coeff α = 0 := by
      intro α hα
      simp only [qc, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      exact Finset.sum_eq_zero fun b _ => by simp [hα b]
    have hqz : ∀ α, qc.coeff α ∈ z := by
      intro α
      by_cases hα : ∃ b : Fin ρ → Fin (D + 1), boxExponent b = α
      · obtain ⟨b, rfl⟩ := hα
        rw [hqc]
        exact (c b).2
      · push Not at hα
        rw [hqc0 α hα]
        exact z.zero_mem
    have hdegc : ∀ i, qc.degreeOf i ≤ D := by
      intro i
      refine MvPolynomial.degreeOf_le_iff.2 fun α hα => ?_
      by_cases hb : ∃ b : Fin ρ → Fin (D + 1), boxExponent b = α
      · obtain ⟨b, rfl⟩ := hb
        rw [boxExponent_apply]
        exact Nat.lt_succ_iff.1 (b i).2
      · push Not at hb
        exact absurd (hqc0 α hb) (MvPolynomial.mem_support_iff.1 hα)
    obtain ⟨d, hd⟩ := h.2 D qc hqz ⟨boxExponent b₁, by rw [hqc]; exact (isUnit_iff_isUnitIn _).1 hb₁⟩ hdegc
    refine ⟨d, (isUnit_iff_isUnitIn _).2 ?_⟩
    have e1 : coeff d (homogenization qc D F G) = ∑ b, (c b : K) * coeff d (pairMonomial F G D (boxExponent b)) := by
      rw [show homogenization qc D F G = ∑ α ∈ qc.support, C (qc.coeff α) * pairMonomial F G D α from rfl,
        coeff_sum_support_eq_sum_boxExponent F G D qc hdegc d]
      simp only [hqc]
    rw [e1] at hd
    convert hd using 1
    simp [hh])
  let P : Matrix (Fin ρ → Fin (D + 1)) (Fin ρ → Fin (D + 1)) z := Matrix.of fun β b => hh b (e β)
  have hdetU : IsUnitIn z ((P.det : z) : K) := (isUnit_iff_isUnitIn _).1 he
  have hadj : ∀ b₀ b, ∑ β, ((P.adjugate b₀ β : z) : K) * coeff (e β) (pairMonomial F G D (boxExponent b)) =
      if b₀ = b then ((P.det : z) : K) else 0 := by
    intro b₀ b
    have h1 : (P.adjugate * P) b₀ b = (P.det • (1 : Matrix _ _ z)) b₀ b := by rw [Matrix.adjugate_mul]
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h1
    have h2 := congrArg (fun x : z => (x : K)) h1
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul] at h2
    rw [show (∑ β, ((P.adjugate b₀ β : z) : K) * coeff (e β) (pairMonomial F G D (boxExponent b))) =
      ∑ β, ((P.adjugate b₀ β : z) : K) * ((P β b : z) : K) from rfl, h2]
    split_ifs <;> simp
  have hSc : ∀ d, coeff d (∑ α ∈ q.support, C (q.coeff α) * pairMonomial F G D α) ∈ w.R ∧
      w.v (coeff d (∑ α ∈ q.support, C (q.coeff α) * pairMonomial F G D α)) ≤ 1 := by
    intro d
    rw [coeff_sum_support_eq_sum_boxExponent F G D q hdeg d]
    exact sum_mem_support_and_toFun_le _ _ 1 zero_le_one fun b _ => ⟨w.R.mul_mem (hq _).1 (hc.1 (hHz _ _)), by
      rw [w.mul _ (hq _).1 _ (hc.1 (hHz _ _))]
      exact mul_le_one₀ (hq _).2 (w.nonneg _) (toFun_le_one_of_hasCenter hc (hHz _ _))⟩
  by_contra hne
  have hlt : ∀ d, w.v (coeff d (∑ α ∈ q.support, C (q.coeff α) * pairMonomial F G D α)) < 1 := by
    intro d
    by_contra hge
    exact hne (gaussNorm_eq_one _ (fun d => (hSc d).2) d (le_antisymm (hSc d).2 (not_lt.1 hge)))
  obtain ⟨α₀, hα₀⟩ := hα₀
  have hα₀s : α₀ ∈ q.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    rw [h0, toFun_zero] at hα₀
    exact zero_ne_one hα₀
  obtain ⟨b₀, hb₀⟩ := exists_boxExponent_eq (le_of_mem_support_of_degreeOf_le q hdeg α₀ hα₀s)
  have hid : ∑ β, ((P.adjugate b₀ β : z) : K) * coeff (e β) (∑ α ∈ q.support, C (q.coeff α) * pairMonomial F G D α) =
      ((P.det : z) : K) * q.coeff (boxExponent b₀) := by
    simp_rw [coeff_sum_support_eq_sum_boxExponent F G D q hdeg, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ b, ∑ β, ((P.adjugate b₀ β : z) : K) * (q.coeff (boxExponent b) * coeff (e β) (pairMonomial F G D (boxExponent b))) =
        q.coeff (boxExponent b) * (if b₀ = b then ((P.det : z) : K) else 0) := by
      intro b
      rw [← hadj b₀ b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by ring
    simp_rw [this]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have hv1 : w.v (((P.det : z) : K) * q.coeff (boxExponent b₀)) = 1 := by
    rw [w.mul _ (hc.1 hdetU.1) _ (hq _).1, toFun_eq_one_of_isUnitIn hc hdetU, hb₀, hα₀, one_mul]
  have hv2 := sum_mem_support_and_toFun_lt (w := w) Finset.univ
    (fun β => ((P.adjugate b₀ β : z) : K) * coeff (e β) (∑ α ∈ q.support, C (q.coeff α) * pairMonomial F G D α))
    1 one_pos (fun β _ => ⟨w.R.mul_mem (hc.1 (P.adjugate b₀ β).2) (hSc _).1, by
      rw [w.mul _ (hc.1 (P.adjugate b₀ β).2) _ (hSc _).1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (w.nonneg _) (toFun_le_one_of_hasCenter hc (P.adjugate b₀ β).2))
        (hlt _)⟩)
  rw [hid, hv1] at hv2
  exact lt_irrefl _ hv2.2

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BoxExponents
