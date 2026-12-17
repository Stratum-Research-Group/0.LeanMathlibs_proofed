import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.AdditivePolynomials.BoundedDegreeRelations
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {σ : Type}

lemma isReduction_iff (G : MvPolynomial σ F) (Gb : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField F)) :
    Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries σ F) Gb ↔ ∀ β, ‖coeff β G‖ ≤ 1 ∧ residueOfNormLeOne (coeff β G) = coeff β Gb := by
  constructor
  · intro h β
    obtain ⟨a, ha, hr⟩ := h β
    rw [MvPolynomial.coeff_coe] at ha
    rw [← ha]
    exact ⟨mem_valuationSubring_iff_norm_le_one.1 a.2, by rw [residueOfNormLeOne_coe, hr]⟩
  · intro h β
    refine ⟨⟨coeff β G, mem_valuationSubring_iff_norm_le_one.2 (h β).1⟩, by rw [MvPolynomial.coeff_coe], ?_⟩
    rw [← residueOfNormLeOne_coe]; exact (h β).2

lemma exists_isReduction (Gb : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField F)) : ∃ G : MvPolynomial σ F, Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries σ F) Gb := by
  classical
  choose L hL using fun r : Desingularization.NonarchimedeanAnalysis.NormResidueField F => exists_residueOfNormLeOne_eq r
  let L' : Desingularization.NonarchimedeanAnalysis.NormResidueField F → F := fun r => if r = 0 then 0 else L r
  have hL0 : L' 0 = 0 := by simp [L']
  let G : MvPolynomial σ F := ∑ β ∈ Gb.support, monomial β (L' (coeff β Gb))
  refine ⟨G, (isReduction_iff _ _).2 fun β => ?_⟩
  have hc : coeff β G = L' (coeff β Gb) := by
    simp only [G, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with h
    · rfl
    · push_neg at h; rw [h, hL0]
  rw [hc]
  by_cases h0 : coeff β Gb = 0
  · simp only [L', h0, if_true, norm_zero, zero_le_one, residueOfNormLeOne_zero, and_self]
  · simp only [L', h0, if_false]; exact hL _

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (K' : Subfield P) {M : ℕ} (x : Fin M → P)

lemma norm_prod_pow_le_one (hx : ∀ a, ‖x a‖ ≤ 1) (d : Fin M →₀ ℕ) : ‖∏ i ∈ d.support, x i ^ d i‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx i)

lemma norm_evalCoeffField_lt_one (hx : ∀ a, ‖x a‖ ≤ 1) (G : MvPolynomial (Fin M) K') (hG : ∀ β, ‖((coeff β G : K') : P)‖ < 1) :
    ‖evalCoeffField K' x G‖ < 1 := by
  rw [evalCoeffField, MvPolynomial.eval₂_eq]
  refine norm_sum_lt_of_forall_lt _ _ one_pos fun d _ => ?_
  rw [norm_mul]
  calc ‖K'.subtype (coeff d G)‖ * ‖∏ i ∈ d.support, x i ^ d i‖ ≤ ‖K'.subtype (coeff d G)‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_prod_pow_le_one x hx d) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact hG d

lemma evalCoeffField_mem (A : Subring P) (hK : K'.toSubring ≤ A) (hx : ∀ a, x a ∈ A) (G : MvPolynomial (Fin M) K') :
    evalCoeffField K' x G ∈ A := by
  rw [evalCoeffField, MvPolynomial.eval₂_eq]
  exact A.sum_mem fun d _ => A.mul_mem (hK (coeff d G).2) (A.prod_mem fun i _ => A.pow_mem (hx i) _)

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

lemma norm_frame_le_one (a : Fin U.M) : ‖U.x a‖ ≤ 1 := (U.aff.1 a).2

lemma eq_zero_of_sum_C_mul_X_mem_residueIdeal (c : Fin U.M → Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (h : ∑ l, C (c l) * X l ∈ U.I) : c = 0 := by
  classical
  obtain ⟨G, hG, hlt⟩ := (U.I_eq _).1 h
  rw [isReduction_iff] at hG
  by_contra hne
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, c l₀ ≠ 0 := by
    by_contra h'; push_neg at h'; exact hne (funext h')
  have hcoef : ∀ β, coeff β (∑ l, C (c l) * X l : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) =
      ∑ l, if Finsupp.single l 1 = β then c l else 0 := by
    intro β; rw [coeff_sum]; simp [coeff_C_mul, coeff_X]
  let a : Fin U.M → U.K' := fun l => coeff (Finsupp.single l 1) G
  let L : MvPolynomial (Fin U.M) U.K' := ∑ l, C (a l) * X l
  have hLc : ∀ β, coeff β L = ∑ l, if Finsupp.single l 1 = β then a l else 0 := by
    intro β; rw [coeff_sum]; simp [L, coeff_C_mul, coeff_X]
  have hR : ∀ β, ‖((coeff β (G - L) : U.K') : P)‖ < 1 := by
    intro β
    rw [AddMonoidAlgebra.coeff_sub_apply, hLc]
    by_cases hβ : ∃ l, Finsupp.single l 1 = β
    · obtain ⟨l, rfl⟩ := hβ
      rw [Finset.sum_eq_single l]
      · simp [a]
      · intro b _ hb; rw [if_neg]; intro e; exact hb (Finsupp.single_left_injective one_ne_zero e)
      · simp
    · push_neg at hβ
      simp only [hβ, if_false, Finset.sum_const_zero, sub_zero]
      have h2 := (hG β).2
      rw [hcoef] at h2
      simp only [hβ, if_false, Finset.sum_const_zero] at h2
      exact (residueOfNormLeOne_eq_zero_iff (hG β).1).1 h2
  have hev : evalCoeffField U.K' U.x G = ∑ l, (a l : P) * U.x l + evalCoeffField U.K' U.x (G - L) := by
    have e : G = L + (G - L) := by ring
    conv_lhs => rw [e]
    simp [evalCoeffField, L, MvPolynomial.eval₂_add, MvPolynomial.eval₂_sum]
  have hsmall := norm_evalCoeffField_lt_one U.K' U.x (norm_frame_le_one U) (G - L) hR
  have ha₀' : ‖a l₀‖ = 1 := by
    refine norm_eq_one_of_residueOfNormLeOne_ne_zero (hG _).1 ?_
    change residueOfNormLeOne (coeff _ G) ≠ 0
    rw [(hG _).2, hcoef, Finset.sum_eq_single l₀]
    · simpa using hl₀
    · intro b _ hb; rw [if_neg]; intro e; exact hb (Finsupp.single_left_injective one_ne_zero e)
    · simp
  have ha₀ : ‖(a l₀ : P)‖ = 1 := ha₀'
  have hbig : 1 ≤ ‖∑ l, (a l : P) * U.x l‖ := by
    rw [← ha₀]; exact U.orth (fun l => (a l : P)) (fun l => (a l).2) l₀
  rw [hev, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by linarith)] at hlt
  exact absurd hlt (not_lt.2 (le_max_of_le_left hbig))

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
