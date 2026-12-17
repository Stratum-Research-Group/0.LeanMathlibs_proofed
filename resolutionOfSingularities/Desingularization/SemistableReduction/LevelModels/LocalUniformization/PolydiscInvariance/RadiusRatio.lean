import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ContinuousOnGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormsContinuousAlongGaussPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {ι : Type}

theorem radiusPow_add (c : ι → ℝ) (d e : ι →₀ ℕ) : radiusPow c (d + e) = radiusPow c d * radiusPow c e := by
  unfold radiusPow; exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

noncomputable def radiusRatio (c c' : ι → ℝ) (d : ι →₀ ℕ) : ℝ := radiusPow c d / radiusPow c' d

theorem radiusRatio_add (c c' : ι → ℝ) (d e : ι →₀ ℕ) : radiusRatio c c' (d + e) = radiusRatio c c' d * radiusRatio c c' e := by
  unfold radiusRatio; rw [radiusPow_add, radiusPow_add, mul_div_mul_comm]

theorem coeffsMem_monomial {S : Subalgebra vk.integer K} (D : ι →₀ ℕ) {g : K} (hg : g ∈ S) :
    CoeffsMem S (MvPolynomial.monomial D g : MvPolynomial ι K) := fun d => by
  classical
  rw [MvPolynomial.coeff_monomial]; split_ifs
  · exact hg
  · exact S.zero_mem

theorem gaussNorm_monomial (c : ι → ℝ) (hc : ∀ a, 0 ≤ c a) (w : SeminormPoint vk K) (D : ι →₀ ℕ) (g : K) :
    gaussNorm c w (MvPolynomial.monomial D g : MvPolynomial ι K) = w.v g * radiusPow c D := by
  classical
  apply le_antisymm
  · refine (gaussNorm_le_iff c w _).2 ⟨mul_nonneg (w.nonneg g) (radiusPow_nonneg c hc D), fun d => ?_⟩
    rw [MvPolynomial.coeff_monomial]; split_ifs with h
    · rw [h]
    · rw [toFun_zero, zero_mul]; exact mul_nonneg (w.nonneg g) (radiusPow_nonneg c hc D)
  · have := toFun_coeff_mul_radiusPow_le_gaussNorm c w (MvPolynomial.monomial D g : MvPolynomial ι K) D
    rwa [MvPolynomial.coeff_monomial, if_pos rfl] at this

theorem gaussNorm_eq_mul_of_radiusRatio_eq (c c' : ι → ℝ) (hc' : ∀ a, 0 < c' a) (w : SeminormPoint vk K) (P : MvPolynomial ι K) {r : ℝ} (hr : 0 < r)
    (hρ : ∀ d ∈ P.support, radiusRatio c c' d = r) : gaussNorm c w P = r * gaussNorm c' w P := by
  have key : ∀ d, w.v (P.coeff d) * radiusPow c d = r * (w.v (P.coeff d) * radiusPow c' d) := by
    intro d
    by_cases hd : d ∈ P.support
    · have h1 := hρ d hd
      unfold radiusRatio at h1
      have hp := radiusPow_pos c' hc' d
      rw [div_eq_iff hp.ne'] at h1
      rw [h1]; ring
    · rw [coeff_eq_zero_of_not_mem_support hd, toFun_zero]; ring
  apply le_antisymm
  · refine (gaussNorm_le_iff c w P).2 ⟨mul_nonneg hr.le (gaussNorm_nonneg c' w P), fun d => ?_⟩
    rw [key d]; exact mul_le_mul_of_nonneg_left (toFun_coeff_mul_radiusPow_le_gaussNorm c' w P d) hr.le
  · rw [← le_div_iff₀' hr]
    refine (gaussNorm_le_iff c' w P).2 ⟨div_nonneg (gaussNorm_nonneg c w P) hr.le, fun d => ?_⟩
    rw [le_div_iff₀' hr, ← key d]; exact toFun_coeff_mul_radiusPow_le_gaussNorm c w P d

variable {i : K →ₐ[k] K'} {v : ι → K'} {η : SeminormPoint vk K}

theorem evalVars_monomial (D : ι →₀ ℕ) (g : K) :
    evalVars i v (MvPolynomial.monomial D g) = i g * evalVars i v (MvPolynomial.monomial D 1) := by
  simp only [evalVars, MvPolynomial.eval₂_monomial, map_one, one_mul]; rfl

theorem isUnitIn_evalVars_monomial_and_toFun_eq_radiusPow {c : ι → ℝ} (hc : ∀ a, 0 < c a) {ζ : SeminormPoint vk K'} (hG : IsGaussExtension i v c η ζ) (D : ι →₀ ℕ) :
    IsUnitIn ζ.R (evalVars i v (MvPolynomial.monomial D 1)) ∧ ζ.v (evalVars i v (MvPolynomial.monomial D 1)) = radiusPow c D := by
  have h := eval₂_mem_support_and_toFun_eq_gaussNorm hG (coeffsMem_monomial D η.R.one_mem)
  rw [gaussNorm_monomial c (fun a => (hc a).le) η D 1, η.one, one_mul] at h
  exact ⟨isUnitIn_of_toFun_ne_zero ζ h.1 (by rw [h.2]; exact (radiusPow_pos c hc D).ne'), h.2⟩

def HasConstantRadiusRatioRep (i : K →ₐ[k] K') (v : ι → K') (η : SeminormPoint vk K) (c c' : ι → ℝ) (x : K') : Prop :=
  ∃ (P : MvPolynomial ι K) (D : ι →₀ ℕ), CoeffsMem η.R P ∧ evalVars i v P = x * evalVars i v (MvPolynomial.monomial D 1) ∧
    ∀ d ∈ P.support, radiusRatio c c' d = radiusRatio c c' D

theorem exists_add_of_mem_support_mul {P Q : MvPolynomial ι K} {d : ι →₀ ℕ} (hd : d ∈ (P * Q).support) :
    ∃ d₁ ∈ P.support, ∃ d₂ ∈ Q.support, d = d₁ + d₂ := by
  classical
  have := MvPolynomial.support_mul P Q hd
  obtain ⟨d₁, h₁, d₂, h₂, rfl⟩ := Finset.mem_add.1 this
  exact ⟨d₁, h₁, d₂, h₂, rfl⟩

theorem eq_of_mem_support_monomial {D d : ι →₀ ℕ} {g : K} (hd : d ∈ (MvPolynomial.monomial D g).support) : d = D := by
  classical
  have := MvPolynomial.support_monomial_subset hd
  simpa using this

theorem hasConstantRadiusRatioRep_mul {c c' : ι → ℝ} {x y : K'} (hx : HasConstantRadiusRatioRep i v η c c' x) (hy : HasConstantRadiusRatioRep i v η c c' y) : HasConstantRadiusRatioRep i v η c c' (x * y) := by
  obtain ⟨P, D, hP, hE, hs⟩ := hx
  obtain ⟨Q, D', hQ, hE', hs'⟩ := hy
  refine ⟨P * Q, D + D', coeffsMem_mul hP hQ, ?_, fun d hd => ?_⟩
  · have : evalVars i v (MvPolynomial.monomial (D + D') 1) =
        evalVars i v (MvPolynomial.monomial D 1) * evalVars i v (MvPolynomial.monomial D' 1) := by
      simp only [evalVars]; rw [← MvPolynomial.eval₂_mul, MvPolynomial.monomial_mul, one_mul]
    simp only [evalVars] at hE hE' this ⊢
    rw [MvPolynomial.eval₂_mul, hE, hE', this]; ring
  · obtain ⟨d₁, h₁, d₂, h₂, rfl⟩ := exists_add_of_mem_support_mul hd
    rw [radiusRatio_add, radiusRatio_add, hs d₁ h₁, hs' d₂ h₂]

theorem hasConstantRadiusRatioRep_add {c c' : ι → ℝ} {x y : K'} (hx : HasConstantRadiusRatioRep i v η c c' x) (hy : HasConstantRadiusRatioRep i v η c c' y) : HasConstantRadiusRatioRep i v η c c' (x + y) := by
  classical
  obtain ⟨P, D, hP, hE, hs⟩ := hx
  obtain ⟨Q, D', hQ, hE', hs'⟩ := hy
  refine ⟨P * MvPolynomial.monomial D' 1 + Q * MvPolynomial.monomial D 1, D + D',
    coeffsMem_add (coeffsMem_mul hP (coeffsMem_monomial D' η.R.one_mem)) (coeffsMem_mul hQ (coeffsMem_monomial D η.R.one_mem)), ?_, fun d hd => ?_⟩
  · have : evalVars i v (MvPolynomial.monomial (D + D') 1) =
        evalVars i v (MvPolynomial.monomial D 1) * evalVars i v (MvPolynomial.monomial D' 1) := by
      simp only [evalVars]; rw [← MvPolynomial.eval₂_mul, MvPolynomial.monomial_mul, one_mul]
    simp only [evalVars] at hE hE' this ⊢
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, hE, hE', this]; ring
  · rcases Finset.mem_union.1 (MvPolynomial.support_add hd) with h | h
    · obtain ⟨d₁, h₁, d₂, h₂, rfl⟩ := exists_add_of_mem_support_mul h
      rw [eq_of_mem_support_monomial h₂, radiusRatio_add, radiusRatio_add, hs d₁ h₁]
    · obtain ⟨d₁, h₁, d₂, h₂, rfl⟩ := exists_add_of_mem_support_mul h
      rw [eq_of_mem_support_monomial h₂, radiusRatio_add, radiusRatio_add, hs' d₁ h₁, mul_comm]

theorem hasConstantRadiusRatioRep_algebraMap (c c' : ι → ℝ) (r : k) : HasConstantRadiusRatioRep i v η c c' (algebraMap k K' r) := by
  have hr : algebraMap k K r ∈ η.R := by
    by_cases h0 : r = 0
    · rw [h0, map_zero]; exact η.R.zero_mem
    by_contra hn
    have h1 := η.junk _ hn
    rcases η.triv with h | h
    · rw [h r] at h1
      have h2 : vk r = 0 := by exact_mod_cast h1
      exact h0 ((Valuation.zero_iff vk).1 h2)
    · rw [h r h0] at h1; exact one_ne_zero h1
  refine ⟨MvPolynomial.monomial 0 (algebraMap k K r), 0, coeffsMem_monomial 0 hr, ?_, fun d hd => ?_⟩
  · rw [evalVars_monomial, AlgHom.commutes]
    try simp [E]
  · rw [eq_of_mem_support_monomial hd]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormsContinuousAlongGaussPoints
