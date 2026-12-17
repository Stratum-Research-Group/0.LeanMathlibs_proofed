import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ApproximationOnAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormsContinuousAlongGaussPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {η : SeminormPoint vk K}

theorem zpow_mul_pow_toNat_neg_eq_pow_toNat {x : K'} (hx : x ≠ 0) (n : ℤ) : x ^ n * x ^ ((-n).toNat) = x ^ n.toNat := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hx]; congr 1; omega

theorem evalVars_monomial_one_eq_prod [Fintype ι] (D : ι →₀ ℕ) : evalVars i v (MvPolynomial.monomial D 1) = ∏ a, v a ^ D a := by
  simp only [evalVars, MvPolynomial.eval₂_monomial, map_one, one_mul]
  exact Finsupp.prod_fintype _ _ (fun a => pow_zero _)

theorem hasConstantRadiusRatioRep_of_toFun_eq_one [Fintype ι] {c c' : ι → ℝ} (hc : ∀ a, 0 < c a) (hc' : ∀ a, 0 < c' a) {ζ ζ' : SeminormPoint vk K'}
    (hG : IsGaussExtension i v c η ζ) (hG' : IsGaussExtension i v c' η ζ') {g : K} {e : ι → ℤ}
    (ht : i g * ∏ a, v a ^ e a ∈ ζ.R) (h1 : ζ.v (i g * ∏ a, v a ^ e a) = 1)
    (h1' : ζ'.v (i g * ∏ a, v a ^ e a) = 1) : HasConstantRadiusRatioRep i v η c c' (i g * ∏ a, v a ^ e a) := by
  set t := i g * ∏ a, v a ^ e a with ht_def
  have hva : ∀ a, v a ≠ 0 := by
    intro a h
    have := hG.2.2.1 a; rw [h, toFun_zero] at this; exact (hc a).ne' this.symm
  let ep : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a => (e a).toNat
  let em : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a => (-e a).toNat
  have hep : ∀ a, ep a = (e a).toNat := fun a => rfl
  have hem : ∀ a, em a = (-e a).toNat := fun a => rfl
  have hid : evalVars i v (MvPolynomial.monomial ep g) = t * evalVars i v (MvPolynomial.monomial em 1) := by
    rw [evalVars_monomial, evalVars_monomial_one_eq_prod, evalVars_monomial_one_eq_prod, ht_def, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [hep, hem, zpow_mul_pow_toNat_neg_eq_pow_toNat (hva a)]
  have uep := isUnitIn_evalVars_monomial_and_toFun_eq_radiusPow hc hG ep
  have uem := isUnitIn_evalVars_monomial_and_toFun_eq_radiusPow hc hG em
  have uem' := isUnitIn_evalVars_monomial_and_toFun_eq_radiusPow hc' hG' em
  have hg : g ∈ η.R := by
    have e1 : i g = t * evalVars i v (MvPolynomial.monomial em 1) / evalVars i v (MvPolynomial.monomial ep 1) := by
      rw [← hid, evalVars_monomial, mul_div_assoc, div_self uep.1.2.1, mul_one]
    rw [hG.1.1, Subalgebra.mem_comap]
    show i g ∈ ζ.R
    rw [e1, div_eq_mul_inv]
    exact ζ.R.mul_mem (ζ.R.mul_mem ht uem.1.1) uep.1.2.2
  have hP : CoeffsMem η.R (MvPolynomial.monomial ep g) := coeffsMem_monomial ep hg
  have val : ∀ {cc : ι → ℝ} {w : SeminormPoint vk K'}, (∀ a, 0 < cc a) → IsGaussExtension i v cc η w → t ∈ w.R → w.v t = 1 →
      η.v g * radiusPow cc ep = radiusPow cc em := by
    intro cc w hcc hw htw h1w
    have a1 := (eval₂_mem_support_and_toFun_eq_gaussNorm hw hP).2
    change w.v (evalVars i v _) = _ at a1
    rw [gaussNorm_monomial cc (fun a => (hcc a).le) η ep g, hid] at a1
    have um := isUnitIn_evalVars_monomial_and_toFun_eq_radiusPow hcc hw em
    rw [w.mul _ htw _ um.1.1, h1w, one_mul, um.2] at a1
    exact a1.symm
  have ht' : t ∈ ζ'.R := by
    obtain ⟨P, Q, hP, hQ, hd, he⟩ := exists_eq_evalVars_div_of_mem_support hc hG ht
    rw [he]; exact (isUnitIn_and_toFun_div_eq_gaussNorm_div hc' hG' hP hQ hd).2.1
  have v1 := val hc hG ht h1
  have v2 := val hc' hG' ht' h1'
  refine ⟨MvPolynomial.monomial ep g, em, hP, hid, fun d hd => ?_⟩
  rw [eq_of_mem_support_monomial hd]
  have hgne : η.v g ≠ 0 := by
    intro h0; rw [h0, zero_mul] at v1; exact (radiusPow_pos c hc em).ne' v1.symm
  unfold radiusRatio
  rw [← v1, ← v2, mul_div_mul_left _ _ hgne]

theorem hasConstantRadiusRatioRep_of_mem_adjoin {c c' : ι → ℝ} {T : Set K'} (hT : ∀ t ∈ T, HasConstantRadiusRatioRep i v η c c' t) {x : K'}
    (hx : x ∈ Algebra.adjoin vk.integer T) : HasConstantRadiusRatioRep i v η c c' x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hT x hx
  | algebraMap r => rw [IsScalarTower.algebraMap_apply vk.integer k K']; exact hasConstantRadiusRatioRep_algebraMap c c' _
  | add x y _ _ hx hy => exact hasConstantRadiusRatioRep_add hx hy
  | mul x y _ _ hx hy => exact hasConstantRadiusRatioRep_mul hx hy

theorem toFun_eq_of_hasConstantRadiusRatioRep {c c' : ι → ℝ} (hc : ∀ a, 0 < c a) (hc' : ∀ a, 0 < c' a) {ζ ζ' : SeminormPoint vk K'}
    (hG : IsGaussExtension i v c η ζ) (hG' : IsGaussExtension i v c' η ζ') {x : K'} (hx : HasConstantRadiusRatioRep i v η c c' x) (hxR : x ∈ ζ.R)
    (hxR' : x ∈ ζ'.R) : ζ.v x = ζ'.v x := by
  obtain ⟨P, D, hP, hE, hs⟩ := hx
  have val : ∀ {cc : ι → ℝ} {w : SeminormPoint vk K'}, (∀ a, 0 < cc a) → IsGaussExtension i v cc η w → x ∈ w.R →
      w.v x = gaussNorm cc η P / radiusPow cc D := by
    intro cc w hcc hw hxw
    have a1 := (eval₂_mem_support_and_toFun_eq_gaussNorm hw hP).2
    change w.v (evalVars i v P) = _ at a1
    have um := isUnitIn_evalVars_monomial_and_toFun_eq_radiusPow hcc hw D
    rw [hE, w.mul _ hxw _ um.1.1, um.2] at a1
    exact eq_div_of_mul_eq (radiusPow_pos cc hcc D).ne' a1
  rw [val hc hG hxR, val hc' hG' hxR']
  have hr : 0 < radiusRatio c c' D := div_pos (radiusPow_pos c hc D) (radiusPow_pos c' hc' D)
  rw [gaussNorm_eq_mul_of_radiusRatio_eq c c' hc' η P hr hs]
  unfold radiusRatio
  have h1 := (radiusPow_pos c hc D).ne'
  have h2 := (radiusPow_pos c' hc' D).ne'
  field_simp

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormsContinuousAlongGaussPoints
