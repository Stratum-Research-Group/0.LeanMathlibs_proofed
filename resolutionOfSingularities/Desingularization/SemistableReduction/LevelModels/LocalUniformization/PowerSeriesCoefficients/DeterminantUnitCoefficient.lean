import Desingularization.MathlibCompat.RingHom
import Desingularization.MathlibCompat.RingHom
import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionRankConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesDeformation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveCodimZero
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def liftToSubalgebra (z : Subalgebra vk.integer K) {σ : Type} (F : MvPowerSeries σ K) (h : HasCoeffsIn (z : Set K) F) : MvPowerSeries σ z :=
  fun d => ⟨coeff d F, h d⟩

lemma coeff_liftToSubalgebra (z : Subalgebra vk.integer K) {σ : Type} (F : MvPowerSeries σ K) (h : HasCoeffsIn (z : Set K) F) (d : σ →₀ ℕ) :
    coeff d (liftToSubalgebra z F h) = ⟨coeff d F, h d⟩ := rfl

lemma map_val_liftToSubalgebra (z : Subalgebra vk.integer K) {σ : Type} (F : MvPowerSeries σ K) (h : HasCoeffsIn (z : Set K) F) :
    MvPowerSeries.map z.val.toRingHom (liftToSubalgebra z F h) = F := by
  ext d
  rw [coeff_map, coeff_liftToSubalgebra]
  rfl

lemma hasCoeffsIn_mul (z : Subalgebra vk.integer K) {σ : Type} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F)
    (hG : HasCoeffsIn (z : Set K) G) : HasCoeffsIn (z : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact z.sum_mem fun p _ => z.mul_mem (hF _) (hG _)

lemma exists_isUnitIn_entry_of_isUnitIn_det (hB : SpecLocalizationProperties vk) (z : Subalgebra vk.integer K) (hz : IsLocalSubalgebra z) {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) (hM : ∀ i l, M i l ∈ z) (hdet : IsUnitIn z M.det) (i : ι) : ∃ l, IsUnitIn z (M i l) := by
  have : IsLocalRing z := hB.loc_iff.1 hz
  let M' : Matrix ι ι z := fun i l => ⟨M i l, hM i l⟩
  have hMM : z.val.toRingHom.mapMatrix M' = M := by ext i l; rfl
  have h1 : (z.val.toRingHom (M'.det) : K) = M.det := by rw [RingHom.map_det, hMM]
  have hu : IsUnit M'.det := (hB.isU_iff M'.det).1 (by rw [← h1] at hdet; exact hdet)
  by_contra hno
  push Not at hno
  have h2 : (IsLocalRing.residue z) M'.det ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu
  apply h2
  rw [RingHom.map_det]
  refine Matrix.det_eq_zero_of_row_eq_zero i fun l => ?_
  show IsLocalRing.residue z (M' i l) = 0
  rw [IsLocalRing.residue_eq_zero_iff]
  intro hu'
  exact hno l ((hB.isU_iff (M' i l)).2 hu')

lemma hasUnitCoeff_homogenization_of_isUnitIn_det (hB : SpecLocalizationProperties vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) {σ : Type} [Finite σ] (z : Subalgebra vk.integer K) (hz : IsLocalSubalgebra z) {ρ : ℕ}
    (G H : Fin ρ → MvPowerSeries σ K) (a : Fin ρ → σ) (hG : ∀ i, HasCoeffsIn (z : Set K) (G i))
    (hG1 : ∀ i, constantCoeff (G i) = 1) (hH : ∀ i, HasCoeffsIn (z : Set K) (H i))
    (hdet : IsUnitIn z (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (H i))))
    (D : ℕ) (q : MvPolynomial (Fin ρ) K) (hq : ∀ α, q.coeff α ∈ z) (hu : ∃ α, IsUnitIn z (q.coeff α))
    (hD : ∀ i, q.degreeOf i ≤ D) : HasUnitCoeff z (homogenization q D (fun i => G i * H i) G) := by
  classical
  have : IsLocalRing z := hB.loc_iff.1 hz
  let ι := MvPowerSeries.map (σ := σ) z.val.toRingHom
  let G' := fun i => liftToSubalgebra z (G i) (hG i)
  let H' := fun i => liftToSubalgebra z (H i) (hH i)
  let c : (Fin ρ →₀ ℕ) → z := fun α => ⟨q.coeff α, hq α⟩
  let S' : MvPowerSeries σ z := ∑ α ∈ q.support, C (c α) * ∏ i, (G' i * H' i) ^ α i * G' i ^ (D - α i)
  have hS : homogenization q D (fun i => G i * H i) G = ι S' := by
    simp only [homogenization, S', ι, RingHom.map_finsetSum, map_mul, map_prod, map_pow, map_C, G', H', map_val_liftToSubalgebra]
    rfl
  let ψ := MvPowerSeries.map (σ := σ) (IsLocalRing.residue z)
  let Gb := fun i => ψ (G' i)
  let Hb := fun i => ψ (H' i)
  have hψS : ψ S' = (∏ i, Gb i ^ D) *
      ∑ α ∈ q.support, C (IsLocalRing.residue z (c α)) * ∏ i, Hb i ^ α i := by
    simp only [S', ψ.map_finsetSum, map_mul, map_prod, map_pow, map_C]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hα' : ∀ i, α i ≤ D := fun i => (MvPolynomial.monomial_le_degreeOf i hα).trans (hD i)
    have : ∀ i, (ψ (G' i) * ψ (H' i)) ^ α i * ψ (G' i) ^ (D - α i) = Hb i ^ α i * Gb i ^ D := by
      intro i
      rw [mul_pow, mul_comm (ψ (G' i) ^ α i), mul_assoc, ← pow_add, Nat.add_sub_cancel' (hα' i)]
    have hC : ψ (C (c α)) = C (IsLocalRing.residue z (c α)) := map_C _ _
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_mul_distrib, hC]
    ring
  let M' : Matrix (Fin ρ) (Fin ρ) z := Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (H' i)
  have hMK : z.val.toRingHom.mapMatrix M' = Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (H i) := by
    ext i l; rfl
  have h1 : ((M'.det : z) : K) = Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (H i)) := by
    rw [← hMK, ← RingHom.map_det]; rfl
  have hu' : IsUnit M'.det := (hB.isU_iff M'.det).1 (by rw [h1]; exact hdet)
  have hdetb : Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (Hb i)) ≠ 0 := by
    have h2 : (IsLocalRing.residue z).mapMatrix M' = Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (Hb i) := by
      ext i l; simp [M', Hb, ψ, coeff_map]
    rw [← h2, ← RingHom.map_det]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu'
  have hind : AlgebraicIndependent (IsLocalRing.ResidueField z) Hb := hPowerSeriesExtension.indep Hb a hdetb
  let qb : MvPolynomial (Fin ρ) (IsLocalRing.ResidueField z) :=
    ∑ α ∈ q.support, MvPolynomial.monomial α (IsLocalRing.residue z (c α))
  have hqb : qb ≠ 0 := by
    obtain ⟨α₀, hα₀⟩ := hu
    have hmem : α₀ ∈ q.support := MvPolynomial.mem_support_iff.2 hα₀.2.1
    intro h0
    have h3 : MvPolynomial.coeff α₀ qb = IsLocalRing.residue z (c α₀) := by
      simp only [qb, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' q.support α₀, if_pos hmem]
    have h4 : IsUnit (c α₀) := (hB.isU_iff (c α₀)).1 hα₀
    rw [h0, MvPolynomial.coeff_zero_apply] at h3
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 h4 h3.symm
  have heval : MvPolynomial.aeval Hb qb =
      ∑ α ∈ q.support, C (IsLocalRing.residue z (c α)) * ∏ i, Hb i ^ α i := by
    simp only [qb, map_sum, MvPolynomial.aeval_monomial]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    rfl
  have hne : MvPolynomial.aeval Hb qb ≠ 0 := fun h => hqb (hind (h.trans (map_zero _).symm))
  have hunit : IsUnit (∏ i, Gb i ^ D) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_prod]
    have : ∀ i, constantCoeff (Gb i) = 1 := by
      intro i
      simp only [Gb, ψ, constantCoeff_map]
      have : constantCoeff (G' i) = 1 := by
        apply Subtype.ext
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_liftToSubalgebra]
        simp [hG1 i]
      rw [this, map_one]
    simp [this]
  have hψne : ψ S' ≠ 0 := by
    rw [hψS, ← heval]
    intro h
    exact hne ((hunit.mul_right_eq_zero).1 h)
  obtain ⟨d, hd⟩ : ∃ d, coeff d (ψ S') ≠ 0 := by
    by_contra h
    push Not at h
    exact hψne (MvPowerSeries.ext fun d => by simp [h d])
  rw [coeff_map, IsLocalRing.residue_ne_zero_iff_isUnit] at hd
  refine ⟨d, ?_⟩
  rw [hS]
  simp only [ι, coeff_map]
  exact (hB.isU_iff _).2 hd

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveCodimZero
