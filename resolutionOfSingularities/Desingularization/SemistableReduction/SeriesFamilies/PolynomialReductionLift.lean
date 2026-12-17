import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.SeriesFamilies.MapRenameBox
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.RatioIndependence
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] (z : Subalgebra k K) [IsLocalRing z] {σ : Type}

theorem reduction_pairMonomial {ρ D : ℕ} {F G : Fin ρ → MvPowerSeries σ K} (hF : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (α : Fin ρ →₀ ℕ) :
    reduction z (pairMonomial D F G α) = pairMonomial D (fun i => reduction z (F i)) (fun i => reduction z (G i)) α := by
  unfold pairMonomial
  rw [reduction_prod z _ _ fun i _ => hasCoeffsIn_mul z (hasCoeffsIn_pow z (hF i) _) (hasCoeffsIn_pow z (hG i) _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [reduction_mul z (hasCoeffsIn_pow z (hF i) _) (hasCoeffsIn_pow z (hG i) _), reduction_pow z (hF i), reduction_pow z (hG i)]

theorem hasCoeffsIn_pairMonomial {ρ D : ℕ} {F G : Fin ρ → MvPowerSeries σ K} (hF : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (α : Fin ρ →₀ ℕ) : HasCoeffsIn (z : Set K) (pairMonomial D F G α) :=
  hasCoeffsIn_prod z _ _ fun i _ => hasCoeffsIn_mul z (hasCoeffsIn_pow z (hF i) _) (hasCoeffsIn_pow z (hG i) _)

theorem reduction_homogeneousForm {ρ D : ℕ} {F G : Fin ρ → MvPowerSeries σ K} (hF : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (q : MvPolynomial (Fin ρ) K) (hq : ∀ α, q.coeff α ∈ z)
    (qb : MvPolynomial (Fin ρ) (IsLocalRing.ResidueField z))
    (hqb : ∀ α, qb.coeff α = IsLocalRing.residue z ⟨q.coeff α, hq α⟩)
    (h1 : q.support ⊆ box ρ D) (h2 : qb.support ⊆ box ρ D) :
    reduction z (homogeneousForm q D F G) = homogeneousForm qb D (fun i => reduction z (F i)) (fun i => reduction z (G i)) := by
  rw [homogeneousForm_eq_sum_box h1, homogeneousForm_eq_sum_box h2,
    reduction_sum z _ _ fun α _ => hasCoeffsIn_mul z (hasCoeffsIn_C z (hq α)) (hasCoeffsIn_pairMonomial z hF hG α)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [reduction_mul z (hasCoeffsIn_C z (hq α)) (hasCoeffsIn_pairMonomial z hF hG α), reduction_C z (hq α), reduction_pairMonomial z hF hG, hqb]

noncomputable def reducePolynomial {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) : MvPolynomial (Fin ρ) (IsLocalRing.ResidueField z) :=
  ∑ α ∈ q.support, MvPolynomial.monomial α
    (IsLocalRing.residue z (by classical exact if h : q.coeff α ∈ z then (⟨_, h⟩ : z) else 0))

theorem coeff_reducePolynomial {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (hq : ∀ α, q.coeff α ∈ z) (α : Fin ρ →₀ ℕ) :
    (reducePolynomial z q).coeff α = IsLocalRing.residue z ⟨q.coeff α, hq α⟩ := by
  classical
  unfold reducePolynomial
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hα : α ∈ q.support
  · rw [Finset.sum_eq_single α]
    · rw [if_pos rfl, dif_pos (hq α)]
    · intro b _ hb; rw [if_neg hb]
    · intro h; exact absurd hα h
  · rw [Finset.sum_eq_zero fun b hb => if_neg (fun (h : b = α) => hα (h ▸ hb))]
    have h0 : q.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
    have : (⟨q.coeff α, hq α⟩ : z) = 0 := Subtype.ext h0
    rw [this, map_zero]

theorem support_reducePolynomial_subset {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) : (reducePolynomial z q).support ⊆ q.support := by
  classical
  intro α hα
  by_contra h
  rw [MvPolynomial.mem_support_iff] at hα
  apply hα
  unfold reducePolynomial
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun b hb => by rw [MvPolynomial.coeff_monomial, if_neg (fun (h' : b = α) => h (h' ▸ hb))]

noncomputable def liftPolynomial {ρ : ℕ} (qb : MvPolynomial (Fin ρ) (IsLocalRing.ResidueField z)) : MvPolynomial (Fin ρ) K :=
  ∑ α ∈ qb.support, MvPolynomial.monomial α
    (((IsLocalRing.residue_surjective (R := z) (qb.coeff α)).choose : z) : K)

theorem coeff_liftPolynomial {ρ : ℕ} (qb : MvPolynomial (Fin ρ) (IsLocalRing.ResidueField z)) (α : Fin ρ →₀ ℕ) :
    (liftPolynomial z qb).coeff α = if α ∈ qb.support then
      (((IsLocalRing.residue_surjective (R := z) (qb.coeff α)).choose : z) : K) else 0 := by
  classical
  unfold liftPolynomial
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  split_ifs with hα
  · rw [Finset.sum_eq_single α]
    · rw [if_pos rfl]
    · intro b _ hb; rw [if_neg hb]
    · intro h; exact absurd hα h
  · exact Finset.sum_eq_zero fun b hb => if_neg (fun (h : b = α) => hα (h ▸ hb))

theorem coeff_liftPolynomial_mem {ρ : ℕ} (qb : MvPolynomial (Fin ρ) (IsLocalRing.ResidueField z)) (α : Fin ρ →₀ ℕ) :
    (liftPolynomial z qb).coeff α ∈ z := by
  rw [coeff_liftPolynomial]; split_ifs
  · exact Subtype.mem _
  · exact z.zero_mem

theorem coeff_eq_residue_coeff_liftPolynomial {ρ : ℕ} (qb : MvPolynomial (Fin ρ) (IsLocalRing.ResidueField z)) (α : Fin ρ →₀ ℕ) :
    qb.coeff α = IsLocalRing.residue z ⟨(liftPolynomial z qb).coeff α, coeff_liftPolynomial_mem z qb α⟩ := by
  classical
  by_cases hα : α ∈ qb.support
  · have e : (⟨(liftPolynomial z qb).coeff α, coeff_liftPolynomial_mem z qb α⟩ : z) = (IsLocalRing.residue_surjective (R := z) (qb.coeff α)).choose :=
      Subtype.ext (by show (liftPolynomial z qb).coeff α = _; rw [coeff_liftPolynomial, if_pos hα])
    rw [e, (IsLocalRing.residue_surjective (R := z) (qb.coeff α)).choose_spec]
  · have e : (⟨(liftPolynomial z qb).coeff α, coeff_liftPolynomial_mem z qb α⟩ : z) = 0 := Subtype.ext (by show (liftPolynomial z qb).coeff α = ((0 : z) : K); rw [coeff_liftPolynomial, if_neg hα]; rfl)
    rw [e, map_zero, MvPolynomial.notMem_support_iff.mp hα]

theorem support_liftPolynomial_subset {ρ : ℕ} (qb : MvPolynomial (Fin ρ) (IsLocalRing.ResidueField z)) :
    (liftPolynomial z qb).support ⊆ qb.support := by
  intro α hα
  by_contra h
  rw [MvPolynomial.mem_support_iff, coeff_liftPolynomial, if_neg h] at hα
  exact hα rfl

theorem ratiosAlgebraicallyIndependent_reduction_of_ratiosAlgIndependentAt {ρ : ℕ} {F G : Fin ρ → MvPowerSeries σ K} (h : RatiosAlgIndependentAt z F G) :
    RatiosAlgebraicallyIndependent (fun i => reduction z (F i)) (fun i => reduction z (G i)) := by
  have hF : ∀ i, HasCoeffsIn (z : Set K) (F i) := fun i => (h.1 i).1
  have hG : ∀ i, HasCoeffsIn (z : Set K) (G i) := fun i => (h.1 i).2.1
  refine ⟨fun i => (hasUnitCoeff_iff_reduction_ne_zero z (hG i)).mp (h.1 i).2.2, fun D qb hqb hd => ?_⟩
  have hs1 : (liftPolynomial z qb).support ⊆ box ρ D := (support_liftPolynomial_subset z qb).trans (support_subset_box hd)
  have hdeg : ∀ i, (liftPolynomial z qb).degreeOf i ≤ D := fun i =>
    MvPolynomial.degreeOf_le_iff.mpr fun α hα => (mem_box α).mp (hs1 hα) i
  obtain ⟨α₀, hα₀⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.mp hqb)
  have hu : ∃ α, Desingularization.LogRegularModels.IsUnitIn z ((liftPolynomial z qb).coeff α) := ⟨α₀, (isUnitIn_iff_residue_ne_zero z ⟨_, coeff_liftPolynomial_mem z qb α₀⟩).mpr (by
    rw [← coeff_eq_residue_coeff_liftPolynomial]; exact MvPolynomial.mem_support_iff.mp hα₀)⟩
  have hU := h.2 D (liftPolynomial z qb) (coeff_liftPolynomial_mem z qb) hu hdeg
  have hc : HasCoeffsIn (z : Set K) (homogeneousForm (liftPolynomial z qb) D F G) := by
    rw [homogeneousForm_eq_sum_box hs1]
    exact hasCoeffsIn_sum z _ _ fun α _ => hasCoeffsIn_mul z (hasCoeffsIn_C z (coeff_liftPolynomial_mem z qb α)) (hasCoeffsIn_pairMonomial z hF hG α)
  rw [hasUnitCoeff_iff_reduction_ne_zero z hc, reduction_homogeneousForm z hF hG (liftPolynomial z qb) (coeff_liftPolynomial_mem z qb) qb (coeff_eq_residue_coeff_liftPolynomial z qb) hs1 (support_subset_box hd)] at hU
  exact hU

theorem ratiosAlgIndependentAt_of_reduction {ρ : ℕ} {F G : Fin ρ → MvPowerSeries σ K} (hF : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (h : RatiosAlgebraicallyIndependent (fun i => reduction z (F i)) (fun i => reduction z (G i))) : RatiosAlgIndependentAt z F G := by
  refine ⟨fun i => ⟨hF i, hG i, (hasUnitCoeff_iff_reduction_ne_zero z (hG i)).mpr (h.1 i)⟩, fun D q hq hu hd => ?_⟩
  have hs1 : q.support ⊆ box ρ D := support_subset_box hd
  have hs2 : (reducePolynomial z q).support ⊆ box ρ D := (support_reducePolynomial_subset z q).trans hs1
  have hc : HasCoeffsIn (z : Set K) (homogeneousForm q D F G) := by
    rw [homogeneousForm_eq_sum_box hs1]
    exact hasCoeffsIn_sum z _ _ fun α _ => hasCoeffsIn_mul z (hasCoeffsIn_C z (hq α)) (hasCoeffsIn_pairMonomial z hF hG α)
  rw [hasUnitCoeff_iff_reduction_ne_zero z hc, reduction_homogeneousForm z hF hG q hq (reducePolynomial z q) (coeff_reducePolynomial z q hq) hs1 hs2]
  refine h.2 D (reducePolynomial z q) ?_ ?_
  · obtain ⟨α, hα⟩ := hu
    intro h0
    have := coeff_reducePolynomial z q hq α
    rw [h0, MvPolynomial.coeff_zero_apply] at this
    exact ((isUnitIn_iff_residue_ne_zero z ⟨_, hq α⟩).mp hα) this.symm
  · exact fun i => MvPolynomial.degreeOf_le_iff.mpr fun α hα => (mem_box α).mp (hs2 hα) i

end Desingularization.SemistableReduction.BallFamilies.RatioIndependence
