import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RenameMapExponentBox
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] (z : Subalgebra k K) [IsLocalRing z] {σ : Type}

theorem residueSeries_monomialProduct {ρ D : ℕ} {F G : Fin ρ → MvPowerSeries σ K} (hF : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (α : Fin ρ →₀ ℕ) :
    residueSeries z (monomialProduct D F G α) = monomialProduct D (fun i => residueSeries z (F i)) (fun i => residueSeries z (G i)) α := by
  unfold monomialProduct
  rw [residueSeries_prod z _ _ fun i _ => hasCoeffsIn_mul z (hasCoeffsIn_pow z (hF i) _) (hasCoeffsIn_pow z (hG i) _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [residueSeries_mul z (hasCoeffsIn_pow z (hF i) _) (hasCoeffsIn_pow z (hG i) _), residueSeries_pow z (hF i), residueSeries_pow z (hG i)]

theorem hasCoeffsIn_monomialProduct {ρ D : ℕ} {F G : Fin ρ → MvPowerSeries σ K} (hF : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (α : Fin ρ →₀ ℕ) : HasCoeffsIn (z : Set K) (monomialProduct D F G α) :=
  hasCoeffsIn_prod z _ _ fun i _ => hasCoeffsIn_mul z (hasCoeffsIn_pow z (hF i) _) (hasCoeffsIn_pow z (hG i) _)

theorem residueSeries_homogenizedSum {ρ D : ℕ} {F G : Fin ρ → MvPowerSeries σ K} (hF : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (q : MvPolynomial (Fin ρ) K) (hq : ∀ α, q.coeff α ∈ z)
    (qb : MvPolynomial (Fin ρ) (IsLocalRing.ResidueField z))
    (hqb : ∀ α, qb.coeff α = IsLocalRing.residue z ⟨q.coeff α, hq α⟩)
    (h1 : q.support ⊆ exponentBox ρ D) (h2 : qb.support ⊆ exponentBox ρ D) :
    residueSeries z (homogenizedSum q D F G) = homogenizedSum qb D (fun i => residueSeries z (F i)) (fun i => residueSeries z (G i)) := by
  rw [homogenizedSum_eq_sum_exponentBox h1, homogenizedSum_eq_sum_exponentBox h2,
    residueSeries_sum z _ _ fun α _ => hasCoeffsIn_mul z (hasCoeffsIn_C z (hq α)) (hasCoeffsIn_monomialProduct z hF hG α)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [residueSeries_mul z (hasCoeffsIn_C z (hq α)) (hasCoeffsIn_monomialProduct z hF hG α), residueSeries_C z (hq α), residueSeries_monomialProduct z hF hG, hqb]

noncomputable def residuePolynomial {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) : MvPolynomial (Fin ρ) (IsLocalRing.ResidueField z) :=
  ∑ α ∈ q.support, MvPolynomial.monomial α
    (IsLocalRing.residue z (by classical exact if h : q.coeff α ∈ z then (⟨_, h⟩ : z) else 0))

theorem coeff_residuePolynomial {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (hq : ∀ α, q.coeff α ∈ z) (α : Fin ρ →₀ ℕ) :
    (residuePolynomial z q).coeff α = IsLocalRing.residue z ⟨q.coeff α, hq α⟩ := by
  classical
  unfold residuePolynomial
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

theorem support_residuePolynomial_subset {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) : (residuePolynomial z q).support ⊆ q.support := by
  classical
  intro α hα
  by_contra h
  rw [MvPolynomial.mem_support_iff] at hα
  apply hα
  unfold residuePolynomial
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun b hb => by
    rw [MvPolynomial.coeff_monomial, if_neg (fun (h' : b = α) => h (h' ▸ hb))]

noncomputable def liftResiduePolynomial {ρ : ℕ} (qb : MvPolynomial (Fin ρ) (IsLocalRing.ResidueField z)) : MvPolynomial (Fin ρ) K :=
  ∑ α ∈ qb.support, MvPolynomial.monomial α
    (((IsLocalRing.residue_surjective (R := z) (qb.coeff α)).choose : z) : K)

theorem coeff_liftResiduePolynomial {ρ : ℕ} (qb : MvPolynomial (Fin ρ) (IsLocalRing.ResidueField z)) (α : Fin ρ →₀ ℕ) :
    (liftResiduePolynomial z qb).coeff α = if α ∈ qb.support then
      (((IsLocalRing.residue_surjective (R := z) (qb.coeff α)).choose : z) : K) else 0 := by
  classical
  unfold liftResiduePolynomial
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  split_ifs with hα
  · rw [Finset.sum_eq_single α]
    · rw [if_pos rfl]
    · intro b _ hb; rw [if_neg hb]
    · intro h; exact absurd hα h
  · exact Finset.sum_eq_zero fun b hb => if_neg (fun (h : b = α) => hα (h ▸ hb))

theorem coeff_liftResiduePolynomial_mem {ρ : ℕ} (qb : MvPolynomial (Fin ρ) (IsLocalRing.ResidueField z)) (α : Fin ρ →₀ ℕ) :
    (liftResiduePolynomial z qb).coeff α ∈ z := by
  rw [coeff_liftResiduePolynomial]; split_ifs
  · exact Subtype.mem _
  · exact z.zero_mem

theorem coeff_eq_residue_coeff_liftResiduePolynomial {ρ : ℕ} (qb : MvPolynomial (Fin ρ) (IsLocalRing.ResidueField z)) (α : Fin ρ →₀ ℕ) :
    qb.coeff α = IsLocalRing.residue z ⟨(liftResiduePolynomial z qb).coeff α, coeff_liftResiduePolynomial_mem z qb α⟩ := by
  classical
  by_cases hα : α ∈ qb.support
  · have e : (⟨(liftResiduePolynomial z qb).coeff α, coeff_liftResiduePolynomial_mem z qb α⟩ : z) =
        (IsLocalRing.residue_surjective (R := z) (qb.coeff α)).choose :=
      Subtype.ext (by show (liftResiduePolynomial z qb).coeff α = _; rw [coeff_liftResiduePolynomial, if_pos hα])
    rw [e, (IsLocalRing.residue_surjective (R := z) (qb.coeff α)).choose_spec]
  · have e : (⟨(liftResiduePolynomial z qb).coeff α, coeff_liftResiduePolynomial_mem z qb α⟩ : z) = 0 :=
      Subtype.ext (by show (liftResiduePolynomial z qb).coeff α = ((0 : z) : K); rw [coeff_liftResiduePolynomial, if_neg hα]; rfl)
    rw [e, map_zero, MvPolynomial.notMem_support_iff.mp hα]

theorem support_liftResiduePolynomial_subset {ρ : ℕ} (qb : MvPolynomial (Fin ρ) (IsLocalRing.ResidueField z)) :
    (liftResiduePolynomial z qb).support ⊆ qb.support := by
  intro α hα
  by_contra h
  rw [MvPolynomial.mem_support_iff, coeff_liftResiduePolynomial, if_neg h] at hα
  exact hα rfl

theorem ratiosAlgebraicallyIndependent_residueSeries {ρ : ℕ} {F G : Fin ρ → MvPowerSeries σ K} (h : RatiosAlgIndependent z F G) :
    RatiosAlgebraicallyIndependent (fun i => residueSeries z (F i)) (fun i => residueSeries z (G i)) := by
  have hF : ∀ i, HasCoeffsIn (z : Set K) (F i) := fun i => (h.1 i).1
  have hG : ∀ i, HasCoeffsIn (z : Set K) (G i) := fun i => (h.1 i).2.1
  refine ⟨fun i => (hasUnitCoeff_iff_residueSeries_ne_zero z (hG i)).mp (h.1 i).2.2, fun D qb hqb hd => ?_⟩
  have hs1 : (liftResiduePolynomial z qb).support ⊆ exponentBox ρ D := (support_liftResiduePolynomial_subset z qb).trans (support_subset_exponentBox hd)
  have hdeg : ∀ i, (liftResiduePolynomial z qb).degreeOf i ≤ D := fun i =>
    MvPolynomial.degreeOf_le_iff.mpr fun α hα => (mem_exponentBox α).mp (hs1 hα) i
  obtain ⟨α₀, hα₀⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.mp hqb)
  have hu : ∃ α, IsUnitIn z ((liftResiduePolynomial z qb).coeff α) :=
    ⟨α₀, (isUnitIn_iff_residue_ne_zero z ⟨_, coeff_liftResiduePolynomial_mem z qb α₀⟩).mpr (by
      rw [← coeff_eq_residue_coeff_liftResiduePolynomial]; exact MvPolynomial.mem_support_iff.mp hα₀)⟩
  have hU := h.2 D (liftResiduePolynomial z qb) (coeff_liftResiduePolynomial_mem z qb) hu hdeg
  have hc : HasCoeffsIn (z : Set K) (homogenizedSum (liftResiduePolynomial z qb) D F G) := by
    rw [homogenizedSum_eq_sum_exponentBox hs1]
    exact hasCoeffsIn_sum z _ _ fun α _ =>
      hasCoeffsIn_mul z (hasCoeffsIn_C z (coeff_liftResiduePolynomial_mem z qb α)) (hasCoeffsIn_monomialProduct z hF hG α)
  rw [hasUnitCoeff_iff_residueSeries_ne_zero z hc, residueSeries_homogenizedSum z hF hG (liftResiduePolynomial z qb) (coeff_liftResiduePolynomial_mem z qb) qb (coeff_eq_residue_coeff_liftResiduePolynomial z qb) hs1
    (support_subset_exponentBox hd)] at hU
  exact hU

theorem ratiosAlgIndependent_of_residueSeries {ρ : ℕ} {F G : Fin ρ → MvPowerSeries σ K} (hF : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hG : ∀ i, HasCoeffsIn (z : Set K) (G i)) (h : RatiosAlgebraicallyIndependent (fun i => residueSeries z (F i)) (fun i => residueSeries z (G i))) :
    RatiosAlgIndependent z F G := by
  refine ⟨fun i => ⟨hF i, hG i, (hasUnitCoeff_iff_residueSeries_ne_zero z (hG i)).mpr (h.1 i)⟩, fun D q hq hu hd => ?_⟩
  have hs1 : q.support ⊆ exponentBox ρ D := support_subset_exponentBox hd
  have hs2 : (residuePolynomial z q).support ⊆ exponentBox ρ D := (support_residuePolynomial_subset z q).trans hs1
  have hc : HasCoeffsIn (z : Set K) (homogenizedSum q D F G) := by
    rw [homogenizedSum_eq_sum_exponentBox hs1]
    exact hasCoeffsIn_sum z _ _ fun α _ => hasCoeffsIn_mul z (hasCoeffsIn_C z (hq α)) (hasCoeffsIn_monomialProduct z hF hG α)
  rw [hasUnitCoeff_iff_residueSeries_ne_zero z hc, residueSeries_homogenizedSum z hF hG q hq (residuePolynomial z q) (coeff_residuePolynomial z q hq) hs1 hs2]
  refine h.2 D (residuePolynomial z q) ?_ ?_
  · obtain ⟨α, hα⟩ := hu
    intro h0
    have := coeff_residuePolynomial z q hq α
    rw [h0, MvPolynomial.coeff_zero_apply] at this
    exact ((isUnitIn_iff_residue_ne_zero z ⟨_, hq α⟩).mp hα) this.symm
  · exact fun i => MvPolynomial.degreeOf_le_iff.mpr fun α hα => (mem_exponentBox α).mp (hs2 hα) i

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence
