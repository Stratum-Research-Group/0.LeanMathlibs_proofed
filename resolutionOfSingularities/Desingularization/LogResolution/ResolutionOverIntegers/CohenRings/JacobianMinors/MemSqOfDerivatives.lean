import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.DifferentialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.KerCotangentInjective
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift

open MvPolynomial IsLocalRing KaehlerDifferential TensorProduct

universe u

variable (p : ℕ) [hp : Fact p.Prime]

theorem memSqSupSpanPOfDerivativesMem_of_kerCotangentToTensorInjective (hC : KerCotangentToTensorInjective.{u} p) (hPB : BaseModPHasPBasis.{u} p) : MemSqSupSpanPOfDerivativesMem.{u} p := by
  intro Λ κ _ _ _ _ red e m s t φ hB D hD N Q hQ hpQ f hf hdf
  have hex := exists_pow_mul_monomial_expansion p s t (hPB Λ κ red e m s t φ hB)
  have hker : RingHom.ker (polynomialModPMk Λ p N) ≤ Q := by
    rw [Ideal.mk_ker]; exact (Ideal.span_singleton_le_iff_mem _).2 hpQ
  let Qb : Ideal (PolynomialModP Λ p N) := Q.map (polynomialModPMk Λ p N)
  have hQb : Qb.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hmemQb : ∀ g, g ∈ Q → polynomialModPMk Λ p N g ∈ Qb := fun g hg => Ideal.mem_map_of_mem _ hg
  let L := Localization.AtPrime Qb
  have hp0 : ((p : ℕ) : PolynomialModP Λ p N) = 0 := by simpa using polynomialModPMk_natCast_mul (Λ := Λ) (p := p) (N := N) 1
  have hnt : Nontrivial (PolynomialModP Λ p N) := by
    refine ⟨⟨0, 1, fun h => hQb.ne_top ?_⟩⟩
    rw [Ideal.eq_top_iff_one, ← h]; exact Qb.zero_mem
  have : CharP (PolynomialModP Λ p N) p := (CharP.charP_iff_prime_eq_zero hp.out).2 hp0
  let _ : Algebra (ZMod p) (PolynomialModP Λ p N) := ZMod.algebra _ p
  let δ : Derivation (ZMod p) (PolynomialModP Λ p N) Ω[L⁄ZMod p] :=
    (KaehlerDifferential.D (ZMod p) L).compAlgebraMap _
  have hform := hasDifferentialExpansion_of_isDualToCoordinates (p := p) (s := s) (t := t) (D := D) (δ := δ) hD hex f
  unfold HasDifferentialExpansion at hform
  have hdf' : ∀ i, derivativeRowDerivation D i f ∈ Q := fun i => by rw [derivativeRowDerivation_apply]; exact hdf i
  set x : L := algebraMap (PolynomialModP Λ p N) L (polynomialModPMk Λ p N f) with hxdef
  have hmax : ∀ g, g ∈ Q → algebraMap (PolynomialModP Λ p N) L (polynomialModPMk Λ p N g) ∈ maximalIdeal L :=
    fun g hg => by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ (hmemQb g hg)
  have hkerL : RingHom.ker (algebraMap L (ResidueField L)) = maximalIdeal L := by
    rw [ResidueField.algebraMap_eq, ker_residue]
  have hxk : x ∈ RingHom.ker (algebraMap L (ResidueField L)) := by rw [hkerL]; exact hmax f hf
  have h1 : kerCotangentToTensor (ZMod p) L (ResidueField L)
      ((RingHom.ker (algebraMap L (ResidueField L))).toCotangent ⟨x, hxk⟩) = 0 := by
    rw [kerCotangentToTensor_toCotangent]
    have hD' : KaehlerDifferential.D (ZMod p) L x = δ (polynomialModPMk Λ p N f) := rfl
    rw [hD', hform, tmul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← algebraMap_smul L, tmul_smul, smul_tmul', Algebra.smul_def, mul_one,
      ResidueField.algebraMap_eq, (residue_eq_zero_iff _).2 (hmax _ (hdf' i)), zero_tmul]
  have h2 := hC L (h1.trans (map_zero _).symm)
  rw [Ideal.toCotangent_eq_zero] at h2
  have h3 : x ∈ (maximalIdeal L) ^ 2 := by rw [← hkerL]; exact h2
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow] at h3
  obtain ⟨⟨a, sa⟩, ha⟩ := (IsLocalization.mem_map_algebraMap_iff Qb.primeCompl L).1 h3
  simp only [hxdef, ← map_mul] at ha
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists Qb.primeCompl L).1 ha
  obtain ⟨h, hh⟩ := Ideal.Quotient.mk_surjective ((c : PolynomialModP Λ p N) * (sa : PolynomialModP Λ p N))
  have hw : (c : PolynomialModP Λ p N) * (sa : PolynomialModP Λ p N) ∉ Qb := Qb.primeCompl.mul_mem c.2 sa.2
  refine ⟨h, fun hQh => hw (hh ▸ hmemQb h hQh), ?_⟩
  have hmk : polynomialModPMk Λ p N (h * f) ∈ (Q ^ 2).map (polynomialModPMk Λ p N) := by
    rw [Ideal.map_pow, map_mul]
    show Ideal.Quotient.mk _ h * _ ∈ Qb ^ 2
    rw [hh, mul_assoc, mul_comm (sa : PolynomialModP Λ p N), hc]
    exact (Qb ^ 2).mul_mem_left _ a.2
  obtain ⟨q, hq, hqe⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hmk
  have hsub : h * f - q ∈ Ideal.span {(p : MvPolynomial (Fin N) Λ)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]; exact sub_eq_zero.2 hqe.symm
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hsub
  refine ⟨r, ?_⟩
  rw [hr]; simpa using hq

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
