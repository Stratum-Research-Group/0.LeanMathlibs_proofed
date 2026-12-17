import LargeCharacteristic.Foundations.PBasisFacts
import LargeCharacteristic.Foundations.PBasisLifting
import LargeCharacteristic.Foundations.Substitution
import LargeCharacteristic.Foundations.CentreIdeals
import LargeCharacteristic.Foundations.Hasse
import LargeCharacteristic.Foundations.CompleteLocal
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.Foundations.PowerSeriesRing

noncomputable section

namespace LargeCharacteristic

open IsLocalRing MvPowerSeries

variable {p : ℕ}

section CoefficientField

variable {D : Type*} [CommRing D] [IsLocalRing D] [IsAdicComplete (maximalIdeal D) D]

theorem coefficientField_existsUnique [Fact p.Prime] [CharP D p] [CharP (ResidueField D) p]
    {ι' : Type*} {b : ι' → ResidueField D} (hb : IsPBasis p b) (b' : ι' → D)
    (hb' : ∀ i, residue D (b' i) = b i) :
    ∃! ι : ResidueField D →+* D, (∀ c, residue D (ι c) = c) ∧ ∀ i, ι (b i) = b' i := by
  obtain ⟨φ, ⟨h1, h2⟩, huniq⟩ :=
    hb.existsUnique_lift (maximalIdeal D) (RingHom.id (D ⧸ maximalIdeal D)) b' hb'
  refine ⟨φ, ⟨fun c => RingHom.congr_fun h1 c, h2⟩, fun ψ hψ => huniq ψ ⟨?_, hψ.2⟩⟩
  exact RingHom.ext hψ.1

theorem eq_of_residue_comp_eq [Fact p.Prime] [CharP D p] {R : Type*} [CommRing R] [CharP R p]
    {ι' : Type*} {b : ι' → R} (hb : IsPBasis p b) {φ ψ : R →+* D}
    (hres : (residue D).comp φ = (residue D).comp ψ) (hbase : ∀ i, φ (b i) = ψ (b i)) :
    φ = ψ := by
  obtain ⟨χ, -, huniq⟩ := hb.existsUnique_lift (maximalIdeal D) ((residue D).comp φ)
    (fun i => φ (b i)) (fun i => rfl)
  exact (huniq φ ⟨rfl, fun i => rfl⟩).trans (huniq ψ ⟨hres.symm, fun i => (hbase i).symm⟩).symm

theorem exists_coefficientField [Fact p.Prime] [CharP D p] [CharP (ResidueField D) p] :
    ∃ ι : ResidueField D →+* D, ∀ c, residue D (ι c) = c := by
  obtain ⟨B, hB⟩ := exists_isPBasis (p := p) (ResidueField D)
  obtain ⟨ι, ⟨h, -⟩, -⟩ := coefficientField_existsUnique hB
    (fun x : B => (residue_surjective (x : ResidueField D)).choose)
    (fun x => (residue_surjective (x : ResidueField D)).choose_spec)
  exact ⟨ι, h⟩

end CoefficientField

theorem IsPBasis.exists_dualDerivation [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
    {ι' : Type*} [DecidableEq ι'] {b : ι' → R} (hb : IsPBasis p b) (i : ι') :
    ∃ D : Derivation ℤ R R, (∀ j, D (b j) = if j = i then 1 else 0) ∧ ∀ x, D (x ^ p) = 0 := by
  obtain ⟨D, -, h1, h2⟩ := (taylorMap_isTaylorMap_of_isPBasis hb {i}).exists_derivation
    (fun _ _ h => h) i (Set.mem_singleton i)
  exact ⟨D, h1, h2⟩

theorem PBasis.isPBasis_fractionRing_mvPolynomial [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] {ι' : Type*} {b : ι' → k} (hb : IsPBasis p b) (τ : Type*) :
    IsPBasis p (fun i => algebraMap (MvPolynomial τ k) (FractionRing (MvPolynomial τ k))
      (Sum.elim (fun i => MvPolynomial.C (b i)) MvPolynomial.X i)) :=
  (PBasis.isPBasis_mvPolynomial hb τ).isLocalization (nonZeroDivisors _) _

theorem exists_ringEquiv_mvPowerSeries_of_isRegularLocalRing [Fact p.Prime] (D : Type*)
    [CommRing D] [IsRegularLocalRing D] [IsAdicComplete (maximalIdeal D) D] [CharP D p]
    [CharP (ResidueField D) p] :
    ∃ n : ℕ, ringKrullDim D = n ∧ Nonempty (MvPowerSeries (Fin n) (ResidueField D) ≃+* D) := by
  obtain ⟨ι, hι⟩ := exists_coefficientField (p := p) (D := D)
  obtain ⟨n, t, hn, ht⟩ := IsRegularLocalRing.exists_span_eq_maximalIdeal D
  have htm : ∀ i, t i ∈ maximalIdeal D := fun i => ht ▸ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨Φ, ⟨hΦ, hΦX, -⟩, -⟩ := substitution_existsUnique ι (maximalIdeal D) t htm
  exact ⟨n, hn, ⟨RingEquiv.ofBijective Φ (cohen_bijective ι hι hn t ht Φ hΦ hΦX)⟩⟩

theorem mvPowerSeries_isRegularLocalRing_isDomain {k : Type*} [Field k] (σ : Type*)
    [Fintype σ] :
    IsRegularLocalRing (MvPowerSeries σ k) ∧ IsDomain (MvPowerSeries σ k) ∧
      IsIntegrallyClosed (MvPowerSeries σ k) ∧
      ringKrullDim (MvPowerSeries σ k) = Fintype.card σ :=
  ⟨isRegularLocalRing_mvPowerSeries σ k, NoZeroDivisors.to_isDomain _, mvPowerSeries_isIntegrallyClosed σ,
    ringKrullDim_mvPowerSeries σ k⟩

end LargeCharacteristic

end
