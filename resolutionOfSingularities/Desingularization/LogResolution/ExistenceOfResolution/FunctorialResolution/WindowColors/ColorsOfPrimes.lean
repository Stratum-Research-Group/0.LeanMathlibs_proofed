import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.TiltPointCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.ColorsOfPrimes
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.exists_color_of_mem_prime {s : ℕ} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L : Fin s → Finset (Fin χ.n)} {γ : Fin χ.n → ℕ}
    (hL : χ.IsStrictWithColours X L γ) (Q : Ideal χ.S) [hQ : Q.IsPrime] (hp : ((p : ℕ) : χ.S) ∈ Q) {l : Fin χ.n}
    (hl : l ∈ χ.C.xs) (htl : χ.C.coord l ∈ Q) : ∃ n, ∃ l' ∈ L n, χ.C.coord l' ∈ Q := by
  have hx : (∏ i, χ.C.coord i ^ χ.C.α i) ∈ Q := by
    have h1 : χ.C.coord l ∣ ∏ i, χ.C.coord i ^ χ.C.α i :=
      (dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 (χ.C.α_pos l hl))).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ l))
    obtain ⟨c, hc⟩ := h1
    rw [hc]; exact Q.mul_mem_right c htl
  have hE : χ.C.equation p ∈ Q := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation; exact Q.sub_mem hp (Q.mul_mem_right _ hx)
  have hQz : (⟨Q, hQ⟩ : PrimeSpectrum χ.S) ∈
      Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}))) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.span_singleton_le_iff_mem]
    exact hE
  obtain ⟨y, hy⟩ := hQz
  have h2 : Ideal.comap (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})) y.asIdeal = Q := by
    rw [← PrimeSpectrum.comap_asIdeal, hy]
  have hyQ : ∀ a : χ.S, Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) a ∈ y.asIdeal ↔ a ∈ Q := fun a => by
    rw [← h2, Ideal.mem_comap]
  let y' : Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})) := y
  obtain ⟨I, hI⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (X.π.comap χ.c)
  have hI' : Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} = I := by
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.globalIdealOfSpec_specIdealSheaf I
    rw [← hI, hL.2.2.2.2.1] at h
    exact SetLike.coe_injective h
  have hsupp : y' ∈ (X.π.comap χ.c).support := by
    rw [hI, ← hI']
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.mem_support_specIdealSheaf_span _ y' ((hyQ _).2 hx)
  rw [Scheme.IdealSheafData.support_comap] at hsupp
  have hsupp' : χ.c.base y' ∈ (X.π.support : Set X.V) := hsupp
  obtain ⟨-, -, -, -, -, -, -, -, -, hU, -⟩ := X.crs
  rw [← hU, Set.mem_iUnion] at hsupp'
  obtain ⟨n, hn⟩ := hsupp'
  have hn' : y' ∈ χ.c.base ⁻¹' X.B n := hn
  rw [(hL.2.2.2.2.2.2.2 n).2] at hn'
  simp only [Set.mem_iUnion] at hn'
  obtain ⟨l', hl', hz⟩ := hn'
  exact ⟨n, l', hl', (hyQ _).1 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.mem_zeroLocus_spec_iff _ y').1 hz)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.ColorsOfPrimes
