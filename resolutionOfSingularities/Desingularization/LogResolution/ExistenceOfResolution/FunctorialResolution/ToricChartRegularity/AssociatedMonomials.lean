import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.Monomials
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.MaximalIdealGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.AssociatedMonomials
open scoped BigOperators
open IsLocalRing

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {r na : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
  {b : Fin na → Fin r → ℤ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.sum_add_sub_generator_mem (hb : ∀ i, b i ∈ Q) (n : Fin na → ℕ) {g : Fin r → ℤ} (hg : g ∈ Q) (i : Fin na)
    (hn : n i ≠ 0) : ∑ j, n j • b j + g - b i ∈ Q := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h1 : n i • b i = (n i - 1) • b i + b i := by
    rw [← succ_nsmul]; congr 1; omega
  rw [h1]
  have h2 : (n i - 1) • b i + b i + ∑ j ∈ Finset.univ.erase i, n j • b j + g - b i =
      (n i - 1) • b i + ∑ j ∈ Finset.univ.erase i, n j • b j + g := by abel
  rw [h2]
  exact Q.add_mem (Q.add_mem (Q.nsmul_mem (hb i) _) (Q.sum_mem fun j _ => Q.nsmul_mem (hb j) _)) hg

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.exists_generator_nonunit_of_not_unit {R : Subalgebra k K} {e : Fin r → Kˣ} (hQR : ∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ R) (hb : ∀ i, b i ∈ Q)
    (hdec : ∀ q ∈ Q, ∃ (n : Fin na → ℕ) (g : Fin r → ℤ), g ∈ Q ∧ -g ∈ Q ∧ q = ∑ i, n i • b i + g)
    (q : Fin r → ℤ) (hq : q ∈ Q) (hU : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q)) :
    ∃ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (b i) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R ∧ q - b i ∈ Q := by
  obtain ⟨n, g, hg, hg', rfl⟩ := hdec q hq
  by_contra hne
  push Not at hne
  apply hU
  have hi : ∀ i, n i ≠ 0 → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (b i) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R := fun i hn hN => hne i hN (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.sum_add_sub_generator_mem hb n hg i hn)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.monomial_sum_nsmul]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.unit_in_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.isUnitIn_prod _ _ fun i _ => ?_) ⟨hQR g hg, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_ne_zero e g, by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.monomial_neg]; exact hQR _ hg'⟩
  by_cases h0 : n i = 0
  · rw [h0, pow_zero]; exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.isUnitIn_pow (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.isUnitIn_of_mem_of_not_mem_nonunits (hQR _ (hb i)) (hi i h0)) _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.exponents_eq_of_associated_monomials {R : Subalgebra k K} {e : Fin r → Kˣ} (hQR : ∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ R) (hb : ∀ i, b i ∈ Q)
    (hdec : ∀ q ∈ Q, ∃ (n : Fin na → ℕ) (g : Fin r → ℤ), g ∈ Q ∧ -g ∈ Q ∧ q = ∑ i, n i • b i + g)
    (huniq : ∀ (n n' : Fin na → ℕ) (g g' : Fin r → ℤ), g ∈ Q → -g ∈ Q → g' ∈ Q → -g' ∈ Q →
      ∑ i, n i • b i + g = ∑ i, n' i • b i + g' → n = n')
    (hM3 : ∀ q ∈ Q, ∀ q' ∈ Q, (∃ w, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R w ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q = w * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q') →
      ∃ c ∈ Q, ∃ d ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e c) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e d) ∧ q + c = q' + d)
    (n n' : Fin na → ℕ) (hsupp : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (b i) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R → n i = 0 ∧ n' i = 0)
    (hw : ∃ w, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R w ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (∑ i, n i • b i) = w * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (∑ i, n' i • b i)) : n = n' := by
  have hsQ : ∀ m : Fin na → ℕ, ∑ i, m i • b i ∈ Q := fun m => Q.sum_mem fun j _ => Q.nsmul_mem (hb j) _
  obtain ⟨c, hc, d, hd, hcU, hdU, hcd⟩ := hM3 _ (hsQ n) _ (hsQ n') hw
  obtain ⟨m, gc, hgc, hgc', rfl⟩ := hdec c hc
  obtain ⟨m', gd, hgd, hgd', rfl⟩ := hdec d hd
  have hm : ∀ (m : Fin na → ℕ) (g : Fin r → ℤ), g ∈ Q → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (∑ j, m j • b j + g)) →
      ∀ i, m i ≠ 0 → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (b i) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R := by
    intro m g hg hU i hi hN
    have hsub := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.sum_add_sub_generator_mem hb m hg i hi
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (∑ j, m j • b j + g) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (b i) * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (∑ j, m j • b j + g - b i) := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_add]; congr 1; abel
    rw [h1] at hU
    exact hN.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.isUnitIn_of_mul_left hU (hQR _ (hb i)) (hQR _ hsub))
  have hsplit : ∀ x y : Fin na → ℕ, ∑ i, (x + y) i • b i = ∑ i, x i • b i + ∑ i, y i • b i := by
    intro x y; simp only [Pi.add_apply, add_nsmul, Finset.sum_add_distrib]
  have key := huniq (n + m) (n' + m') gc gd hgc hgc' hgd hgd' (by
    rw [hsplit, hsplit]
    calc ∑ i, n i • b i + ∑ i, m i • b i + gc = ∑ i, n i • b i + (∑ i, m i • b i + gc) := by abel
      _ = ∑ i, n' i • b i + (∑ i, m' i • b i + gd) := hcd
      _ = _ := by abel)
  funext i
  have hk := congrFun key i
  simp only [Pi.add_apply] at hk
  by_cases hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (b i) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R
  · have h1 : m i = 0 := by
      by_contra h; exact hm m gc hgc hcU i h hI
    have h2 : m' i = 0 := by
      by_contra h; exact hm m' gd hgd hdU i h hI
    omega
  · obtain ⟨h1, h2⟩ := hsupp i hI
    rw [h1, h2]
end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.AssociatedMonomials
