import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.Flatness
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.UnramifiedRegularity
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.FlatnessOverIntPolynomials
section

open MvPolynomial

universe u

variable {n : ℕ} {S : Type u} [CommRing S] [Algebra (MvPolynomial (Fin n) ℤ) S]
  [Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S] [Algebra.EssFiniteType (MvPolynomial (Fin n) ℤ) S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.flat_over_intMvPolynomial : Module.Flat (MvPolynomial (Fin n) ℤ) S := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.flat_of_formallySmooth_of_essFiniteType _ _

omit [Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.isNoetherianRing_of_essFiniteType_intMvPolynomial (n : ℕ) (S : Type u) [CommRing S] [Algebra (MvPolynomial (Fin n) ℤ) S]
    [Algebra.EssFiniteType (MvPolynomial (Fin n) ℤ) S] : IsNoetherianRing S :=
  Algebra.EssFiniteType.isNoetherianRing (MvPolynomial (Fin n) ℤ) S

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.not_mem_minimalPrimes (P Q : Ideal S) [hP : P.IsPrime] [hQ : Q.IsPrime] (hPQ : P ≤ Q) (p : ℤ) (hp : p ≠ 0)
    (i : Fin n) (w : S) (hFF : (p : S) - algebraMap (MvPolynomial (Fin n) ℤ) S (X i) * w ∈ P)
    (hti : algebraMap (MvPolynomial (Fin n) ℤ) S (X i) ∈ Q) : P ∉ minimalPrimes S := by
  intro hmin
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.flat_over_intMvPolynomial (n := n) (S := S)
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.isNoetherianRing_of_essFiniteType_intMvPolynomial n S
  have hreg : IsRegularLocalRing (Localization.AtPrime Q) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.isRegularLocalRing_localization_of_unramified (MvPolynomial (Fin n) ℤ) S Q inferInstance
  have hdom : IsDomain (Localization.AtPrime Q) := _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
  set L := Localization.AtPrime Q
  set P0 := (⊥ : Ideal L).comap (algebraMap S L)
  have hP0 : P0.IsPrime := Ideal.comap_isPrime _ _
  have hdis : Disjoint (Q.primeCompl : Set S) (P : Set S) := by
    rw [Set.disjoint_left]; intro a ha hb; exact ha (hPQ hb)
  have hP0P : P0 ≤ P := by
    have := IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl L hP hdis
    rw [← this]
    exact Ideal.comap_mono bot_le
  have hPP0 : P ≤ P0 := hmin.2 ⟨hP0, bot_le⟩ hP0P
  have hz : algebraMap S L ((p : S) - algebraMap (MvPolynomial (Fin n) ℤ) S (X i) * w) = 0 := by
    have := hPP0 hFF
    simpa [P0] using this
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl L _).1 hz
  have hrel : ((p : ℤ) : S) * (m : S) = algebraMap (MvPolynomial (Fin n) ℤ) S (X i) * ((m : S) * w) := by
    linear_combination hm
  let τ := algebraMap (MvPolynomial (Fin n) ℤ) S
  have hτ : τ.Flat := by
    show @Module.Flat _ _ _ _ τ.toAlgebra.toModule
    convert _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.flat_over_intMvPolynomial (n := n) (S := S)
    exact Algebra.algebra_ext _ _ (fun _ => rfl)
  have hmem := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_span_X_of_intCast_mul_eq τ hτ i p hp hrel
  have : (m : S) ∈ Q := by
    have hle : Ideal.span {τ (X i)} ≤ Q := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hti
    exact hle hmem
  exact m.2 this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.height_comap_eq_one (FF : S) (P Q : Ideal S) [hP : P.IsPrime] [hQ : Q.IsPrime] (hPs : P = Ideal.span {FF})
    (hPQ : P ≤ Q) (p : ℤ) (hp : p ≠ 0) (i : Fin n) (w : S)
    (hFF : FF = (p : S) - algebraMap (MvPolynomial (Fin n) ℤ) S (X i) * w)
    (hti : algebraMap (MvPolynomial (Fin n) ℤ) S (X i) ∈ Q) :
    (P.comap (algebraMap (MvPolynomial (Fin n) ℤ) S)).height = 1 := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.flat_over_intMvPolynomial (n := n) (S := S)
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.isNoetherianRing_of_essFiniteType_intMvPolynomial n S
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.height_eq_height_comap_of_unramified (MvPolynomial (Fin n) ℤ) S P]
  have h1 : P.height ≤ 1 := by
    rw [hPs]
    refine Ideal.height_span_singleton_le_one fun hu => hP.ne_top ?_
    rw [hPs, Ideal.span_singleton_eq_top]; exact hu
  have h0 : P.height ≠ 0 := by
    rw [Ne, Ideal.height_eq_zero_iff]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.not_mem_minimalPrimes P Q hPQ p hp i w ?_ hti
    rw [← hFF, hPs]; exact Ideal.subset_span rfl
  exact le_antisymm h1 (Order.one_le_iff_ne_zero.2 h0)

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.FlatnessOverIntPolynomials
