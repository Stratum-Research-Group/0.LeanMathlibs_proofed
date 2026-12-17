import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.ResidueTranscendenceBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.FormallyEtaleCharts
open MvPolynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.exists_chart_of_formallyEtale {Λ S : Type u} [CommRing Λ] (M : Submonoid ℤ) [IsLocalization M Λ] [CommRing S] {m d : ℕ}
    (p : ℕ) (τ : MvPolynomial (Fin (m + d)) Λ →+* S) (hfe : τ.FormallyEtale) (hfp : τ.FinitePresentation)
    (α : Fin m → ℕ) (gg : S) :
    ∃ C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart (m + d) S, (∀ i, C.coord i = τ (X i)) ∧ (∀ i, C.α (Fin.castAdd d i) = α i) ∧
      (∀ j, C.α (Fin.natAdd m j) = 0) ∧
      C.equation p = (p : S) - (∏ i : Fin m, τ (X (Fin.castAdd d i)) ^ α i) * gg := by
  classical
  let e : Fin (m + d) → ℕ := Fin.append α (fun _ => 0)
  have hloc : (MvPolynomial.map (algebraMap ℤ Λ) :
      MvPolynomial (Fin (m + d)) ℤ →+* MvPolynomial (Fin (m + d)) Λ).FormallyEtale ∧
      (MvPolynomial.map (algebraMap ℤ Λ) :
      MvPolynomial (Fin (m + d)) ℤ →+* MvPolynomial (Fin (m + d)) Λ).EssFiniteType := by
    let _ : Algebra (MvPolynomial (Fin (m + d)) ℤ) (MvPolynomial (Fin (m + d)) Λ) :=
      MvPolynomial.algebraMvPolynomial
    have _ : IsLocalization (M.map (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (m + d)) ℤ))
        (MvPolynomial (Fin (m + d)) Λ) := MvPolynomial.isLocalization M Λ
    have hA : algebraMap (MvPolynomial (Fin (m + d)) ℤ) (MvPolynomial (Fin (m + d)) Λ) =
        MvPolynomial.map (algebraMap ℤ Λ) := rfl
    rw [← hA]
    exact ⟨Algebra.FormallyEtale.of_isLocalization (Rₘ := MvPolynomial (Fin (m + d)) Λ)
        (M.map (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (m + d)) ℤ)),
      Algebra.EssFiniteType.of_isLocalization _
        (M.map (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (m + d)) ℤ))⟩
  let C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart (m + d) S :=
    { xs := Finset.univ.filter (fun j => e j ≠ 0)
      τ := τ.comp (MvPolynomial.map (algebraMap ℤ Λ))
      etale := RingHom.FormallyEtale.comp hloc.1 hfe
      eft := RingHom.EssFiniteType.comp hloc.2
        (RingHom.FiniteType.essFiniteType (RingHom.FiniteType.of_finitePresentation hfp))
      α := e
      α_pos := fun i hi => Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hi).2
      α_zero := fun i hi => by simpa using hi
      g := gg }
  have ht : ∀ i, C.coord i = τ (X i) := fun i => by simp [C, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord]
  have hL : ∀ i, C.α (Fin.castAdd d i) = α i := fun i => by simp [C, e]
  have hR : ∀ j, C.α (Fin.natAdd m j) = 0 := fun j => by simp [C, e]
  refine ⟨C, ht, hL, hR, ?_⟩
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation]
  congr 2
  rw [Fin.prod_univ_add]
  simp [ht, hL, hR]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.FormallyEtaleCharts
