import Foliation.Curves.GlobalStep.GeneratorOnChart
import Foliation.Curves.GlobalStep.GeneratorAtFactorialPoint
import Foliation.Curves.GlobalStep.EtaleCoordinates
import Foliation.Algebra.RegularLocalUFD

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_chart_generator_and_kaehler_basis [CharZero k] (D : Derivation k K K) (hD : D ≠ 0) {X : Model k K} (hX : IsNormalVariety X)
    (hreg : ∀ R ∈ X, IsRegularLocalRing R) {R : Subalgebra k K} (hR : R ∈ X) :
    ∃ A : Subalgebra k K, IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ X ∧ ∃ l0 : K, l0 ≠ 0 ∧
      (∀ a ∈ A, (l0 • D) a ∈ A) ∧ (∀ R' ∈ spec A, IsLocalGeneratorAt k D R' l0) ∧
      ∃ (n : ℕ) (x : Fin n → A) (bx : Module.Basis (Fin n) A Ω[A⁄k]),
        ∀ i, bx i = KaehlerDifferential.D k A (x i) := by
  haveI := perfectBaseField_of_charZero' k
  have hB := ChartProperties.subalgebraSpectrumProperties k
  have hV := ChartProperties.normalVarietyProperties k
  haveI : IsRegularLocalRing R := hreg R hR
  haveI : UniqueFactorizationMonoid R := (Algebra.uniqueFactorization_of_isRegularLocalRing R).2
  obtain ⟨A0, hA0, hRA0, hA0X⟩ := hV.pt hX hR
  obtain ⟨T0, hT0⟩ := hA0.1
  have hA0R : A0 ≤ R := Localizations.le_of_mem_spec hRA0
  have hfr0 : ∀ x : K, ∃ a ∈ Algebra.adjoin k (T0 : Set K), ∃ b ∈ Algebra.adjoin k (T0 : Set K),
      b ≠ 0 ∧ x = a / b := by
    rw [hT0]; exact hA0.2.1
  have hfrR : ∀ x : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b := fun x => by
    obtain ⟨a, ha, b, hb, h0, rfl⟩ := hA0.2.1 x
    exact ⟨a, hA0R ha, b, hA0R hb, h0, rfl⟩
  have hy : ∃ t ∈ T0, D t ≠ 0 := by
    by_contra h
    push_neg at h
    exact hD (derivation_eq_zero_of_vanish_on_generators D T0 hfr0 h)
  obtain ⟨l0, hl0, hl0R, hgen⟩ := exists_generator_of_uniqueFactorization R hfrR T0 ⇑D hy
  obtain ⟨A, hA, hRA, hAX, hθA, hgenA⟩ := exists_chart_isLocalGeneratorAt_of_point_generator D hA0 hRA0 hA0X T0 hT0 hl0 hl0R hgen hy
  obtain ⟨s, hsA, hsU, hAs, n, x, bx, hbx⟩ := exists_away_etale_coordinates_of_isRegularLocalRing A R hA hRA
  obtain ⟨-, hspec⟩ := hB.away_chart hA hsA hsU.2.1
  refine ⟨away A s, hAs, by rw [hspec]; exact ⟨hRA, hsU⟩, fun R' h => hAX (by rw [hspec] at h; exact h.1),
    l0, hl0, derivation_mapsTo_away _ A hsA (fun a ha => subalgebra_le_away A s (hθA a ha)),
    fun R' h => hgenA R' (by rw [hspec] at h; exact h.1), n, x, bx, hbx⟩

end Foliation.Curves.GlobalStep
