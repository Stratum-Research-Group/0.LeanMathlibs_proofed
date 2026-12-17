import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.CompleteIntersectionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.NewtonAlgebraization.JacobianDvdOfSpanEq
universe u

open Desingularization.LogResolution.JacobianResolution

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

namespace ElkikGenerators

def elkikJacobianGenerators {κ : Type u} [Field κ] {m N : ℕ} {B : Type u} [CommRing B] (φ : PolynomialRingOverPowerSeries κ m N →+* B) {c : ℕ} (col : Fin c → Fin N)
    (I : Finset (Fin c)) : Set (PolynomialRingOverPowerSeries κ m N) :=
  {y | ∃ (l : ℕ) (F : Fin l → PolynomialRingOverPowerSeries κ m N) (s : Fin l → Fin m ⊕ Fin N) (h : PolynomialRingOverPowerSeries κ m N), (∀ i, F i ∈ RingHom.ker φ) ∧
    (∀ g ∈ RingHom.ker φ, h * g ∈ Ideal.span (Set.range F)) ∧ (∀ j, s j ∉ Sum.inr '' (col '' (I : Set (Fin c)))) ∧
    y = h * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.jacobianDet (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m N ∘ s) F}

noncomputable def elkikAndVariableImageGenerators {κ : Type u} [Field κ] {m N : ℕ} {B B₁ : Type u} [CommRing B] [CommRing B₁] (φ : PolynomialRingOverPowerSeries κ m N →+* B) (β : B →+* B₁) {c : ℕ}
    (col : Fin c → Fin N) (I : Finset (Fin c)) : Set B₁ :=
  (β.comp φ) '' elkikJacobianGenerators φ col I ∪ β '' ((fun i => φ (MvPolynomial.X (col i))) '' (I : Set (Fin c)))

theorem map_markedElkikIdeal {κ : Type u} [Field κ] {m N : ℕ} {B B₁ : Type u} [CommRing B] [CommRing B₁] (φ : PolynomialRingOverPowerSeries κ m N →+* B) (β : B →+* B₁)
    {c : ℕ} (col : Fin c → Fin N) (I : Finset (Fin c)) : (markedElkikIdeal φ col I).map β = Ideal.span (elkikAndVariableImageGenerators φ β col I) := by
  rw [markedElkikIdeal, Ideal.map_sup, Ideal.map_map, elkikIdealOutside, Ideal.map_span, Ideal.map_span, elkikAndVariableImageGenerators, Ideal.span_union]
  rfl

end ElkikGenerators

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.ElkikGenerators in
theorem markedJacobianDivisibilityOnPrincipalChart : MarkedJacobianDivisibilityOnPrincipalChart.{u} := by
  intro κ _ m N B B₁ _ _ φ β c col j' g hg hgen Q _
  classical
  simp only [prodMarkedElkikIdeal] at hgen
  have hQ : Q ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance
  have hmul : ∀ a b : B₁, a ∉ Q → b ∉ Q → a * b ∉ Q := fun a b ha hb hm =>
    (Ideal.IsPrime.mem_or_mem inferInstance hm).elim ha hb
  have key : ∀ I : Finset (Fin c), ∃ s ∈ elkikAndVariableImageGenerators φ β col I, ∃ e, e ∉ Q ∧ s ∣ g * e := by
    intro I
    refine ElkikReduction.ElkikIdealDescent.exists_mem_dvd_mul_not_mem_of_span_mul_eq _ (((∏ J ∈ Finset.univ.erase I, markedElkikIdeal φ col J) * j').map β) g hg ?_ Q hQ
    rw [← map_markedElkikIdeal, ← Ideal.map_mul, ← mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_univ I)]
    exact hgen
  have main : ∀ I : Finset (Fin c), ∀ a₀ : B₁, a₀ ∉ Q → (∀ i, i ∉ I → β (φ (MvPolynomial.X (col i))) ∣ g * a₀) →
      ∃ (I : Finset (Fin c)) (a : B₁), a ∉ Q ∧ (∀ i, i ∉ I → β (φ (MvPolynomial.X (col i))) ∣ g * a) ∧
      ∃ (l : ℕ) (F : Fin l → PolynomialRingOverPowerSeries κ m N) (s : Fin l → Fin m ⊕ Fin N) (h : PolynomialRingOverPowerSeries κ m N), (∀ i, F i ∈ RingHom.ker φ) ∧
        (∀ f ∈ RingHom.ker φ, h * f ∈ Ideal.span (Set.range F)) ∧ (∀ j, ∀ i ∈ I, s j ≠ Sum.inr (col i)) ∧
        β (φ (h * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.jacobianDet (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPowerSeries κ m N ∘ s) F)) ∣ g * a := by
    intro I
    induction I using Finset.strongInduction with
    | H I ih =>
      intro a₀ ha₀ hout
      obtain ⟨y', hs, e, he, hdvd⟩ := key I
      rcases hs with ⟨y, ⟨l, F, s, h, hF, hh, hD, rfl⟩, rfl⟩ | ⟨z, ⟨i, hi, rfl⟩, rfl⟩
      · refine ⟨I, a₀ * e, hmul _ _ ha₀ he, fun i hi => (hout i hi).trans ⟨e, by ring⟩, l, F, s, h, hF, hh,
          fun j i hi hji => hD j ⟨col i, ⟨i, hi, rfl⟩, hji.symm⟩, ?_⟩
        exact hdvd.trans ⟨a₀, by ring⟩
      · refine ih (I.erase i) (Finset.erase_ssubset hi) (a₀ * e) (hmul _ _ ha₀ he) ?_
        intro k hk
        by_cases hki : k = i
        · subst hki
          exact hdvd.trans ⟨a₀, by ring⟩
        · exact (hout k (fun h' => hk (Finset.mem_erase.2 ⟨hki, h'⟩))).trans ⟨e, by ring⟩
  exact main Finset.univ 1 ((Ideal.ne_top_iff_one Q).1 hQ) (fun i hi => absurd (Finset.mem_univ i) hi)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
