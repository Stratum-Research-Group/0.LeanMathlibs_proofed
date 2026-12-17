import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.ExtendToGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.SeparablePolynomialAtClosedPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.JacobianCriterionReductions
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.RegularOfFiniteProjectiveDimension
import Mathlib.RingTheory.RegularLocalRing.Polynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
namespace CotangentIndependence

open IsLocalRing

universe u

theorem exists_notMem_independence_spreads_to_le {Λ A : Type u} [CommRing Λ] [CommRing A] [Algebra Λ A] [Algebra.FiniteType Λ A]
    [IsRegularRing A] (hJ : CohenStructureAndGRings.HasOpenRegularLocusOfFiniteType Λ) {c : ℕ} (Q : Ideal A) [Q.IsPrime] (G : Fin c → A) (hGQ : ∀ k, G k ∈ Q)
    (hInd : ∀ (l : Fin c → A) (h : A), h ∉ Q → h * ∑ k, l k * G k ∈ Q ^ 2 → ∀ k, l k ∈ Q) :
    ∃ g ∉ Q, ∀ Q' : Ideal A, Q'.IsPrime → Q ≤ Q' → g ∉ Q' →
      ∀ (l : Fin c → A) (h : A), h ∉ Q' → h * ∑ k, l k * G k ∈ Q' ^ 2 → ∀ k, l k ∈ Q' := by
  classical
  obtain ⟨a, z, hzQ, hca, g1, hg1Q, hg1⟩ := exists_extend_to_generators_card_le_height Q G hGQ hInd
  obtain ⟨g2, hg2Q, hg2⟩ := exists_notMem_generators_modulo_card_le_height hJ Q
  refine ⟨g1 * g2, fun hm => (Ideal.IsPrime.mem_or_mem inferInstance hm).elim hg1Q hg2Q, ?_⟩
  intro Q' hQ' hle hgQ'
  have hg1Q' : g1 ∉ Q' := fun hm => hgQ' (Q'.mul_mem_right _ hm)
  obtain ⟨b, w, hwQ', hb, hw⟩ := hg2 Q' hQ' hle (fun hm => hgQ' (Q'.mul_mem_left _ hm))
  let y : (Fin c ⊕ Fin a) ⊕ Fin b → A := Sum.elim (Sum.elim G z) w
  have hy : ∀ i, y i ∈ Q' := by
    rintro ((k | j) | i)
    · exact hle (hGQ k)
    · exact hle (hzQ j)
    · exact hwQ' i
  have hLI : LinearIndependent (ResidueField (Localization.AtPrime Q')) (fun i => cotangentClass Q' (y i) (hy i)) := by
    apply linearIndependent_toCotangent_of_span_eq_of_card_le (fun i => (⟨algebraMap A _ (y i), algebraMap_mem_maximalIdeal Q' _ (hy i)⟩ :
      maximalIdeal (Localization.AtPrime Q')))
    · apply le_antisymm
      · exact Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact algebraMap_mem_maximalIdeal Q' _ (hy i))
      · refine le_of_eq_of_le Localization.AtPrime.map_eq_maximalIdeal.symm (Ideal.map_le_iff_le_comap.2 ?_)
        intro q hq
        obtain ⟨h, hhQ', hhq⟩ := hw q hq
        obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hhq
        have hJy : Ideal.span (Set.range w) ≤ Ideal.span (Set.range y) :=
          Ideal.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inr i, rfl⟩)
        have hJy2 : Ideal.span (Set.range (Sum.elim G z)) ≤ Ideal.span (Set.range y) :=
          Ideal.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩)
        have hmem : g1 * h * q ∈ Ideal.span (Set.range y) := by
          rw [mul_assoc, ← huv, mul_add]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hJy hu)) (hJy2 (hg1 v (hv)))
        have hu1 : IsUnit (algebraMap A (Localization.AtPrime Q') (g1 * h)) :=
          IsLocalization.map_units _ (⟨g1 * h, fun hm => (Ideal.IsPrime.mem_or_mem hQ' hm).elim hg1Q' hhQ'⟩ :
            Q'.primeCompl)
        rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ hu1, ← map_mul]
        have := Ideal.mem_map_of_mem (algebraMap A (Localization.AtPrime Q')) hmem
        rw [Ideal.map_span, ← Set.range_comp] at this
        exact this
    · have h1 : ((c + a : ℕ) : ℕ∞) + (b : ℕ∞) ≤ Q'.height :=
        (add_le_add hca hb).trans (height_add_height_quotient_le Q Q' hle)
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q' (Localization.AtPrime Q')]
      simp only [Fintype.card_sum, Fintype.card_fin]
      exact_mod_cast h1
  have hI := forall_mem_of_linearIndependent_cotangentClass Q' y hy hLI
  intro l h hh hm k
  have := hI (Sum.elim (Sum.elim l 0) 0) h hh (by
    simpa [y, Fintype.sum_sum_type] using hm) (Sum.inl (Sum.inl k))
  simpa using this

theorem isRegularLocalRing_of_frobeniusLiftBase {p : ℕ} [Fact p.Prime] {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red s t φ) :
    IsRegularLocalRing Λ := by
  have := hB.noeth
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [hB.dim, hB.maxl]
  have h1 := Submodule.spanFinrank_span_le_encard (R := Λ) (insert (p : Λ) (Set.range t))
  have h2 : (insert (p : Λ) (Set.range t)).encard ≤ ((m + 1 : ℕ) : ℕ∞) := by
    have h3 : (Set.range t).encard ≤ m := by
      rw [← Set.image_univ]
      refine (Set.encard_image_le _ _).trans ?_
      simp
    refine (Set.encard_insert_le _ _).trans ?_
    push_cast
    gcongr
  have h4 : (Submodule.spanFinrank (Ideal.span (insert (p : Λ) (Set.range t))) : ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) :=
    h1.trans h2
  have h5 : Submodule.spanFinrank (Ideal.span (insert (p : Λ) (Set.range t))) ≤ m + 1 := by exact_mod_cast h4
  exact_mod_cast h5

end CotangentIndependence

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.CotangentIndependence

universe u

variable (p : ℕ) [Fact p.Prime]

theorem indepAtSpreadsToSpecializations_of_regularLocusOpenOfBase (hR : RegularLocusOpenOfBase.{u} p) : IndepAtSpreadsToSpecializations.{u} p := by
  intro Λ κ _ _ _ _ red e m s t φ hB N c Q hQ hpQ G hGQ hInd
  have := hB.noeth
  have : IsRegularLocalRing Λ := isRegularLocalRing_of_frobeniusLiftBase hB
  have : IsRegularRing Λ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.AuslanderBuchsbaumFactoriality.isRegularRing_of_isRegularLocalRing Λ
  exact exists_notMem_independence_spreads_to_le (hR Λ κ red e m s t φ hB) Q G hGQ hInd

theorem existsJacobianMinorNotMemOfPNotMem_of_localCoordinates (hJ : PuncturedSpectrumJacobson.{u}) (hL : ExistsLocalCoordinatesAtClosedPoint.{u} p) (hR : RegularLocusOpenOfBase.{u} p) :
    ExistsJacobianMinorNotMemOfPNotMem.{u} p :=
  existsJacobianMinorNotMemOfPNotMem_of_puncturedSpectrumJacobson p hJ hL (indepAtSpreadsToSpecializations_of_regularLocusOpenOfBase p hR)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
