import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.UnitWeightDivisibility
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.SeparableResidueFields
open scoped BigOperators
section
universe u

section
attribute [local instance] Ideal.Quotient.field
variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra A B] [Algebra k B]
  [IsScalarTower k A B]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.isSeparable_residueField_of_perfectField (q : Ideal B) [q.IsMaximal] (m : Ideal k) [m.IsMaximal] (hm : ∀ a ∈ m, algebraMap k B a ∈ q)
    [PerfectField (k ⧸ m)] [Algebra.FiniteType k B] :
    letI := Localization.AtPrime.algebraOfLiesOver (q.under A) q
    Algebra.IsSeparable (q.under A).ResidueField q.ResidueField := by
  let := Localization.AtPrime.algebraOfLiesOver (q.under A) q
  have hF : ∀ a ∈ m, algebraMap k q.ResidueField a = 0 := fun a ha => by
    rw [IsScalarTower.algebraMap_apply k B q.ResidueField, Ideal.algebraMap_residueField_eq_zero]
    exact hm a ha
  have hL : ∀ a ∈ m, algebraMap k (q.under A).ResidueField a = 0 := fun a ha => by
    rw [IsScalarTower.algebraMap_apply k A (q.under A).ResidueField, Ideal.algebraMap_residueField_eq_zero]
    show algebraMap A B (algebraMap k A a) ∈ q
    rw [← IsScalarTower.algebraMap_apply]
    exact hm a ha
  let : Algebra (k ⧸ m) q.ResidueField := (Ideal.Quotient.lift m (algebraMap k _) hF).toAlgebra
  let : Algebra (k ⧸ m) (q.under A).ResidueField := (Ideal.Quotient.lift m (algebraMap k _) hL).toAlgebra
  have hsq : ∀ x : A, algebraMap (q.under A).ResidueField q.ResidueField (algebraMap A _ x) =
      algebraMap B q.ResidueField (algebraMap A B x) := fun x => by
    exact Ideal.ResidueField.map_algebraMap _ _ _ _ x
  have : IsScalarTower (k ⧸ m) (q.under A).ResidueField q.ResidueField := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    show Ideal.Quotient.lift m (algebraMap k _) hF (Ideal.Quotient.mk m a) =
      algebraMap (q.under A).ResidueField q.ResidueField
        (Ideal.Quotient.lift m (algebraMap k _) hL (Ideal.Quotient.mk m a))
    rw [Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk, IsScalarTower.algebraMap_apply k A (q.under A).ResidueField,
      hsq, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have : IsScalarTower k (k ⧸ m) q.ResidueField := IsScalarTower.of_algebraMap_eq fun a => by
    show _ = Ideal.Quotient.lift m (algebraMap k _) hF (Ideal.Quotient.mk m a)
    rw [Ideal.Quotient.lift_mk]
  have : Algebra.FiniteType B q.ResidueField :=
    Algebra.FiniteType.of_surjective (Algebra.ofId B _) (Ideal.algebraMap_residueField_surjective q)
  have : Algebra.FiniteType k q.ResidueField := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have : Algebra.FiniteType (k ⧸ m) q.ResidueField := Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  have : Module.Finite (k ⧸ m) q.ResidueField := finite_of_finite_type_of_isJacobsonRing _ _
  have : Algebra.IsSeparable (k ⧸ m) q.ResidueField := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact Algebra.isSeparable_tower_top_of_isSeparable (k ⧸ m) _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.exists_formallyUnramified_away_of_isSeparable (q : Ideal B) [q.IsMaximal] [Algebra.EssFiniteType A B]
    (hsep : letI := Localization.AtPrime.algebraOfLiesOver (q.under A) q
      Algebra.IsSeparable (q.under A).ResidueField q.ResidueField)
    (hgen : ∀ b ∈ q, ∃ s ∉ q, s * b ∈ (q.under A).map (algebraMap A B)) :
    ∃ t ∉ q, Algebra.FormallyUnramified A (Localization.Away t) := by
  let := Localization.AtPrime.algebraOfLiesOver (q.under A) q
  have hmap : (q.under A).map (algebraMap A (Localization.AtPrime q)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime q) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    apply le_antisymm
    · rw [IsScalarTower.algebraMap_eq A B (Localization.AtPrime q), ← Ideal.map_map]
      exact Ideal.map_mono Ideal.map_comap_le
    · rw [Ideal.map_le_iff_le_comap]
      intro b hb
      obtain ⟨s, hs, hsb⟩ := hgen b hb
      have h1 : algebraMap B (Localization.AtPrime q) (s * b) ∈
          (q.under A).map (algebraMap A (Localization.AtPrime q)) := by
        rw [IsScalarTower.algebraMap_eq A B (Localization.AtPrime q), ← Ideal.map_map]
        exact Ideal.mem_map_of_mem _ hsb
      obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime q) (⟨s, hs⟩ : q.primeCompl)
      have h2 : algebraMap B (Localization.AtPrime q) b =
          ↑u⁻¹ * algebraMap B (Localization.AtPrime q) (s * b) := by
        rw [map_mul, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
      rw [Ideal.mem_comap, h2]
      exact Ideal.mul_mem_left _ _ h1
  have : Algebra.IsUnramifiedAt A q := (Algebra.isUnramifiedAt_iff_map_eq A (q.under A) q).2 ⟨hsep, hmap⟩
  exact Algebra.exists_formallyUnramified_of_isUnramifiedAt q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.formallyUnramified_away_mul {t : B} (H : Algebra.FormallyUnramified A (Localization.Away t)) (s : B) :
    Algebra.FormallyUnramified A (Localization.Away (s * t)) := by
  have h := (Algebra.basicOpen_subset_unramifiedLocus_iff (R := A)).2 H
  exact (Algebra.basicOpen_subset_unramifiedLocus_iff (R := A)).1
    fun x hx => h (PrimeSpectrum.basicOpen_mul_le_right s t hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.perfectField_quotient_span_prime (p : ℕ) (hp : p.Prime) [(Ideal.span {(p : k)}).IsMaximal]
    (hres : ∀ a : k, ∃ b : k, b ^ p - a ∈ Ideal.span {(p : k)}) : PerfectField (k ⧸ Ideal.span {(p : k)}) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (k ⧸ Ideal.span {(p : k)}) p := by
    refine (CharP.charP_iff_prime_eq_zero hp).2 ?_
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have : PerfectRing (k ⧸ Ideal.span {(p : k)}) p := by
    refine PerfectRing.ofSurjective _ p fun x => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, hb⟩ := hres a
    refine ⟨Ideal.Quotient.mk _ b, ?_⟩
    rw [frobenius_def, ← map_pow, Ideal.Quotient.eq]
    exact hb
  exact PerfectRing.toPerfectField _ p

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.SeparableResidueFields
