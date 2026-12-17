import Foliation.Curves.GaloisCharts.CoarseSpaceGaloisInvariants
import Foliation.Curves.GaloisCharts.GaloisChartIntegralClosure
import Foliation.Curves.GaloisCharts.DominatingValuationExtension
import Foliation.Curves.GaloisCharts.ResolutionLocalRingsClauses

open Foliation.Statement.CompleteModels

universe u

namespace Foliation.Curves.GaloisCharts

theorem integralClosureIn_hasFractionField_integrallyClosed {k K L : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L]
    [Algebra k L] [IsScalarTower k K L] [FiniteDimensional K L] (A : Subalgebra k K) (hAfg : A.FG)
    (hAfr : HasFractionField k A) (hAic : IsIntegrallyClosed A) :
    HasFractionField k (integralClosureIn k A L) ∧ IsIntegrallyClosed (integralClosureIn k A L) := by
  have := GlobalStep.perfectBaseField_of_charZero' k
  have hA : Desingularization.LogRegularModels.IsAffineChart A := isChart_of_fg_integrallyClosed A hAfg hAfr hAic
  have hmem : ∀ x, x ∈ integralClosureIn k A L ↔ IsIntegral A x := fun x => Iff.rfl
  let b := Module.finBasis K L
  have htop : IntermediateField.adjoin K (Set.range b) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span K (Set.range b) := b.mem_span x
    have h1 : Submodule.span K (Set.range b) ≤ Subalgebra.toSubmodule (Algebra.adjoin K (Set.range b)) :=
      Algebra.span_le_adjoin K _
    exact IntermediateField.algebra_adjoin_le_adjoin K _ (h1 hx)
  have hA'ch : Desingularization.LogRegularModels.IsAffineChart (integralClosureIn k A L) :=
    GlobalStep.isChart_integralClosure_of_finite A hA (Set.range b) (Set.finite_range b) (fun z _ => Algebra.IsAlgebraic.isAlgebraic z)
      htop (integralClosureIn k A L) (Set.ext hmem)
  obtain ⟨-, -, hA'ic, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isNoetherian_isNormal_finiteType_of_isChart hA'ch
  exact ⟨hA'ch.2.1, hA'ic⟩

theorem algebraMap_mem_integralClosureIn {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L]
    [Algebra k L] [IsScalarTower k K L] (A : Subalgebra k K) (a : A) : algebraMap K L (a : K) ∈ integralClosureIn k A L :=
  isIntegral_algebraMap (R := A) (x := a)

theorem isNonunitIn_iff_of_map {K L : Type u} [Field K] [Field L] (f : K →+* L) (S : Set L) (T : Set K)
    (h : ∀ a, f a ∈ S ↔ a ∈ T) (z : K) : IsNonunitIn T z ↔ IsNonunitIn S (f z) := by
  simp only [IsNonunitIn, ← map_inv₀, h, map_eq_zero_iff f f.injective]

theorem isNonunitIn_comapBaseField_iff' {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] (O : Subalgebra k L) (z : K) :
    IsNonunitIn (comapBaseField k K O : Set K) z ↔ IsNonunitIn (O : Set L) (algebraMap K L z) :=
  isNonunitIn_iff_of_map (algebraMap K L) _ _ (fun a => (mem_comapBaseField' (O := O)).symm) z

theorem subalgebra_isUnit_iff {k L : Type u} [Field k] [Field L] [Algebra k L] (S : Subalgebra k L) (x : S) :
    IsUnit x ↔ (x : L) ≠ 0 ∧ (x : L)⁻¹ ∈ S := by
  constructor
  · intro hu
    obtain ⟨v, hxv⟩ := isUnit_iff_exists_inv.1 hu
    have h1 : (x : L) * (v : L) = 1 := congrArg Subtype.val hxv
    have hx0 : (x : L) ≠ 0 := left_ne_zero_of_mul_eq_one h1
    refine ⟨hx0, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]; exact v.2
  · rintro ⟨hx0, hxi⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hxi⟩, Subtype.ext ?_⟩
    show (x : L) * (x : L)⁻¹ = 1
    exact mul_inv_cancel₀ hx0

theorem ringDominates_localizationSet_of_nonunits_eq {k K : Type u} [Field k] [Field K] [Algebra k K] (B : Subalgebra k K) (P : Ideal B)
    [hP : P.IsPrime] (S : Subalgebra k K) (hBS : ∀ b : B, (b : K) ∈ S)
    (hc : ∀ b : B, b ∈ P ↔ IsNonunitIn (S : Set K) (b : K)) :
    RingDominates (localizationSet k B P) (S : Set K) := by
  have hunit : ∀ s : B, s ∉ P → (s : K) ≠ 0 ∧ (s : K)⁻¹ ∈ S := by
    intro s hs
    have h := (not_congr (hc s)).1 hs
    simp only [IsNonunitIn, not_or, not_not] at h
    exact h
  constructor
  · rintro x ⟨a, s, hs, rfl⟩
    rw [div_eq_mul_inv]
    exact S.mul_mem (hBS a) (hunit s hs).2
  · rintro x ⟨a, s, hs, rfl⟩
    rw [div_isNonunitIn_localizationSet_iff B P a s hs, hc a]
    obtain ⟨hs0, hsi⟩ := hunit s hs
    have hsW := hBS s
    simp only [IsNonunitIn]
    rw [div_eq_zero_iff, inv_div]
    constructor
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · by_cases ha0 : (a : K) = 0
        · exact Or.inl (Or.inl ha0)
        · right
          intro h'
          apply h
          have : (a : K)⁻¹ = (s : K)⁻¹ * ((s : K) / (a : K)) := by field_simp
          rw [this]; exact S.mul_mem hsi h'
    · rintro (h | h)
      · rcases h with h | h
        · exact Or.inl h
        · exact absurd h hs0
      · right
        intro h'
        apply h
        rw [div_eq_mul_inv]; exact S.mul_mem hsW h'

end Foliation.Curves.GaloisCharts
