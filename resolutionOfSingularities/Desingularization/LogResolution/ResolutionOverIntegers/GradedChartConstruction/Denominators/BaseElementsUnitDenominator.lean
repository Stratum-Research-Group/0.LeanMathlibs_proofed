import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.BoundaryIdealPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

universe u

namespace BaseFractions

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L] {S R : Subalgebra k L}

theorem mem_fractionsWithDenominatorIn_of_mem {x : L} (hx : x ∈ S) : x ∈ fractionsWithDenominatorIn (S : Set L) {y | IsUnitIn R y} :=
  ⟨x, hx, 1, S.one_mem, Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_one R, (div_one x).symm⟩

theorem add_mem_fractionsWithDenominatorIn (hSR : S ≤ R) {x y : L} (hx : x ∈ fractionsWithDenominatorIn (S : Set L) {y | IsUnitIn R y})
    (hy : y ∈ fractionsWithDenominatorIn (S : Set L) {y | IsUnitIn R y}) : x + y ∈ fractionsWithDenominatorIn (S : Set L) {y | IsUnitIn R y} := by
  obtain ⟨a, ha, s, hs, hsu, rfl⟩ := hx
  obtain ⟨b, hb, t, ht, htu, rfl⟩ := hy
  refine ⟨a * t + s * b, S.add_mem (S.mul_mem ha ht) (S.mul_mem hs hb), s * t, S.mul_mem hs ht,
    (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_mul_iff (hSR hs) (hSR ht)).2 ⟨hsu, htu⟩, ?_⟩
  exact div_add_div a b hsu.2.1 htu.2.1

theorem mul_mem_fractionsWithDenominatorIn (hSR : S ≤ R) {x y : L} (hx : x ∈ fractionsWithDenominatorIn (S : Set L) {y | IsUnitIn R y})
    (hy : y ∈ fractionsWithDenominatorIn (S : Set L) {y | IsUnitIn R y}) : x * y ∈ fractionsWithDenominatorIn (S : Set L) {y | IsUnitIn R y} := by
  obtain ⟨a, ha, s, hs, hsu, rfl⟩ := hx
  obtain ⟨b, hb, t, ht, htu, rfl⟩ := hy
  exact ⟨a * b, S.mul_mem ha hb, s * t, S.mul_mem hs ht,
    (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_mul_iff (hSR hs) (hSR ht)).2 ⟨hsu, htu⟩, div_mul_div_comm a s b t⟩

theorem inv_mem_fractionsWithDenominatorIn (hSR : S ≤ R) {x : L} (hx : x ∈ fractionsWithDenominatorIn (S : Set L) {y | IsUnitIn R y}) (hu : IsUnitIn R x) :
    x⁻¹ ∈ fractionsWithDenominatorIn (S : Set L) {y | IsUnitIn R y} := by
  obtain ⟨a, ha, s, hs, hsu, rfl⟩ := hx
  have hau : IsUnitIn R a := by
    have e : a = a / s * s := (div_mul_cancel₀ a hsu.2.1).symm
    rw [e]
    exact (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_mul_iff hu.1 (hSR hs)).2 ⟨hu, hsu⟩
  exact ⟨s, hs, a, ha, hau, (inv_div a s)⟩

theorem mem_fractionsWithDenominatorIn_of_mem_adjoin (hSR : S ≤ R) {T : Set L} (hT : T ⊆ fractionsWithDenominatorIn (S : Set L) {y | IsUnitIn R y}) :
    ∀ x ∈ Algebra.adjoin k T, x ∈ fractionsWithDenominatorIn (S : Set L) {y | IsUnitIn R y} := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hT hx
  | algebraMap r => exact mem_fractionsWithDenominatorIn_of_mem (S.algebraMap_mem r)
  | add x y _ _ hx hy => exact add_mem_fractionsWithDenominatorIn hSR hx hy
  | mul x y _ _ hx hy => exact mul_mem_fractionsWithDenominatorIn hSR hx hy

theorem isLocalRing_of_isUnitIn_add {R : Subalgebra k L} (hloc : ∀ x ∈ R, ∀ y ∈ R, IsUnitIn R (x + y) → IsUnitIn R x ∨ IsUnitIn R y) :
    IsLocalRing R :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    have h1 : IsUnitIn R ((a : L) + ((1 - a : R) : L)) := by
      rw [show (a : L) + ((1 - a : R) : L) = 1 by push_cast; ring]; exact Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_one R
    rcases hloc _ a.2 _ (1 - a).2 h1 with h | h
    · exact Or.inl ((Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_iff_isUnit a).1 h)
    · exact Or.inr ((Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_iff_isUnit (1 - a)).1 h)

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem mem_comapBase_iff {R : Subalgebra k K'} {y : K} : y ∈ comapBase (K := K) R ↔ algebraMap K K' y ∈ R := by
  simp [comapBase]

theorem isUnitIn_comapBase_iff {R : Subalgebra k K'} {y : K} : IsUnitIn (comapBase (K := K) R) y ↔ IsUnitIn R (algebraMap K K' y) := by
  simp only [IsUnitIn, mem_comapBase_iff, map_inv₀, ne_eq, map_eq_zero]

theorem comapBase_isUnitIn_or_of_isUnitIn_add {R : Subalgebra k K'} (hloc : ∀ x ∈ R, ∀ y ∈ R, IsUnitIn R (x + y) → IsUnitIn R x ∨ IsUnitIn R y) :
    ∀ x ∈ comapBase (K := K) R, ∀ y ∈ comapBase (K := K) R, IsUnitIn (comapBase (K := K) R) (x + y) →
      IsUnitIn (comapBase (K := K) R) x ∨ IsUnitIn (comapBase (K := K) R) y := by
  intro x hx y hy h
  rw [isUnitIn_comapBase_iff, map_add] at h
  rw [isUnitIn_comapBase_iff, isUnitIn_comapBase_iff]
  exact hloc _ (mem_comapBase_iff.1 hx) _ (mem_comapBase_iff.1 hy) h

noncomputable def codRestrictAlgebraMap (A : Subalgebra k K) (R : Subalgebra k K') (h : ∀ a ∈ A, algebraMap K K' a ∈ R) :
    A →+* R :=
  RingHom.codRestrict ((algebraMap K K').comp (A.val : A →+* K)) R (fun a => h a a.2)

noncomputable def comapMaximalIdeal (A : Subalgebra k K) (R : Subalgebra k K') (h : ∀ a ∈ A, algebraMap K K' a ∈ R)
    [IsLocalRing R] : Ideal A :=
  (IsLocalRing.maximalIdeal R).comap (codRestrictAlgebraMap A R h)

theorem comapMaximalIdeal_isPrime (A : Subalgebra k K) (R : Subalgebra k K') (h : ∀ a ∈ A, algebraMap K K' a ∈ R)
    [IsLocalRing R] : (comapMaximalIdeal A R h).IsPrime := by
  unfold comapMaximalIdeal; infer_instance

theorem not_mem_comapMaximalIdeal_iff {A : Subalgebra k K} {R : Subalgebra k K'} {h : ∀ a ∈ A, algebraMap K K' a ∈ R}
    [IsLocalRing R] {b : A} : b ∉ comapMaximalIdeal A R h ↔ IsUnitIn R (algebraMap K K' b) := by
  rw [comapMaximalIdeal, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  exact (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_iff_isUnit (codRestrictAlgebraMap A R h b)).symm

theorem dominates_localizationAt_comapMaximalIdeal (A : Subalgebra k K) (R : Subalgebra k K') (h : ∀ a ∈ A, algebraMap K K' a ∈ R)
    [IsLocalRing R] : Dominates (comapBase (K := K) R) (localizationAt A (comapMaximalIdeal A R h)) := by
  have hq := comapMaximalIdeal_isPrime A R h
  have hsub : ∀ x ∈ localizationAt A (comapMaximalIdeal A R h), algebraMap K K' x ∈ R := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.mem_localizationAt_iff hq).1 hx
    rw [map_div₀, div_eq_mul_inv]
    exact R.mul_mem (h a a.2) (not_mem_comapMaximalIdeal_iff.1 hb).2.2
  refine ⟨fun x hx => mem_comapBase_iff.2 (hsub x hx), fun x hx => ⟨mem_comapBase_iff.2 (hsub x hx.1), fun hu => hx.2 ?_⟩⟩
  obtain ⟨a, b, hb, e⟩ := (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.mem_localizationAt_iff hq).1 hx.1
  rw [e, Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_localizationAt_div_iff hq hb]
  intro ha
  apply not_mem_comapMaximalIdeal_iff.2 ?_ ha
  have hbU := not_mem_comapMaximalIdeal_iff.1 hb
  rw [isUnitIn_comapBase_iff] at hu
  have e2 : algebraMap K K' (a : K) = algebraMap K K' x * algebraMap K K' (b : K) := by
    rw [e, ← map_mul, div_mul_cancel₀ _ (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.coe_ne_zero_of_not_mem hb)]
  rw [e2]
  exact (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_mul_iff hu.1 hbU.1).2 ⟨hu, hbU⟩

end

theorem separatedDominatedUnique {k : Type u} [CommRing k] : SeparatedDominatedUnique k := by
  intro L _ _ X R R1 R2 hX hloc h1 h2 hd1 hd2
  have := isLocalRing_of_isUnitIn_add hloc
  let LR : LocalSubring L := LocalSubring.mk R.toSubring (isLocalRing := inferInstanceAs (IsLocalRing R))
  obtain ⟨B, hle, hlh⟩ := LR.exists_le_valuationSubring
  let O : Subalgebra k L := ⟨B.toSubring.toSubsemiring, fun c => hle (R.algebraMap_mem c)⟩
  have hval : ∀ x : L, x ∈ O ∨ x⁻¹ ∈ O := fun x => B.mem_or_inv_mem x
  have hdom : Dominates O R := by
    refine ⟨fun x hx => hle hx, fun x hx => ⟨hle hx.1, fun hu => hx.2 ?_⟩⟩
    have hu' : IsUnit (Subring.inclusion hle ⟨x, hx.1⟩) := by
      obtain ⟨-, hne, hinv⟩ := hu
      exact isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩
    exact (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_iff_isUnit (R := R) ⟨x, hx.1⟩).2 (hlh.map_nonunit _ hu')
  exact hX.2 R1 h1 R2 h2 O hval ⟨hd1.1.trans hdom.1, hd1.2.trans hdom.2⟩ ⟨hd2.1.trans hdom.1, hd2.2.trans hdom.2⟩

end BaseFractions

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
