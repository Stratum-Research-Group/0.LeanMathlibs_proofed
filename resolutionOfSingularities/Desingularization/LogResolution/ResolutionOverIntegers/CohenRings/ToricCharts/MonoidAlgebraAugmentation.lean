import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SharpMonoidGrading
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PartRegularSystemCompInjective
universe u v w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace FlatToricModelOfRegularQuotient
open IsLocalRing RingTheory.Sequence Pointwise

theorem span_singleton_eq_smul_top {R : Type*} [CommRing R] (r : R) :
    (Ideal.span {r} : Submodule R R) = r • (⊤ : Submodule R R) := by
  ext x
  rw [Ideal.mem_span_singleton', Submodule.mem_smul_pointwise_iff_exists]
  simp [smul_eq_mul, mul_comm]

theorem isWeaklyRegular_of_isPartRegularSystemOfParameters : ∀ (n : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R] (a : Fin n → R),
    IsPartRegularSystemOfParameters a → IsWeaklyRegular R (List.ofFn a) := by
  intro n
  induction n with
  | zero => intro R _ _ a _; rw [List.ofFn_zero]; exact IsWeaklyRegular.nil R R
  | succ n ih =>
    intro R _ _ a ha
    have h0m : a 0 ∈ maximalIdeal R := ha.1 0
    have hloc : IsLocalRing (R ⧸ Ideal.span {a 0}) :=
      Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isLocalRing_quotient_span_singleton h0m
    have h0 := (isPartRegularSystemOfParameters_quotient_of_cons a ha).1
    have hreg1 : IsRegularLocalRing (R ⧸ Ideal.span {a 0}) :=
      Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton h0m h0
    have hb := ih (R ⧸ Ideal.span {a 0}) _ (isPartRegularSystemOfParameters_quotient_of_cons a ha).2
    rw [List.ofFn_succ, isWeaklyRegular_cons_iff]
    have hne : a 0 ≠ 0 := fun h => h0 (h ▸ Ideal.zero_mem _)
    refine ⟨fun x y (h : a 0 • x = a 0 • y) => mul_left_cancel₀ hne h, ?_⟩
    have hb' : IsWeaklyRegular (R ⧸ Ideal.span {a 0}) (List.ofFn fun i : Fin n => a i.succ) := by
      rw [← isWeaklyRegular_map_algebraMap_iff (R ⧸ Ideal.span {a 0}) (R ⧸ Ideal.span {a 0}), List.map_ofFn]
      exact hb
    exact (Submodule.quotEquivOfEq _ _ (span_singleton_eq_smul_top (a 0))).isWeaklyRegular_congr _ |>.mp hb'

section
variable {O : Type u} [CommRing O] {M : Type v} [AddCommMonoid M]

theorem map_nonzeroMonomialIdeal {B : Type*} [CommRing B] (f : O →+* B) (χ : Multiplicative M →* O) :
    (nonzeroMonomialIdeal χ).map f = nonzeroMonomialIdeal (f.toMonoidHom.comp χ) := by
  rw [nonzeroMonomialIdeal, nonzeroMonomialIdeal, Ideal.map_span]
  congr 1; ext x
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩

theorem monomial_mem_nonzeroMonomialIdeal (χ : Multiplicative M →* O) {q : M} (hq : q ≠ 0) : χ (Multiplicative.ofAdd q) ∈ nonzeroMonomialIdeal χ :=
  Ideal.subset_span ⟨q, hq, rfl⟩

end

section
variable (κ : Type w) [Field κ] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ))
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

noncomputable def augmentationChar (hs : IsSharp Q) : Multiplicative Q →* κ where
  toFun q := if q = 1 then 1 else 0
  map_one' := by simp
  map_mul' a b := by
    classical
    by_cases ha : a = 1
    · subst ha; simp
    by_cases hb : b = 1
    · subst hb; simp
    have hab : a * b ≠ 1 := by
      intro h
      apply ha
      rw [← toAdd_eq_zero] at h ⊢
      rw [toAdd_mul] at h
      have h1 : ((Multiplicative.toAdd a : Q) : Fin r → ℤ) + (Multiplicative.toAdd b : Q) = 0 := by
        rw [← AddSubmonoid.coe_add, h]; rfl
      exact Subtype.ext (hs _ (Multiplicative.toAdd a).2
        (by rw [neg_eq_of_add_eq_zero_right h1]; exact (Multiplicative.toAdd b).2))
    simp [ha, hb, hab]

noncomputable def augmentation (hs : IsSharp Q) : AddMonoidAlgebra κ Q →ₐ[κ] κ :=
  AddMonoidAlgebra.lift κ κ Q (augmentationChar κ Q hs)

theorem augmentation_single (hs : IsSharp Q) (q : Q) (c : κ) :
    augmentation κ Q hs (AddMonoidAlgebra.single q c) = if q = 0 then c else 0 := by
  classical
  rw [augmentation, AddMonoidAlgebra.lift_single]
  by_cases h : q = 0
  · subst h; simp [augmentationChar]
  · simp [augmentationChar, h]

theorem sub_algebraMap_augmentation_mem (hs : IsSharp Q) (x : AddMonoidAlgebra κ Q) :
    x - algebraMap κ _ (augmentation κ Q hs x) ∈ nonzeroMonomialIdeal (AddMonoidAlgebra.of κ Q) := by
  classical
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, show x + y - (algebraMap κ _ (augmentation κ Q hs x) + algebraMap κ _ (augmentation κ Q hs y)) =
      (x - algebraMap κ _ (augmentation κ Q hs x)) + (y - algebraMap κ _ (augmentation κ Q hs y)) by ring]
    exact Ideal.add_mem _ hx hy
  | single q c =>
    rw [augmentation_single]
    by_cases h : q = 0
    · subst h; simp [AddMonoidAlgebra.coe_algebraMap]
    · rw [if_neg h, map_zero, sub_zero]
      have : AddMonoidAlgebra.single q c = AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.of κ Q (Multiplicative.ofAdd q) := by
        rw [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]; rfl
      rw [this]
      exact Ideal.mul_mem_left _ _ (monomial_mem_nonzeroMonomialIdeal _ h)

theorem ker_augmentation (hs : IsSharp Q) : RingHom.ker (augmentation κ Q hs).toRingHom = nonzeroMonomialIdeal (AddMonoidAlgebra.of κ Q) := by
  classical
  apply le_antisymm
  · intro x hx
    have := sub_algebraMap_augmentation_mem κ Q hs x
    rwa [show (augmentation κ Q hs) x = 0 from hx, map_zero, sub_zero] at this
  · rw [nonzeroMonomialIdeal, Ideal.span_le]
    rintro _ ⟨q, hq, rfl⟩
    show augmentation κ Q hs _ = 0
    rw [AddMonoidAlgebra.of_apply, toAdd_ofAdd, augmentation_single, if_neg hq]

theorem augmentation_surjective (hs : IsSharp Q) : Function.Surjective (augmentation κ Q hs) := fun c =>
  ⟨algebraMap κ _ c, AlgHom.commutes _ c⟩

theorem nonzeroMonomialIdeal_isMaximal (hs : IsSharp Q) : (nonzeroMonomialIdeal (AddMonoidAlgebra.of κ Q)).IsMaximal := by
  rw [← ker_augmentation κ Q hs]; exact RingHom.ker_isMaximal_of_surjective _ (augmentation_surjective κ Q hs)

end

end FlatToricModelOfRegularQuotient
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
