import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.ExtendedReesAlgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.FrobeniusComap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.AssociatedGradedBijective
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.MonoidAlgebraKrullDim
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace WeightFiltrationGraded
universe u

open IsLocalRing LaurentPolynomial AddMonoidAlgebra Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension

variable {O : Type u} [CommRing O] {M : Type*} [AddCommMonoid M]

def weightIdeal (χ : Multiplicative M →* O) (lam : M →+ ℕ) (s : ℕ) : Ideal O :=
  Ideal.span {x | ∃ q : M, s ≤ lam q ∧ x = χ (Multiplicative.ofAdd q)}

def nonzeroMonomialIdeal (χ : Multiplicative M →* O) : Ideal O :=
  Ideal.span {x | ∃ q : M, q ≠ 0 ∧ x = χ (Multiplicative.ofAdd q)}

theorem weightIdeal_one_eq_nonzeroMonomialIdeal (χ : Multiplicative M →* O) (lam : M →+ ℕ) (hlam : ∀ q, lam q = 0 → q = 0) :
    weightIdeal χ lam 1 = nonzeroMonomialIdeal χ := by
  unfold weightIdeal nonzeroMonomialIdeal
  congr 1; ext x
  refine ⟨fun ⟨q, hq, e⟩ => ⟨q, fun h => by simp [h] at hq, e⟩, fun ⟨q, hq, e⟩ => ⟨q, ?_, e⟩⟩
  by_contra h; exact hq (hlam q (by omega))

theorem apply_ofAdd_mem_weightIdeal (χ : Multiplicative M →* O) (lam : M →+ ℕ) (q : M) :
    χ (Multiplicative.ofAdd q) ∈ weightIdeal χ lam (lam q) := Ideal.subset_span ⟨q, le_rfl, rfl⟩

def weightFiltration (χ : Multiplicative M →* O) (lam : M →+ ℕ) : IdealFiltration O where
  F := weightIdeal χ lam
  zero := (Ideal.eq_top_iff_one _).2 (by
    have := apply_ofAdd_mem_weightIdeal χ lam 0; simpa using this)
  anti := fun a b h => Ideal.span_mono fun x ⟨q, hq, e⟩ => ⟨q, h.trans hq, e⟩
  mul := fun i j => by
    unfold weightIdeal
    rw [Ideal.span_mul_span', Ideal.span_le]
    rintro _ ⟨_, ⟨q, hq, rfl⟩, _, ⟨q', hq', rfl⟩, rfl⟩
    refine Ideal.subset_span ⟨q + q', by simp; omega, ?_⟩
    rw [ofAdd_add, map_mul]

variable (χ : Multiplicative M →* O) (lam : M →+ ℕ)

noncomputable def reesMonomial (n : ℕ) (a : O) (ha : a ∈ (weightFiltration χ lam).F n) : extendedReesAlgebra (weightFiltration χ lam) :=
  ⟨C a * T (n : ℤ), Algebra.subset_adjoin (Or.inr ⟨n, a, ha, rfl⟩)⟩

theorem T_natCast_eq_T_mul_T_neg_one_pow {n k : ℕ} (h : n ≤ k) : (T (n : ℤ) : LaurentPolynomial O) = T k * T (-1) ^ (k - n) := by
  rw [T_pow, ← T_add]; congr 1; push_cast [Nat.cast_sub h]; ring

theorem reesMonomial_eq_mul_invT_pow {n : ℕ} (q : M) (h : n ≤ lam q) :
    reesMonomial χ lam n (χ (Multiplicative.ofAdd q)) ((weightFiltration χ lam).anti h (apply_ofAdd_mem_weightIdeal χ lam q)) =
      reesMonomial χ lam (lam q) _ (apply_ofAdd_mem_weightIdeal χ lam q) * invT (weightFiltration χ lam) ^ (lam q - n) := by
  apply Subtype.ext
  simp only [reesMonomial, invT, Subalgebra.coe_mul, SubmonoidClass.coe_pow]
  rw [T_natCast_eq_T_mul_T_neg_one_pow h, mul_assoc]

noncomputable abbrev reesToAssociatedGraded : extendedReesAlgebra (weightFiltration χ lam) →+* associatedGraded (weightFiltration χ lam) := Ideal.Quotient.mk _

theorem reesToAssociatedGraded_invT : reesToAssociatedGraded χ lam (invT (weightFiltration χ lam)) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

theorem algebraMap_eq_reesMonomial_mul_invT (a : O) (ha : a ∈ (weightFiltration χ lam).F 1) :
    algebraMap O (extendedReesAlgebra (weightFiltration χ lam)) a = reesMonomial χ lam 1 a ha * invT (weightFiltration χ lam) := by
  apply Subtype.ext
  simp only [reesMonomial, invT, Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
  rw [mul_assoc, ← T_add]; simp

noncomputable def quotientToAssocGraded : O ⧸ (weightFiltration χ lam).F 1 →+* associatedGraded (weightFiltration χ lam) :=
  Ideal.Quotient.lift _ ((reesToAssociatedGraded χ lam).comp (algebraMap O _)) fun a ha => by
    rw [RingHom.comp_apply, algebraMap_eq_reesMonomial_mul_invT χ lam a ha, map_mul, reesToAssociatedGraded_invT, mul_zero]

noncomputable def associatedGradedMonomial : Multiplicative M →* associatedGraded (weightFiltration χ lam) where
  toFun q := reesToAssociatedGraded χ lam (reesMonomial χ lam (lam q.toAdd) (χ q) (apply_ofAdd_mem_weightIdeal χ lam q.toAdd))
  map_one' := by
    rw [← map_one (reesToAssociatedGraded χ lam)]; congr 1; apply Subtype.ext; simp [reesMonomial]
  map_mul' a b := by
    rw [← map_mul]; congr 1; apply Subtype.ext
    simp only [reesMonomial, Subalgebra.coe_mul, toAdd_mul, map_add, map_mul, Nat.cast_add, T_add]
    ring

noncomputable def monoidAlgebraToAssociatedGraded : AddMonoidAlgebra (O ⧸ (weightFiltration χ lam).F 1) M →+* associatedGraded (weightFiltration χ lam) :=
  liftNCRingHom (quotientToAssocGraded χ lam) (associatedGradedMonomial χ lam) fun _ _ => Commute.all _ _

theorem monoidAlgebraToAssociatedGraded_single (q : M) (c : O) : monoidAlgebraToAssociatedGraded χ lam (single q (Ideal.Quotient.mk _ c)) =
    reesToAssociatedGraded χ lam (algebraMap O _ c * reesMonomial χ lam (lam q) (χ (Multiplicative.ofAdd q)) (apply_ofAdd_mem_weightIdeal χ lam q)) := by
  simp [monoidAlgebraToAssociatedGraded, liftNCRingHom_single, quotientToAssocGraded, associatedGradedMonomial]

theorem associatedGradedMonomial_mem_range (q : M) : associatedGradedMonomial χ lam (Multiplicative.ofAdd q) ∈ (monoidAlgebraToAssociatedGraded χ lam).range :=
  ⟨single q 1, by simp [monoidAlgebraToAssociatedGraded, liftNCRingHom_single]⟩

theorem reesToAssociatedGraded_algebraMap_mem_range (c : O) : reesToAssociatedGraded χ lam (algebraMap O _ c) ∈ (monoidAlgebraToAssociatedGraded χ lam).range :=
  ⟨single 0 (Ideal.Quotient.mk _ c), by simp [monoidAlgebraToAssociatedGraded, liftNCRingHom_single, quotientToAssocGraded]⟩

theorem reesToAssociatedGraded_reesMonomial_mem_range (n : ℕ) (a : O) (ha : a ∈ (weightFiltration χ lam).F n) :
    reesToAssociatedGraded χ lam (reesMonomial χ lam n a ha) ∈ (monoidAlgebraToAssociatedGraded χ lam).range := by
  refine Submodule.span_induction (p := fun a ha => reesToAssociatedGraded χ lam (reesMonomial χ lam n a ha) ∈ (monoidAlgebraToAssociatedGraded χ lam).range)
    ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨q, hq, rfl⟩
    rw [reesMonomial_eq_mul_invT_pow χ lam q hq, map_mul, map_pow, reesToAssociatedGraded_invT]
    exact mul_mem (associatedGradedMonomial_mem_range χ lam q) (pow_mem (zero_mem _) _)
  · convert zero_mem (monoidAlgebraToAssociatedGraded χ lam).range
    rw [← map_zero (reesToAssociatedGraded χ lam)]; congr 1; apply Subtype.ext; simp [reesMonomial]
  · intro x y hx hy h1 h2
    convert add_mem h1 h2 using 1
    rw [← RingHom.map_add]; congr 1; apply Subtype.ext; simp [reesMonomial, add_mul]
  · intro c x hx h
    convert mul_mem (reesToAssociatedGraded_algebraMap_mem_range χ lam c) h using 1
    rw [← map_mul]; congr 1; apply Subtype.ext; simp [reesMonomial, mul_assoc]

theorem surjective_monoidAlgebraToAssociatedGraded : Function.Surjective (monoidAlgebraToAssociatedGraded χ lam) := by
  intro x
  obtain ⟨⟨y, hy⟩, rfl⟩ := Ideal.Quotient.mk_surjective x
  change reesToAssociatedGraded χ lam ⟨y, hy⟩ ∈ (monoidAlgebraToAssociatedGraded χ lam).range
  refine Algebra.adjoin_induction (p := fun y hy => reesToAssociatedGraded χ lam ⟨y, hy⟩ ∈ (monoidAlgebraToAssociatedGraded χ lam).range)
    ?_ ?_ ?_ ?_ hy
  · rintro x (rfl | ⟨n, a, ha, rfl⟩)
    · rw [show (⟨T (-1), _⟩ : extendedReesAlgebra (weightFiltration χ lam)) = invT _ from rfl, reesToAssociatedGraded_invT]; exact zero_mem _
    · exact reesToAssociatedGraded_reesMonomial_mem_range χ lam n a ha
  · intro c; exact reesToAssociatedGraded_algebraMap_mem_range χ lam c
  · intro x y hx hy h1 h2
    convert add_mem h1 h2 using 1; rw [← RingHom.map_add]; rfl
  · intro x y hx hy h1 h2
    convert mul_mem h1 h2 using 1; rw [← map_mul]; rfl

theorem extendedReesAlgebra_fg [AddMonoid.FG M] : (extendedReesAlgebra (weightFiltration χ lam)).FG := by
  classical
  obtain ⟨G, hG, -⟩ := (AddMonoid.FG.fg_top (M := M)).exists_minimal_closure_eq
  let s0 : Finset (LaurentPolynomial O) :=
    insert (T (-1)) (G.image fun g => C (χ (Multiplicative.ofAdd g)) * T (lam g : ℤ))
  have hs0 : ∀ x, x ∈ (s0 : Set (LaurentPolynomial O)) ↔ x = T (-1) ∨
      ∃ g ∈ G, C (χ (Multiplicative.ofAdd g)) * T (lam g : ℤ) = x := by
    intro x; simp [s0]
  refine ⟨s0, le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff]; intro x hx
    rcases (hs0 x).1 hx with rfl | ⟨g, _, rfl⟩
    · exact Algebra.subset_adjoin (Or.inl rfl)
    · exact Algebra.subset_adjoin (Or.inr ⟨lam g, _, apply_ofAdd_mem_weightIdeal χ lam g, rfl⟩)
  · set A := Algebra.adjoin O (s0 : Set (LaurentPolynomial O))
    have hT : (T (-1) : LaurentPolynomial O) ∈ A := Algebra.subset_adjoin ((hs0 _).2 (Or.inl rfl))
    have hq : ∀ q : M, C (χ (Multiplicative.ofAdd q)) * T (lam q : ℤ) ∈ A := by
      intro q
      have : q ∈ AddSubmonoid.closure (G : Set M) := hG ▸ AddSubmonoid.mem_top q
      induction this using AddSubmonoid.closure_induction with
      | mem g hg => exact Algebra.subset_adjoin ((hs0 _).2 (Or.inr ⟨g, hg, rfl⟩))
      | zero => simp
      | add a b _ _ ha hb =>
        convert mul_mem ha hb using 1
        simp only [ofAdd_add, map_mul, map_add, Nat.cast_add, T_add]; ring
    rw [extendedReesAlgebra, Algebra.adjoin_le_iff]
    rintro x (rfl | ⟨n, a, ha, rfl⟩)
    · exact hT
    · refine Submodule.span_induction (p := fun a _ => C a * T (n : ℤ) ∈ A) ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨q, hq', rfl⟩
        rw [T_natCast_eq_T_mul_T_neg_one_pow hq', ← mul_assoc]; exact mul_mem (hq q) (pow_mem hT _)
      · simp
      · intro x y _ _ h1 h2; rw [map_add, add_mul]; exact add_mem h1 h2
      · intro c x _ h
        rw [smul_eq_mul, map_mul, mul_assoc]
        exact mul_mem (by simpa using A.algebraMap_mem c) h

theorem isNoetherianRing_extendedReesAlgebra [AddMonoid.FG M] [IsNoetherianRing O] : IsNoetherianRing (extendedReesAlgebra (weightFiltration χ lam)) :=
  have := (Subalgebra.fg_iff_finiteType _).1 (extendedReesAlgebra_fg χ lam)
  Algebra.FiniteType.isNoetherianRing O _

theorem weightFiltration_ideal_one_le_maximalIdeal [IsLocalRing O] (hlam0 : ∀ q, lam q = 0 → q = 0)
    (hχ : ∀ q : M, q ≠ 0 → χ (Multiplicative.ofAdd q) ∈ maximalIdeal O) :
    (weightFiltration χ lam).F 1 ≤ maximalIdeal O := by
  change weightIdeal χ lam 1 ≤ _
  rw [weightIdeal_one_eq_nonzeroMonomialIdeal χ lam hlam0, nonzeroMonomialIdeal, Ideal.span_le]
  rintro _ ⟨q, hq, rfl⟩; exact hχ q hq

end WeightFiltrationGraded

namespace WeightFiltrationGraded
universe u
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension
variable {O : Type u} [CommRing O] [IsNoetherianRing O] [IsLocalRing O] {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} (χ : Multiplicative Q →* O) (lam : Q →+ ℕ)

theorem ringKrullDim_associatedGraded_eq (hbb : KrullDimAssociatedGradedEq.{u}) (hQ : Q.FG) (hlam0 : ∀ q, lam q = 0 → q = 0)
    (hχ : ∀ q : Q, q ≠ 0 → χ (Multiplicative.ofAdd q) ∈ maximalIdeal O) :
    ringKrullDim (associatedGraded (weightFiltration χ lam)) = ringKrullDim O := by
  have : AddMonoid.FG Q := (AddMonoid.fg_iff_addSubmonoid_fg Q).2 hQ
  exact hbb O _ (weightFiltration_ideal_one_le_maximalIdeal χ lam hlam0 hχ) (isNoetherianRing_extendedReesAlgebra χ lam)

theorem ringKrullDim_le_quotient_add_spanFinrank (hbb : KrullDimAssociatedGradedEq.{u}) (hQ : Q.FG) (hlam0 : ∀ q, lam q = 0 → q = 0)
    (hχ : ∀ q : Q, q ≠ 0 → χ (Multiplicative.ofAdd q) ∈ maximalIdeal O) :
    ringKrullDim O ≤ ringKrullDim (O ⧸ (weightFiltration χ lam).F 1) + (MonoidAlgebraDimension.spanFinrank Q : WithBot ℕ∞) := by
  rw [← ringKrullDim_associatedGraded_eq χ lam hbb hQ hlam0 hχ]
  exact (ringKrullDim_le_of_surjective _ (surjective_monoidAlgebraToAssociatedGraded χ lam)).trans (MonoidAlgebraDimension.ringKrullDim_addMonoidAlgebra_le _ Q hQ)

theorem isDomain_addMonoidAlgebra (R : Type*) [CommRing R] [IsDomain R] : IsDomain (AddMonoidAlgebra R Q) :=
  have : Function.Injective (AddMonoidAlgebra.mapDomainRingHom R Q.subtype) :=
    AddMonoidAlgebra.mapDomain_injective Subtype.val_injective
  this.isDomain _

theorem bijective_monoidAlgebraToAssociatedGraded_of_dim_eq (hbb : KrullDimAssociatedGradedEq.{u}) (hQ : Q.FG) (hlam0 : ∀ q, lam q = 0 → q = 0)
    (hχ : ∀ q : Q, q ≠ 0 → χ (Multiplicative.ofAdd q) ∈ maximalIdeal O)
    [IsDomain (O ⧸ (weightFiltration χ lam).F 1)]
    (hdim : ringKrullDim O = ringKrullDim (O ⧸ (weightFiltration χ lam).F 1) + (MonoidAlgebraDimension.spanFinrank Q : WithBot ℕ∞)) :
    Function.Bijective (monoidAlgebraToAssociatedGraded χ lam) := by
  have : AddMonoid.FG Q := (AddMonoid.fg_iff_addSubmonoid_fg Q).2 hQ
  have := isDomain_addMonoidAlgebra (Q := Q) (O ⧸ (weightFiltration χ lam).F 1)
  refine associatedGraded_bijective_of_ringKrullDim_eq hbb O (weightFiltration χ lam) (weightFiltration_ideal_one_le_maximalIdeal χ lam hlam0 hχ) (isNoetherianRing_extendedReesAlgebra χ lam) (monoidAlgebraToAssociatedGraded χ lam)
    (surjective_monoidAlgebraToAssociatedGraded χ lam) (le_antisymm ?_ ?_) ringKrullDim_lt_top
  · rw [hdim]; exact MonoidAlgebraDimension.ringKrullDim_addMonoidAlgebra_le _ Q hQ
  · rw [← ringKrullDim_associatedGraded_eq χ lam hbb hQ hlam0 hχ]; exact ringKrullDim_le_of_surjective _ (surjective_monoidAlgebraToAssociatedGraded χ lam)

end WeightFiltrationGraded
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
