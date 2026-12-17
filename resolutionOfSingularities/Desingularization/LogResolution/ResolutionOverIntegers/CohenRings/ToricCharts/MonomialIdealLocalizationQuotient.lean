import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.KrullDimOfMaximalIdealMap
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace MonomialMaximalIdeal
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart

universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {p : ℕ} {A : Subalgebra Λ K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ} (T : SubalgebraToricChart p A Q e α) (P : Ideal A) [P.IsPrime]
  (z : Ideal T.S) [z.IsPrime]

theorem exists_sub_mem_maximalIdeal_sq (hBoundaryPrime : IsBoundaryPrime T.T z) [IsLocalRing (LocalizationQuotient z T.T.definingElement)] (φ : localizationAt A P →+* LocalizationQuotient z T.T.definingElement) [IsLocalHom φ]
    (hcomp : ∀ (a : A) (ha : (a : K) ∈ localizationAt A P) (s : T.S), T.O.ι a = Ideal.Quotient.mk _ s →
      φ ⟨a, ha⟩ = Ideal.Quotient.mk _ (algebraMap T.S (LocalizationAt z) s))
    (o : LocalizationQuotient z T.T.definingElement) : ∃ x : localizationAt A P, φ x - o ∈ maximalIdeal (LocalizationQuotient z T.T.definingElement) ^ 2 := by
  have hFFz : T.T.definingElement ∈ z := by
    have h1 : T.T.definingElement = (p : T.S) - T.T.interiorCharacter * T.T.g := rfl
    rw [h1]; exact z.sub_mem hBoundaryPrime.pz (z.mul_mem_right _ hBoundaryPrime.αz)
  set c : LocalizationQuotient z T.T.definingElement := Ideal.Quotient.mk _ (algebraMap T.S (LocalizationAt z) T.T.interiorCharacter) with hc
  have hcm : c ∈ maximalIdeal (LocalizationQuotient z T.T.definingElement) := by
    rw [mem_maximalIdeal, mem_nonunits_iff, hc, MonomialIdealExpansion.isUnit_mk_algebraMap_iff_notMem hFFz, not_not]; exact hBoundaryPrime.αz
  have hS : ∀ s : T.S, ∃ x : localizationAt A P, ∃ w : LocalizationQuotient z T.T.definingElement,
      φ x = Ideal.Quotient.mk _ (algebraMap T.S (LocalizationAt z) s) - c ^ 2 * w := by
    intro s
    obtain ⟨a, w, hw⟩ := (T.O.modπ 2).1 s
    refine ⟨⟨a, le_localizationAt A P a.2⟩, Ideal.Quotient.mk _ (algebraMap T.S (LocalizationAt z) w), ?_⟩
    rw [hcomp a (le_localizationAt A P a.2) (s - T.T.interiorCharacter ^ 2 * w) (by rw [map_sub, ← hw, sub_sub_cancel]), hc]
    simp only [map_sub, map_mul, map_pow]
  obtain ⟨o', rfl⟩ := Ideal.Quotient.mk_surjective o
  obtain ⟨⟨s, t⟩, hst⟩ := IsLocalization.mk'_surjective z.primeCompl o'
  have hst' : IsLocalization.mk' (LocalizationAt z) s t = o' := hst
  subst hst'
  obtain ⟨xs, ws, hs⟩ := hS s
  obtain ⟨xt, wt, ht⟩ := hS t
  have htu : IsUnit (Ideal.Quotient.mk (Ideal.span {algebraMap T.S (LocalizationAt z) T.T.definingElement}) (algebraMap T.S (LocalizationAt z) (t : T.S))) :=
    (MonomialIdealExpansion.isUnit_mk_algebraMap_iff_notMem hFFz (t : T.S)).2 t.2
  have hxt : IsUnit (φ xt) := by
    by_contra hn
    have h1 : φ xt ∈ maximalIdeal (LocalizationQuotient z T.T.definingElement) := (mem_maximalIdeal _).2 (mem_nonunits_iff.2 hn)
    have h2 : φ xt + c ^ 2 * wt ∈ maximalIdeal (LocalizationQuotient z T.T.definingElement) :=
      Ideal.add_mem _ h1 (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hcm 2 two_pos))
    rw [ht, sub_add_cancel] at h2
    exact (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 h2)) htu
  have hxt' : IsUnit xt := (isUnit_map_iff φ xt).1 hxt
  set o := Ideal.Quotient.mk (Ideal.span {algebraMap T.S (LocalizationAt z) T.T.definingElement}) (IsLocalization.mk' (LocalizationAt z) s t) with ho
  have hot : o * Ideal.Quotient.mk _ (algebraMap T.S (LocalizationAt z) (t : T.S)) =
      Ideal.Quotient.mk _ (algebraMap T.S (LocalizationAt z) s) := by
    rw [ho, ← map_mul, IsLocalization.mk'_spec]
  have key : φ xs - o * φ xt = c ^ 2 * (o * wt - ws) := by
    rw [hs, ht, mul_sub, hot]; ring
  have h1 : φ xt * φ (↑hxt'.unit⁻¹ : localizationAt A P) = 1 := by rw [← map_mul, IsUnit.mul_val_inv, map_one]
  have h2 : φ (xs * ↑hxt'.unit⁻¹) - o = (φ xs - o * φ xt) * φ (↑hxt'.unit⁻¹ : localizationAt A P) := by
    rw [map_mul]; linear_combination o * h1
  refine ⟨xs * ↑hxt'.unit⁻¹, ?_⟩
  rw [h2, key, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hcm 2)

end

section
variable {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {pz : ULiftInt.{u}} {S : Type u} [CommRing S]
  [Algebra (AddMonoidAlgebra ULiftInt.{u} Q) S] {z : Ideal S} [z.IsPrime] {FF : S}

theorem monomial_localizationQuotient_eq_mk (q : Q) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q (LocalizationQuotient z FF) q = Ideal.Quotient.mk _ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q (LocalizationAt z) q) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial
  rw [IsScalarTower.algebraMap_apply (AddMonoidAlgebra ULiftInt.{u} Q) (LocalizationAt z) (LocalizationQuotient z FF)]
  rfl

theorem monomial_localizationAt_eq_algebraMap (q : Q) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q (LocalizationAt z) q = algebraMap S (LocalizationAt z) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q S q) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial
  rw [IsScalarTower.algebraMap_apply (AddMonoidAlgebra ULiftInt.{u} Q) S (LocalizationAt z)]

theorem const_localizationAt_eq_algebraMap (a : ULiftInt.{u}) : const ULiftInt.{u} Q (LocalizationAt z) a = algebraMap S (LocalizationAt z) (const ULiftInt.{u} Q S a) := by
  unfold const
  rw [IsScalarTower.algebraMap_apply (AddMonoidAlgebra ULiftInt.{u} Q) S (LocalizationAt z)]

theorem monomialIdeal_localizationQuotient_eq_map (E : Set (Fin r → ℤ)) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q (LocalizationQuotient z FF) E = (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q (LocalizationAt z) E).map (Ideal.Quotient.mk _) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal
  rw [Ideal.map_span]
  congr 1
  ext t
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨_, ⟨q, hq, rfl⟩, (monomial_localizationQuotient_eq_mk q).symm⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, (monomial_localizationQuotient_eq_mk q)⟩

theorem algebraMap_mem_monomialIdeal_of_mem (E : Set (Fin r → ℤ)) (x : S) (hx : x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q S E) :
    algebraMap S (LocalizationAt z) x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q (LocalizationAt z) E := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal at *
  have := Ideal.mem_map_of_mem (algebraMap S (LocalizationAt z)) hx
  rw [Ideal.map_span] at this
  refine (Ideal.span_le.2 ?_) this
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  exact Ideal.subset_span ⟨q, hq, (monomial_localizationAt_eq_algebraMap q).symm⟩

variable (H : FlatToricBoundaryHypotheses ULiftInt.{u} Q pz S z FF)
include H

theorem definingElement_sub_const_mem_monomialIdeal : algebraMap S (LocalizationAt z) FF - const ULiftInt.{u} Q (LocalizationAt z) pz ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q (LocalizationAt z) (nonUnitExponents ULiftInt.{u} Q S z) := by
  have h := algebraMap_mem_monomialIdeal_of_mem (z := z) _ _ H.sub_const_mem_monomialIdeal
  rwa [map_sub, ← const_localizationAt_eq_algebraMap] at h

theorem span_definingElement_sup_eq_span_const_sup : Ideal.span {algebraMap S (LocalizationAt z) FF} ⊔ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q (LocalizationAt z) (nonUnitExponents ULiftInt.{u} Q S z) =
    Ideal.span {const ULiftInt.{u} Q (LocalizationAt z) pz} ⊔ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q (LocalizationAt z) (nonUnitExponents ULiftInt.{u} Q S z) := by
  have hd := definingElement_sub_const_mem_monomialIdeal H
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    rw [Ideal.span_le, Set.singleton_subset_iff]
    rw [show algebraMap S (LocalizationAt z) FF = (algebraMap S (LocalizationAt z) FF - const ULiftInt.{u} Q (LocalizationAt z) pz) + const ULiftInt.{u} Q (LocalizationAt z) pz by ring]
    exact Ideal.add_mem _ (Ideal.mem_sup_right hd) (Ideal.mem_sup_left (Ideal.subset_span rfl))
  · refine sup_le ?_ le_sup_right
    rw [Ideal.span_le, Set.singleton_subset_iff]
    rw [show const ULiftInt.{u} Q (LocalizationAt z) pz = algebraMap S (LocalizationAt z) FF - (algebraMap S (LocalizationAt z) FF - const ULiftInt.{u} Q (LocalizationAt z) pz) by ring]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span rfl)) (Ideal.mem_sup_right hd)

noncomputable def quotientMonomialIdealEquiv : (LocalizationQuotient z FF ⧸ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q (LocalizationQuotient z FF) (nonUnitExponents ULiftInt.{u} Q S z)) ≃+*
    (LocalizationAt z ⧸ (Ideal.span {const ULiftInt.{u} Q (LocalizationAt z) pz} ⊔ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q (LocalizationAt z) (nonUnitExponents ULiftInt.{u} Q S z))) :=
  (Ideal.quotEquivOfEq (monomialIdeal_localizationQuotient_eq_map (z := z) (FF := FF) _)).trans
    ((DoubleQuot.quotQuotEquivQuotSup _ _).trans (Ideal.quotEquivOfEq (span_definingElement_sup_eq_span_const_sup H)))

theorem ringKrullDim_quotient_monomialIdeal_eq : ringKrullDim (LocalizationQuotient z FF ⧸ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q (LocalizationQuotient z FF) (nonUnitExponents ULiftInt.{u} Q S z)) =
    ringKrullDim (LocalizationAt z ⧸ (Ideal.span {const ULiftInt.{u} Q (LocalizationAt z) pz} ⊔ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q (LocalizationAt z) (nonUnitExponents ULiftInt.{u} Q S z))) :=
  ringKrullDim_eq_of_ringEquiv (quotientMonomialIdealEquiv H)

theorem maximalIdeal_le_monomialIdeal_sup_span [IsLocalRing (LocalizationQuotient z FF)] {c' : ℕ} (y : Fin c' → LocalizationAt z)
    (hmax : Ideal.span {const ULiftInt.{u} Q (LocalizationAt z) pz} ⊔ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q (LocalizationAt z) (nonUnitExponents ULiftInt.{u} Q S z) ⊔ Ideal.span (Set.range y) =
      maximalIdeal (LocalizationAt z)) :
    maximalIdeal (LocalizationQuotient z FF) ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q (LocalizationQuotient z FF) (nonUnitExponents ULiftInt.{u} Q S z) ⊔
      Ideal.span (Set.range fun i => Ideal.Quotient.mk (Ideal.span {algebraMap S (LocalizationAt z) FF}) (y i)) := by
  intro o ho
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective o
  have hx : x ∈ maximalIdeal (LocalizationAt z) := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu; exact (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 ho)) (hu.map _)
  rw [← hmax] at hx
  have h := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span {algebraMap S (LocalizationAt z) FF})) hx
  refine (show (Ideal.span {const ULiftInt.{u} Q (LocalizationAt z) pz} ⊔ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q (LocalizationAt z) (nonUnitExponents ULiftInt.{u} Q S z) ⊔
      Ideal.span (Set.range y)).map (Ideal.Quotient.mk (Ideal.span {algebraMap S (LocalizationAt z) FF})) ≤ _ from ?_) h
  rw [Ideal.map_sup, Ideal.map_sup, ← monomialIdeal_localizationQuotient_eq_map]
  refine sup_le (sup_le ?_ le_sup_left) ?_
  · rw [Ideal.map_span, Ideal.span_le, Set.image_singleton, Set.singleton_subset_iff]
    have hd := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span {algebraMap S (LocalizationAt z) FF})) (definingElement_sub_const_mem_monomialIdeal H)
    rw [← monomialIdeal_localizationQuotient_eq_map, map_sub, Ideal.Quotient.mk_singleton_self, zero_sub] at hd
    exact Ideal.mem_sup_left ((Ideal.neg_mem_iff _).1 hd)
  · rw [Ideal.map_span, ← Set.range_comp]
    exact le_sup_right

end

end MonomialMaximalIdeal
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
