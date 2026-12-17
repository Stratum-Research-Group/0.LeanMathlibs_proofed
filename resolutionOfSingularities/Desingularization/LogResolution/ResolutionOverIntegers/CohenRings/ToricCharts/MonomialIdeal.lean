import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatLocalMapToToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientIsDomain
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart

universe u

namespace MonomialIdealExpansion

section
variable {R O : Type*} [CommRing R] [CommRing O] [IsLocalRing R] [IsLocalRing O] (φ : R →+* O) [IsLocalHom φ]

theorem mem_of_map_mem_map_of_flat (hf : φ.Flat) (I : Ideal R) {x : R} (h : φ x ∈ I.map φ) : x ∈ I := by
  let _ := φ.toAlgebra
  have : Module.Flat R O := hf
  have : IsLocalHom (algebraMap R O) := ‹IsLocalHom φ›
  have : Module.FaithfullyFlat R O := Module.FaithfullyFlat.of_flat_of_isLocalHom
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := O) I]
  exact h

theorem injective_of_flat (hf : φ.Flat) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h := mem_of_map_mem_map_of_flat φ hf ⊥ (x := x) (by rw [hx]; exact zero_mem _)
  simpa using h

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem isUnitIn_iff_isUnit (R : Subalgebra Λ K) (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hinv⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
    show (x : K) * (x : K)⁻¹ = 1
    exact mul_inv_cancel₀ h0
  · rintro ⟨u, rfl⟩
    have h1 : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      exact congrArg (fun y : R => (y : K)) u.mul_inv
    refine ⟨(u : R).2, fun h => ?_, ?_⟩
    · rw [h, zero_mul] at h1; exact zero_ne_one h1
    · rw [inv_eq_of_mul_eq_one_right h1]; exact ((u⁻¹ : Rˣ) : R).2

theorem spanIn_image (R : Subalgebra Λ K) (T : Set R) :
    spanIn R (Subtype.val '' T) = Subtype.val '' (Ideal.span T : Set R) := by
  unfold spanIn
  have h : (Subtype.val '' T : Set K) = (Algebra.linearMap R K) '' T := rfl
  rw [h, Submodule.span_image, Submodule.map_coe]
  rfl

end

section
variable {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {pz : ULiftInt.{u}} {S : Type u} [CommRing S]
  [Algebra (AddMonoidAlgebra ULiftInt.{u} Q) S] {z : Ideal S} [z.IsPrime] {FF : S}

theorem monomial_localizationQuotient (q : Q) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q (LocalizationQuotient z FF) q =
    Ideal.Quotient.mk _ (algebraMap S (LocalizationAt z) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q S q)) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial
  rw [IsScalarTower.algebraMap_apply (AddMonoidAlgebra ULiftInt.{u} Q) (LocalizationAt z) (LocalizationQuotient z FF),
    IsScalarTower.algebraMap_apply (AddMonoidAlgebra ULiftInt.{u} Q) S (LocalizationAt z)]
  rfl

theorem isUnit_mk_algebraMap_iff_notMem (hFF : FF ∈ z) (s : S) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {algebraMap S (LocalizationAt z) FF}) (algebraMap S (LocalizationAt z) s)) ↔ s ∉ z := by
  have hm : ∀ t ∈ z, algebraMap S (LocalizationAt z) t ∈ IsLocalRing.maximalIdeal (LocalizationAt z) := fun t ht =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (LocalizationAt z) z t).2 ht
  constructor
  · intro hu hs
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 hu
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at hy
    have h1 : algebraMap S (LocalizationAt z) s * y - 1 ∈ IsLocalRing.maximalIdeal (LocalizationAt z) :=
      (Ideal.span_le.2 (Set.singleton_subset_iff.2 (hm FF hFF))) hy
    have h2 : algebraMap S (LocalizationAt z) s * y ∈ IsLocalRing.maximalIdeal (LocalizationAt z) := Ideal.mul_mem_right _ _ (hm s hs)
    exact (IsLocalRing.maximalIdeal.isMaximal (LocalizationAt z)).ne_top
      ((Ideal.eq_top_iff_one _).2 (by simpa using sub_mem h2 h1))
  · intro hs
    exact (IsLocalization.map_units (LocalizationAt z) (⟨s, hs⟩ : z.primeCompl)).map _

theorem isUnit_monomial_iff_mem_unitFace (H : FlatToricBoundaryHypotheses ULiftInt.{u} Q pz S z FF) (q : Q) :
    IsUnit (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q (LocalizationQuotient z FF) q) ↔ (q : Fin r → ℤ) ∈ unitFace ULiftInt.{u} Q S z := by
  rw [monomial_localizationQuotient, isUnit_mk_algebraMap_iff_notMem H.FFz]
  constructor
  · intro h; exact ⟨q.2, h⟩
  · rintro ⟨_, h⟩; exact h

theorem isLocalRing_localizationQuotient (H : FlatToricBoundaryHypotheses ULiftInt.{u} Q pz S z FF) : IsLocalRing (LocalizationQuotient z FF) := by
  have := (quotientIsDomainWithMonomialValuations ULiftInt.{u} Q pz S z FF H).1
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

def monomialIdeal (R : Subalgebra Λ K) (e : Fin r → Kˣ) (E : Set (Fin r → ℤ)) : Ideal R :=
  Ideal.span {x : R | ∃ q ∈ E, (x : K) = unitMonomial e q}

theorem isUnitIn_unitMonomial_iff_mem_unitFace (H : FlatToricBoundaryHypotheses ULiftInt.{u} Q pz S z FF) (R : Subalgebra Λ K) (e : Fin r → Kˣ) (φ : R →+* LocalizationQuotient z FF)
    [IsLocalHom φ] (hQR : ∀ q ∈ Q, unitMonomial e q ∈ R)
    (hchi : ∀ q : Q, φ ⟨unitMonomial e q, hQR q q.2⟩ = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q (LocalizationQuotient z FF) q) (q : Q) :
    IsUnitIn R (unitMonomial e q) ↔ (q : Fin r → ℤ) ∈ unitFace ULiftInt.{u} Q S z := by
  rw [show unitMonomial e q = ((⟨unitMonomial e q, hQR q q.2⟩ : R) : K) from rfl, isUnitIn_iff_isUnit, ← isUnit_map_iff φ, hchi,
    isUnit_monomial_iff_mem_unitFace H]

theorem monomialSpanOfSet_eq_image_val_monomialIdeal (R : Subalgebra Λ K) (e : Fin r → Kˣ) (hQR : ∀ q ∈ Q, unitMonomial e q ∈ R) {E : Set (Fin r → ℤ)}
    (hE : E ⊆ Q) : monomialSpanOfSet R e E = Subtype.val '' (monomialIdeal R e E : Set R) := by
  unfold monomialSpanOfSet monomialIdeal
  rw [← spanIn_image]
  congr 1
  ext f
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨⟨unitMonomial e q, hQR q (hE hq)⟩, ⟨q, hq, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨q, hq, hx⟩, rfl⟩; exact ⟨q, hq, hx⟩

theorem nonunitMonomialIdeal_eq_image_monomialIdeal (H : FlatToricBoundaryHypotheses ULiftInt.{u} Q pz S z FF) (R : Subalgebra Λ K) (e : Fin r → Kˣ) (φ : R →+* LocalizationQuotient z FF)
    [IsLocalHom φ] (hQR : ∀ q ∈ Q, unitMonomial e q ∈ R)
    (hchi : ∀ q : Q, φ ⟨unitMonomial e q, hQR q q.2⟩ = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q (LocalizationQuotient z FF) q) :
    nonunitMonomialIdeal R e Q = Subtype.val '' (monomialIdeal R e (nonUnitExponents ULiftInt.{u} Q S z) : Set R) := by
  unfold nonunitMonomialIdeal monomialIdeal
  rw [← spanIn_image]
  congr 1
  ext f
  constructor
  · rintro ⟨q, hq, rfl, hN⟩
    exact ⟨⟨unitMonomial e q, hQR q hq⟩,
      ⟨q, ⟨hq, fun hu => hN.2 ((isUnitIn_unitMonomial_iff_mem_unitFace H R e φ hQR hchi ⟨q, hq⟩).2 hu)⟩, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨q, ⟨hq, hnu⟩, hx⟩, rfl⟩
    refine ⟨q, hq, hx, x.2, fun hu => hnu ?_⟩
    rw [hx] at hu
    exact (isUnitIn_unitMonomial_iff_mem_unitFace H R e φ hQR hchi ⟨q, hq⟩).1 hu

theorem map_monomialIdeal (R : Subalgebra Λ K) (e : Fin r → Kˣ) (φ : R →+* LocalizationQuotient z FF) (hQR : ∀ q ∈ Q, unitMonomial e q ∈ R)
    (hchi : ∀ q : Q, φ ⟨unitMonomial e q, hQR q q.2⟩ = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q (LocalizationQuotient z FF) q) {E : Set (Fin r → ℤ)} (hE : E ⊆ Q) :
    (monomialIdeal R e E).map φ = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q (LocalizationQuotient z FF) E := by
  unfold monomialIdeal Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal
  rw [Ideal.map_span]
  congr 1
  ext t
  constructor
  · rintro ⟨x, ⟨q, hq, hx⟩, rfl⟩
    refine ⟨⟨q, hE hq⟩, hq, ?_⟩
    rw [← hchi]
    congr 1
    exact Subtype.ext hx
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, hchi q⟩

theorem mem_monomialSpanOfSet_iff_map_mem (H : FlatToricBoundaryHypotheses ULiftInt.{u} Q pz S z FF) (R : Subalgebra Λ K) [IsLocalRing R] (e : Fin r → Kˣ)
    (φ : R →+* LocalizationQuotient z FF) [IsLocalHom φ] (hf : φ.Flat) (hQR : ∀ q ∈ Q, unitMonomial e q ∈ R)
    (hchi : ∀ q : Q, φ ⟨unitMonomial e q, hQR q q.2⟩ = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q (LocalizationQuotient z FF) q) {E : Set (Fin r → ℤ)} (hE : E ⊆ Q)
    (x : R) : (x : K) ∈ monomialSpanOfSet R e E ↔ φ x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q (LocalizationQuotient z FF) E := by
  have := isLocalRing_localizationQuotient H
  rw [monomialSpanOfSet_eq_image_val_monomialIdeal R e hQR hE, Subtype.val_injective.mem_set_image, ← map_monomialIdeal R e φ hQR hchi hE]
  exact ⟨fun h => Ideal.mem_map_of_mem φ h, mem_of_map_mem_map_of_flat φ hf _⟩

theorem mem_nonunitMonomialIdeal_iff_map_mem (H : FlatToricBoundaryHypotheses ULiftInt.{u} Q pz S z FF) (R : Subalgebra Λ K) [IsLocalRing R] (e : Fin r → Kˣ)
    (φ : R →+* LocalizationQuotient z FF) [IsLocalHom φ] (hf : φ.Flat) (hQR : ∀ q ∈ Q, unitMonomial e q ∈ R)
    (hchi : ∀ q : Q, φ ⟨unitMonomial e q, hQR q q.2⟩ = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q (LocalizationQuotient z FF) q) (x : R) :
    (x : K) ∈ nonunitMonomialIdeal R e Q ↔ φ x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q (LocalizationQuotient z FF) (nonUnitExponents ULiftInt.{u} Q S z) := by
  have := isLocalRing_localizationQuotient H
  rw [nonunitMonomialIdeal_eq_image_monomialIdeal H R e φ hQR hchi, Subtype.val_injective.mem_set_image,
    ← map_monomialIdeal R e φ hQR hchi (fun q (hq : q ∈ nonUnitExponents ULiftInt.{u} Q S z) => hq.1)]
  exact ⟨fun h => Ideal.mem_map_of_mem φ h, mem_of_map_mem_map_of_flat φ hf _⟩

end

end MonomialIdealExpansion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
