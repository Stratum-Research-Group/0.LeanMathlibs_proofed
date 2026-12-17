import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.StratificationData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.StalkDerivationData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.TransverseParameterConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.StalkDerivationData
open AlgebraicGeometry CategoryTheory IsLocalRing TrivSqZeroExt

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.stalk_derivation_datum_of_map (V : Scheme.{u}) {ι : Type} (B : ι → Set V) (x : V) (I : V.IdealSheafData) (N n M : ℕ)
    (AAx : Matrix (Fin M) (Fin n) (V.presheaf.stalk x)) (gx : Fin M → V.presheaf.stalk x) (τx : V.presheaf.stalk x)
    {A : Type u} [CommRing A] {ξ ρ : A} {ℓ : Fin n → A} (hdom : IsDomain (A ⧸ Ideal.span {ξ}))
    (hlr : IsLocalRing (A ⧸ Ideal.span {ξ})) (hξ : ∀ c : A, c * ξ = 0 → c = 0)
    (Φ : V.presheaf.stalk x →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderQuotient ξ ρ ℓ) (t w : A) (G : Fin M → A) (L : Fin M → Fin n → A)
    (hN : 1 ≤ N) (hw : IsUnit w) (hρ : ρ = t ^ N * w) (hloc : IsLocalHom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction ξ ρ ℓ).comp Φ))
    (hτ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction ξ ρ ℓ (Φ τx) = Ideal.Quotient.mk _ t) (ht0 : Ideal.Quotient.mk (Ideal.span {ξ}) t ≠ 0)
    (htm : ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {ξ}) t))
    (hI : ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.IsGermOfIdealSection V I x a → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction ξ ρ ℓ (Φ a) = 0)
    (hcol : ∀ m, x ∈ B m → ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.VanishesOnColour V B x m a → ∃ r : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderThickening A n, Ideal.Quotient.mk _ r = Φ a ∧
      ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {ξ}) r.fst) ∧ ∀ i, ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {ξ}) (r.snd i)))
    (hgx : ∀ k, Φ (gx k) = Ideal.Quotient.mk _ (inl (G k) + inr (ρ • L k)))
    (hG : ∀ k, ∃ rr ss : A, G k = t ^ (N - 1) * rr + ss * ξ ∧
      ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction ξ ρ ℓ (Φ (AAx k i)) = Ideal.Quotient.mk _ (L k i - ss * ℓ i))
    (hgI : ∀ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.IsGermOfIdealSection V I x (gx k)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.HasStalkDerivationDatum V B x I N n M AAx gx τx := by
  replace htm : Ideal.Quotient.mk (Ideal.span {ξ}) t ∈ maximalIdeal (A ⧸ Ideal.span {ξ}) := htm
  set Oy := A ⧸ Ideal.span {ξ}
  set mk : A →+* Oy := Ideal.Quotient.mk _
  set ev : V.presheaf.stalk x →+* Oy := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction ξ ρ ℓ).comp Φ with hev
  set D : V.presheaf.stalk x → (Fin n → Oy) := fun a i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.linearPart ξ ρ ℓ (Φ a) i with hD
  have hρm : mk ρ ∈ maximalIdeal Oy := by
    rw [hρ, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ htm N (by omega))
  set P : Ideal A := (maximalIdeal Oy).comap mk
  have hle : maximalIdeal (V.presheaf.stalk x) ^ 2 ⊔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.columnIdeal V B x ≤
      (Ideal.map (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.equationElement ξ ρ ℓ})) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.componentwiseIdeal (n := n) P)).comap Φ := by
    have hm : maximalIdeal (V.presheaf.stalk x) ≤
        (Ideal.map (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.equationElement ξ ρ ℓ})) (P.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.fstRingHom A n))).comap Φ := by
      intro a ha
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (Φ a)
      rw [Ideal.mem_comap, ← hr]
      refine Ideal.mem_map_of_mem _ ?_
      rw [Ideal.mem_comap, Ideal.mem_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.fstRingHom_apply]
      have hnu : ev a ∈ maximalIdeal Oy := by
        rw [mem_maximalIdeal, mem_nonunits_iff]
        exact fun hu => (mem_maximalIdeal _).1 ha (isUnit_of_map_unit ev a hu)
      rwa [hev, RingHom.comp_apply, ← hr, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction_mk] at hnu
    refine sup_le ?_ (Ideal.span_le.2 ?_)
    · rw [pow_two]
      refine le_trans (Ideal.mul_mono hm hm) (le_trans (Ideal.le_comap_mul Φ) (Ideal.comap_mono ?_))
      rw [← Ideal.map_mul]
      exact Ideal.map_mono (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.comap_fst_mul_le_componentwiseIdeal P)
    · rintro a ⟨m, hxm, hva⟩
      obtain ⟨r, hr, hr1, hr2⟩ := hcol m hxm a hva
      have hrK : r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.componentwiseIdeal P := ⟨hr1, hr2⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, ← hr]
      exact Ideal.mem_map_of_mem _ hrK
  have hform : ∀ k, ∃ rk : Fin n → Oy, ∀ i,
      D (gx k) i = ev τx ^ N * mk w * (ev (AAx k i) + ev τx ^ (N - 1) * rk i) := by
    intro k
    obtain ⟨rr, ss, hGk, hAA⟩ := hG k
    have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction ξ ρ ℓ (Φ (gx k)) = 0 := hI _ (hgI k)
    rw [hgx k] at h0
    obtain ⟨c, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.exists_fst_eq_mul_of_reduction_eq_zero h0
    have hcG : G k = c * ξ := by simpa using hc
    have hrr : mk rr = 0 := by
      have hξ0 : mk ξ = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ξ)
      have : mk (G k) = 0 := by rw [hcG, map_mul, hξ0, mul_zero]
      rw [hGk, map_add, map_mul, map_mul, map_pow] at this
      rw [hξ0, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ ht0)
    obtain ⟨rr', hrr'⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hrr)
    have hc' : c = ss + t ^ (N - 1) * rr' := by
      have := hξ (c - (ss + t ^ (N - 1) * rr')) (by
        have e1 : (c - (ss + t ^ (N - 1) * rr')) * ξ = c * ξ - (t ^ (N - 1) * (rr' * ξ) + ss * ξ) := by ring
        rw [e1, hrr', ← hGk, hcG, sub_self])
      exact sub_eq_zero.1 this
    refine ⟨fun i => mk (-(rr' * ℓ i)), fun i => ?_⟩
    have key : ρ * L k i - c * ρ * ℓ i =
        t ^ N * w * ((L k i - ss * ℓ i) + t ^ (N - 1) * (-(rr' * ℓ i))) := by rw [hρ, hc']; ring
    have hsnd : (inl (G k) + inr (ρ • L k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderThickening A n).snd i = ρ * L k i := by simp
    simp only [hD, hev, RingHom.comp_apply]
    rw [hgx k, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.linearPart_eq hξ hc, hsnd, key, hAA i, hτ]
    simp only [map_mul, map_pow, map_add, map_neg, map_sub]
    rfl
  choose r hr using hform
  refine ⟨Oy, inferInstance, inferInstance, inferInstance, ev, D, mk w, r, ?_, hw.map mk, ?_, ?_, ?_, ?_, ?_, ?_, hr⟩
  · exact hloc
  · intro a b hb
    funext i
    simp only [hD, Pi.smul_apply, smul_eq_mul, map_mul]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.linearPart_mul hξ _ _ hb i
  · intro a b ha hb
    funext i
    simp only [hD, Pi.add_apply, map_add]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.linearPart_add hξ _ _ ha hb i
  · rw [hev, RingHom.comp_apply, hτ]; exact ht0
  · rw [hev, RingHom.comp_apply, hτ]; exact htm
  · exact fun a ha => hI a ha
  · intro a ha0 ha i
    have h1 := hle ha
    rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
    obtain ⟨r0, hr0K, hr0⟩ := h1
    have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction ξ ρ ℓ (Ideal.Quotient.mk _ r0) = 0 := by rw [hr0]; exact ha0
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.linearPart_mem hξ (maximalIdeal Oy) hρm hr0K h0 i
    simp only [hD]
    rwa [← hr0]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.StalkDerivationData
