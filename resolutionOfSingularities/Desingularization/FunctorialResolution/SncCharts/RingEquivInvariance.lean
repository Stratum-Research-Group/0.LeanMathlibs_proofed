import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
import Desingularization.FunctorialResolution.SubringLocalization.SubringLocalization
namespace Desingularization.FunctorialResolution.SncCharts.RingEquivInvariance
open IsLocalRing

universe u

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.isSimpleNormalCrossing_of_ringEquiv {R R' : Type u} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R'] {r : ℕ}
    (e : R ≃+* R') (I : Ideal R) (C : Fin r → Ideal R) (h : _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R I C) :
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R' (I.map (e : R →+* R')) (fun l => (C l).map (e : R →+* R')) := by
  obtain ⟨hN, m, z, hz, hd, S, σ, hI, hC, hinj⟩ := h
  have hsurj : Function.Surjective (e : R →+* R') := e.surjective
  have hmapTop : ∀ K : Ideal R, K.map (e : R →+* R') ≠ ⊤ ↔ K ≠ ⊤ := fun K => by
    refine not_congr ⟨fun hK => ?_, fun hK => by rw [hK, Ideal.map_top]⟩
    rw [← Ideal.map_of_equiv (I := K) e, hK, Ideal.map_top]
  have hrad : ∀ K : Ideal R, (K.map (e : R →+* R')).radical = K.radical.map (e : R →+* R') := fun K =>
    (Ideal.map_radical_of_surjective hsurj (I := K) (by
      intro x hx
      rw [RingHom.mem_ker] at hx
      have : x = 0 := e.injective (by simpa using hx)
      rw [this]
      exact K.zero_mem)).symm
  have hsp : ∀ x : R, (Ideal.span {x}).map (e : R →+* R') = Ideal.span {e x} := fun x => by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  refine ⟨isNoetherianRing_of_ringEquiv R e, m, fun i => e (z i), ?_, ?_, S,
    fun l hl => σ l ((hmapTop _).1 hl), ?_, ?_, ?_⟩
  · have hr : Set.range (fun i => e (z i)) = (e : R →+* R') '' Set.range z := Set.range_comp _ _
    rw [hr, ← Ideal.map_span, hz]
    exact IsLocalRing.map_maximalIdeal_of_surjective _ e.surjective
  · rw [← hd, ringKrullDim_eq_of_ringEquiv e]
  · show (I.map (e : R →+* R')).radical = (Ideal.span {∏ i ∈ S, e (z i)}).radical
    rw [hrad, hI, ← hrad, hsp, map_prod]
  · intro l hl
    refine ⟨?_, (hC l _).2⟩
    show ((C l).map (e : R →+* R')).radical = (Ideal.span {e (z (σ l _))}).radical
    rw [hrad, (hC l _).1, ← hrad, hsp]
  · intro l l' h h' hll
    exact hinj l l' _ _ hll

end

end Desingularization.FunctorialResolution.SncCharts.RingEquivInvariance
