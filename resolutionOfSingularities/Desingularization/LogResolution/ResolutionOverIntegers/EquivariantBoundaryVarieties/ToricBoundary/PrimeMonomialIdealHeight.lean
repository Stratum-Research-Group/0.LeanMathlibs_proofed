import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FacePolyProjectionKrullDim
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

theorem isFace_self {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) : IsFace Q Q :=
  ⟨le_rfl, fun _ ha _ _ _ => ha⟩

theorem map_quotientFaceEquiv_map_mk (k : Type u) [CommRing k] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (p : k) (c : ℕ)
    (G : AddSubmonoid (Fin r → ℤ)) (hG : IsFace Q G) (w : Ideal (ToricPolynomialRing k Q c)) [w.IsPrime]
    (hw : primeMonomialIdeal k Q p (ToricPolynomialRing k Q c) ((Q : Set (Fin r → ℤ)) \ G) ≤ w) :
    (w.map (Ideal.Quotient.mk (primeMonomialIdeal k Q p (ToricPolynomialRing k Q c) ((Q : Set (Fin r → ℤ)) \ G)))).map
      (quotientFaceEquiv k Q p c G hG) = w.map (facePolyProjection k Q p G c hG) := by
  have h1 : ∀ y, facePolyProjection k Q p G c hG y ∈ w.map (facePolyProjection k Q p G c hG) ↔ y ∈ w := by
    intro y
    refine ⟨fun hy => ?_, Ideal.mem_map_of_mem _⟩
    obtain ⟨y', hy', he⟩ := (Ideal.mem_map_iff_of_surjective _ (facePolyProjection_surjective k Q p G c hG)).1 hy
    have hk : y' - y ∈ RingHom.ker (facePolyProjection k Q p G c hG) := by
      rw [RingHom.mem_ker, RingHom.map_sub, he, sub_self]
    rw [ker_facePolyProjection] at hk
    simpa using w.sub_mem hy' (hw hk)
  ext x
  obtain ⟨y, rfl⟩ := facePolyProjection_surjective k Q p G c hG x
  rw [h1, Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨x', hx', he⟩
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective x'
    rw [quotientFaceEquiv_mk] at he
    have hk : y' - y ∈ RingHom.ker (facePolyProjection k Q p G c hG) := by
      rw [RingHom.mem_ker, RingHom.map_sub, he, sub_self]
    rw [ker_facePolyProjection] at hk
    have hy' := (mk_mem_map_quotient_mk_iff w _ hw y').1 hx'
    simpa using w.sub_mem hy' (hw hk)
  · intro hy
    exact ⟨_, Ideal.mem_map_of_mem _ hy, quotientFaceEquiv_mk G hG y⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
