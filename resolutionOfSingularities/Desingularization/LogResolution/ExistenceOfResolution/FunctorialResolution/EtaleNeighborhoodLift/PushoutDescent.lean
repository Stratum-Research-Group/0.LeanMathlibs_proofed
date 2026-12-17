import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LocalizationDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftAlongClosed.StandardEtalePushout
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Unramified.LocalStructure
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoodLift.PushoutDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoodLift.exists_descent_through_pushout {S S'' B : Type u} [CommRing S] [CommRing S''] [CommRing B] [Algebra S S'']
    (e : S) (ι₁ : (S ⧸ Ideal.span {e}) →+* B) (ψ : S'' →+* B)
    (hPO : IsPushout (CommRingCat.ofHom (algebraMap S (S ⧸ Ideal.span {e})))
      (CommRingCat.ofHom (algebraMap S S'')) (CommRingCat.ofHom ι₁) (CommRingCat.ofHom ψ))
    (e'' : S'') (qm : (S ⧸ Ideal.span {e}) →+* (S'' ⧸ Ideal.span {e''})) (he : e'' = algebraMap S S'' e)
    (hq : qm.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp (algebraMap S S'')) :
    ∃ d : CommRingCat.of B ⟶ CommRingCat.of (S'' ⧸ Ideal.span {e''}), IsIso d ∧
      CommRingCat.ofHom ι₁ ≫ d = CommRingCat.ofHom qm := by
  have hw : ∀ x : S, ψ (algebraMap S S'' x) = ι₁ (Ideal.Quotient.mk _ x) := fun x =>
    (congrArg (fun f => f.hom x) hPO.w).symm
  have hq' : ∀ x : S, qm (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (algebraMap S S'' x) :=
    fun x => congrArg (fun f => f x) hq
  let d := hPO.desc (CommRingCat.ofHom qm) (CommRingCat.ofHom (Ideal.Quotient.mk _)) (by
    ext x; exact hq' x)
  have hu : Ideal.span {e''} ≤ RingHom.ker ψ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, he, hw,
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self e) :
        Ideal.Quotient.mk (Ideal.span {e}) e = 0), map_zero]
  let u : (S'' ⧸ Ideal.span {e''}) →+* B := Ideal.Quotient.lift _ ψ (fun x hx => hu hx)
  refine ⟨d, ⟨CommRingCat.ofHom u, ?_, ?_⟩, hPO.inl_desc _ _ _⟩
  · apply hPO.hom_ext
    · rw [← Category.assoc, hPO.inl_desc, Category.comp_id]
      ext y
      show u (qm _) = ι₁ _
      rw [hq' y, ← hw y]
      rfl
    · rw [← Category.assoc, hPO.inr_desc, Category.comp_id]
      ext x
      rfl
  · ext y
    show d.hom (ψ y) = _
    have h := congrArg (fun f => f.hom y) (hPO.inr_desc (CommRingCat.ofHom qm)
      (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {e''}))) (by ext x; exact hq' x))
    exact h

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoodLift.PushoutDescent
