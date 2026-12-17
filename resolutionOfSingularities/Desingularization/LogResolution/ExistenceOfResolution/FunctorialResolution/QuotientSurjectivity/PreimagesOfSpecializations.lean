import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NowhereDenseCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.InjectivityOffUnits
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ColoredRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientSurjectivity.PreimagesOfSpecializations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientSurjectivity.mem_range_of_specializes {X P : Scheme.{u}} (m : X ⟶ P) [UniversallyClosed m] {a b : P}
    (hab : a ⤳ b) (ha : a ∈ Set.range m.base) : b ∈ Set.range m.base :=
  hab.mem_closed (m.isClosedMap.isClosed_range) ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientSurjectivity.germ_ne_zero_of_dense_basicOpen {Y : Scheme.{u}} (hN : ∀ y : Y, IsDomain (Y.presheaf.stalk y)) (t : Γ(Y, ⊤))
    (hd : Dense ((Y.basicOpen t : Y.Opens) : Set Y)) (z : Y) : Y.presheaf.germ ⊤ z trivial t ≠ 0 := by
  intro h0
  have h1 : Y.presheaf.germ ⊤ z trivial t = Y.presheaf.germ ⊤ z trivial 0 := by
    rw [h0, map_zero]
  obtain ⟨V, hzV, i1, i2, hV⟩ :=
    TopCat.Presheaf.germ_eq Y.presheaf (U := ⊤) (V := ⊤) z trivial trivial t 0 h1
  obtain ⟨v, hvV, hvD⟩ := hd.inter_open_nonempty V V.isOpen ⟨z, hzV⟩
  have hu : IsUnit (Y.presheaf.germ ⊤ v trivial t) := (Scheme.mem_basicOpen_top Y t v).mp hvD
  have hz : Y.presheaf.germ ⊤ v trivial t = 0 := by
    rw [← Y.presheaf.germ_res_apply i1 v hvV t, hV, map_zero, map_zero]
  have := hN v
  rw [hz] at hu
  exact not_isUnit_zero hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientSurjectivity.exists_preimage_of_isIso_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) [IsIso (f ∣_ U)] (y : Y)
    (hy : y ∈ U) : ∃ x : X, f.base x = y := by
  have hs : Function.Surjective (f ∣_ U).base := (f ∣_ U).surjective
  obtain ⟨x, hx⟩ := hs ⟨y, hy⟩
  refine ⟨x.1, ?_⟩
  have := congrArg Subtype.val hx
  rwa [morphismRestrict_base_coe] at this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientSurjectivity.PreimagesOfSpecializations
