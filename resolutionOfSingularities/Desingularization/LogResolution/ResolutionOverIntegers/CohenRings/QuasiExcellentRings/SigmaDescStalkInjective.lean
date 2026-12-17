import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteLocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.StalkSpecializesInjective
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ConductorBlowupOfNormalization

theorem stalkMap_sigmaDesc_injective {ι : Type u} {Y : Scheme.{u}} {X : ι → Scheme.{u}} [∀ i, IsIntegral (X i)]
    (ν : ∀ i, X i ⟶ Y) (V : Y.Opens) (hVpd : Dense (SetLike.coe (Sigma.desc ν ⁻¹ᵁ V)))
    (hVi : IsIso ((Sigma.desc ν) ∣_ V)) (U : Y.affineOpens) (x : ↑(∐ X : Scheme.{u})) (hx : (Sigma.desc ν).base x ∈ U.1)
    [IsDomain (Y.presheaf.stalk ((Sigma.desc ν).base x))] :
    Function.Injective ((Sigma.desc ν).stalkMap x).hom := by
  obtain ⟨⟨j, x'⟩, hxe⟩ := (sigmaMk X).surjective x
  rw [sigmaMk_mk] at hxe
  let ξ := (Sigma.ι X j).base (genericPoint (X j))
  have hspec : ξ ⤳ x := by
    rw [← hxe]
    exact ((genericPoint_spec (X j)).specializes (Set.mem_univ x')).map
      (Sigma.ι X j).base.hom.continuous
  have hξV : ξ ∈ Sigma.desc ν ⁻¹ᵁ V := by
    have hopen : IsOpen ((Sigma.ι X j).base ⁻¹' (SetLike.coe (Sigma.desc ν ⁻¹ᵁ V))) :=
      (Sigma.desc ν ⁻¹ᵁ V).isOpen.preimage (Sigma.ι X j).base.hom.continuous
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hVpd.inter_open_nonempty _
      (Sigma.ι X j).isOpenEmbedding.isOpen_range ⟨_, x', rfl⟩
    exact ((genericPoint_spec (X j)).mem_open_set_iff hopen).2 ⟨w, trivial, hw⟩
  have hiso : IsIso ((Sigma.desc ν).stalkMap ξ) :=
    BlowupCompIsBlowup.isIso_stalkMap_of_restrict (Sigma.desc ν) V ξ hξV
  rw [injective_iff_map_eq_zero]
  intro α hα
  have h1 := (Sigma.desc ν).stalkSpecializes_stalkMap_apply ξ x hspec α
  rw [hα, map_zero] at h1
  have h2 := (ConcreteCategory.bijective_of_isIso ((Sigma.desc ν).stalkMap ξ)).1 (h1.trans (map_zero _).symm)
  exact stalkSpecializes_injective_of_isDomain U hx _ (h2.trans (map_zero _).symm)

theorem exists_not_mem_primeIdealOf_mul_eq_zero {Y N : Scheme.{u}} (q : N ⟶ Y) [UniversallyClosed q] [IsAffineHom q] (U : Y.affineOpens)
    (y : Y) (hy : y ∈ U.1) (c : Γ(N, q ⁻¹ᵁ U.1))
    (H : ∀ (x : N) (hx : x ∈ q ⁻¹ᵁ U.1), q.base x = y → N.presheaf.germ _ x hx c = 0) :
    ∃ v ∉ (U.2.primeIdealOf ⟨y, hy⟩).asIdeal, (q.app U.1).hom v * c = 0 := by
  let O : Set N := {x | ∃ hx : x ∈ q ⁻¹ᵁ U.1, N.presheaf.germ _ x hx c = 0}
  have hO : IsOpen O := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨hx, h0⟩
    obtain ⟨W, hxW, iU, iV, e⟩ := TopCat.Presheaf.germ_eq N.presheaf x hx hx c 0
      (h0.trans (map_zero _).symm)
    refine ⟨W, fun w hw => ⟨iU.le hw, ?_⟩, W.isOpen, hxW⟩
    rw [← TopCat.Presheaf.germ_res_apply N.presheaf iU w hw c, e, map_zero, map_zero]
  let C : Set Y := q.base '' Oᶜ
  have hC : IsClosed C := q.isClosedMap _ hO.isClosed_compl
  have hyC : y ∉ C := by
    rintro ⟨x, hxO, hxy⟩
    have hx : x ∈ q ⁻¹ᵁ U.1 := by show q.base x ∈ U.1; rw [hxy]; exact hy
    exact hxO ⟨hx, H x hx hxy⟩
  obtain ⟨v, hvW, hyv⟩ := U.2.exists_basicOpen_le (V := ⟨Cᶜ, hC.isOpen_compl⟩) ⟨y, hyC⟩ hy
  have jU : q ⁻¹ᵁ Y.basicOpen v ≤ q ⁻¹ᵁ U.1 := fun _ h => Y.basicOpen_le v h
  have hres : N.presheaf.map (homOfLE jU).op c = 0 := by
    apply TopCat.Presheaf.section_ext N.sheaf
    intro x hx
    show N.presheaf.germ _ x hx (N.presheaf.map (homOfLE jU).op c) = N.presheaf.germ _ x hx 0
    rw [TopCat.Presheaf.germ_res_apply, map_zero]
    have hxO : x ∈ O := by
      by_contra h
      exact hvW hx ⟨x, h, rfl⟩
    obtain ⟨_, h0⟩ := hxO
    exact h0
  let _ := (N.presheaf.map (homOfLE jU).op).hom.toAlgebra
  have hloc : IsLocalization.Away ((q.app U.1).hom v) Γ(N, q ⁻¹ᵁ Y.basicOpen v) :=
    (U.2.preimage q).isLocalization_of_eq_basicOpen _ (homOfLE jU) (Scheme.preimage_basicOpen q v)
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers ((q.app U.1).hom v)) Γ(N, q ⁻¹ᵁ Y.basicOpen v) c).1 hres
  refine ⟨v ^ k, fun h => (mem_basicOpen_iff_not_mem_primeIdealOf U y hy v).1 hyv
    (Ideal.IsPrime.mem_of_pow_mem inferInstance k h), ?_⟩
  rw [map_pow]
  exact hk

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ConductorBlowupOfNormalization
