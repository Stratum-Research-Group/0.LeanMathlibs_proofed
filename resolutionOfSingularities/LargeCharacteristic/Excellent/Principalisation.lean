import LargeCharacteristic.Excellent.StageChain
import LargeCharacteristic.Excellent.RegularLocus
import LargeCharacteristic.Excellent.BlowUpLastStage
import LargeCharacteristic.BlowUp.Properties

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Topology

namespace LargeCharacteristic

namespace Excellent

theorem principalisation_of_excStageInvariant {k : Type u} [Field k] {d : ℕ}
    (SI : ExcStageInvariant k d) (hstab : ExcellentFiniteTypeStable k) {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (hX : ExcellentHypotheses d X) (I : X.IdealSheafData)
    (hI : IsNonzeroAtGenericPoints I) :
    ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
      PrincipalisationConclusion I J π U := by
  let U₀ : X.Opens := ⟨{x | IsRegularLocalRing (X.presheaf.stalk x)} ∩ (I.support : Set X)ᶜ,
    (isOpen_regularLocus_of_isExcellentScheme hX.2.2.1).inter I.support.isClosed.isOpen_compl⟩
  have hU₀ : ∀ x, x ∈ U₀ ↔ IsRegularLocalRing (X.presheaf.stalk x) ∧ x ∉ I.support :=
    fun x => Iff.rfl
  have hyp : StageHypotheses (U₀ : Set X) I :=
    ⟨fun x hx => hx.1, fun x hx => hx.2, fun x hx y hyx => hyx.mem_open U₀.isOpen hx,
      excellent_not_mem_support_of_isNonzeroAtGenericPoints hX I hI⟩
  obtain ⟨st, hst⟩ := exists_lastStage_excellent SI hstab f hX (U₀ : Set X) I hyp
  obtain ⟨J, W, π, hπ, hJ, hreg, hsnc, hcart⟩ :=
    exists_blowUp_of_isLast_excellent hX I U₀ hU₀ st hst
  have hfg : ∀ U : X.affineOpens, (J.ideal U).FG := fun U => by
    have := isNoetherianRing_affineOpen_of_excellent hX.2.2.1 U
    exact IsNoetherian.noetherian _
  have hle : U₀ ≤ J.support.compl := fun x hx => hJ x hx
  exact ⟨J, W, π, U₀, hπ, fun x hx hxU => hJ x hxU hx, BlowUp.isProper_of_isBlowUp hπ hfg, hreg,
    BlowUp.isIso_morphismRestrict_of_le π hle (BlowUp.isIso_restrict_compl_support hπ), hU₀,
    hsnc, hcart⟩

end Excellent

end LargeCharacteristic

end
