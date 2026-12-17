import LargeCharacteristic.Equivariant.Chain
import LargeCharacteristic.Equivariant.LastStage
import LargeCharacteristic.Principalisation
import LargeCharacteristic.StatementEquivariant

universe u

open CategoryTheory AlgebraicGeometry Topology

namespace LargeCharacteristic.Equivariant

theorem equivariantPrincipalisation_of_stageInvariant {k : Type u} [Field k] {p d : ℕ}
    [Fact p.Prime] [CharP k p] (SI : StageInvariant k d) {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (hX : ResolutionHypotheses d f) (I : X.IdealSheafData)
    (hI : IsNonzeroAtGenericPoints I) :
    ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
      PrincipalisationConclusion I J π U ∧ EquivarianceConclusion f I J π := by
  have : LocallyOfFiniteType f := hX.2.2.1
  let U₀ : X.Opens := ⟨{x | IsRegularLocalRing (X.presheaf.stalk x)} ∩ (I.support : Set X)ᶜ,
    (BlowUp.isOpen_regularLocus p f).inter I.support.isClosed.isOpen_compl⟩
  have hU₀ : ∀ x, x ∈ U₀ ↔ IsRegularLocalRing (X.presheaf.stalk x) ∧ x ∉ I.support :=
    fun x => Iff.rfl
  have hyp : StageHypotheses (U₀ : Set X) I :=
    ⟨fun x hx => hx.1, fun x hx => hx.2, fun x hx y hyx => hyx.mem_open U₀.isOpen hx,
      BlowUp.not_mem_support_of_isNonzeroAtGenericPoints f hX I hI⟩
  obtain ⟨st, hst, hstable⟩ := exists_lastStage_stable f SI hX hyp
  obtain ⟨c, W, π, hπ, hJ, hreg, hsnc, hcart⟩ :=
    exists_blowUp_of_isLast_centre f hX I U₀ hU₀ st hst
  have hfg : ∀ U : X.affineOpens, ((st.J (c • st.lam)).ideal U).FG := fun U => by
    have := BlowUp.isNoetherianRing_of_resolutionHypotheses f hX U
    exact IsNoetherian.noetherian _
  have hle : U₀ ≤ (st.J (c • st.lam)).support.compl := fun x hx => hJ x hx
  refine ⟨st.J (c • st.lam), W, π, U₀, ⟨hπ, fun x hx hxU => hJ x hxU hx,
    BlowUp.isProper_of_isBlowUp hπ hfg, hreg,
    BlowUp.isIso_morphismRestrict_of_le π hle (BlowUp.isIso_restrict_compl_support hπ), hU₀,
    hsnc, hcart⟩, ?_⟩
  exact (equivarianceConclusion_iff_of_isBlowUp hπ).2
    fun φ hφ hf hIφ => hstable φ hφ hf hIφ (c • st.lam)

end LargeCharacteristic.Equivariant

namespace LargeCharacteristic

theorem equivariantPrincipalisationAllFieldsLargeCharacteristic :
    EquivariantPrincipalisationAllFieldsLargeCharacteristic.{u} := by
  intro d
  obtain ⟨p₀, hp₀⟩ := Descent.exists_stageInvariant.{u} d
  refine ⟨p₀, fun p hp hle => ?_⟩
  intro _ k _ _ X f hX I hI
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨SI⟩ := hp₀ p hp hle k
  exact Equivariant.equivariantPrincipalisation_of_stageInvariant SI f hX I hI

end LargeCharacteristic
