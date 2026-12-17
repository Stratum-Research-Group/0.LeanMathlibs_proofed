import LargeCharacteristic.Mixed.LogStage.Exists
import LargeCharacteristic.Mixed.LogStage.FirstStage
import LargeCharacteristic.Mixed.LogStage.PhaseOne
import LargeCharacteristic.Mixed.LogStage.PhaseOneEnd
import LargeCharacteristic.Mixed.PhaseTwo
import LargeCharacteristic.Mixed.IdealSheafFacts
import LargeCharacteristic.Excellent.RegularLocus
import LargeCharacteristic.Excellent.LocalOnSpec
import LargeCharacteristic.Excellent.BlowUpLastStage
import LargeCharacteristic.BlowUp.Properties

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Topology

namespace LargeCharacteristic.Mixed

theorem principalisationMixedDimAtMost_of_logStageInvariant {p₀ d : ℕ}
    (LI : LogStageInvariant.{u} p₀ d) : PrincipalisationMixedDimAtMost.{u} p₀ d := by
  intro X hX hres I hI
  let U : X.Opens := ⟨{x | IsRegularLocalRing (X.presheaf.stalk x)} ∩ (I.support : Set X)ᶜ,
    (Excellent.isOpen_regularLocus_of_isExcellentScheme hX.2.2.1).inter
      I.support.isClosed.isOpen_compl⟩
  have hU : ∀ x, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x) ∧ x ∉ I.support :=
    fun x => Iff.rfl
  let K : X.IdealSheafData := goodSetBad U
  have hKs : ∀ x, x ∈ K.support ↔ x ∉ U := fun x => by
    rw [← SetLike.mem_coe, goodSetBad_support]
    exact Iff.rfl
  have hI' : IsNonzeroAtGenericPoints (I * K) :=
    idealSheafFacts_isNonzeroAtGenericPoints_mul I K hI fun η hη => by
      rw [hKs, not_not]
      exact (hU η).2 (idealSheafFacts_generic_regular_not_mem hX I hI η hη)
  have hU' : ∀ x, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x) ∧ x ∉ (I * K).support :=
    fun x => by
      rw [idealSheafFacts_mem_support_mul, hKs]
      constructor
      · intro hx
        exact ⟨((hU x).1 hx).1, fun h => h.elim ((hU x).1 hx).2 fun h' => h' hx⟩
      · rintro ⟨-, h⟩
        by_contra hx
        exact h (Or.inr hx)
  obtain ⟨J₁, X₁, π₁, m, H, hπ₁, hJ₁, hX₁, hres₁, hcart₁, hgood0, hgoodU, hgen⟩ :=
    genericFibre_exists_firstBlowUp hX hres (I * K) hI' U hU'
  have hU₀reg : ∀ x ∈ π₁ ⁻¹ᵁ U, IsRegularLocalRing (X₁.presheaf.stalk x) :=
    fun x hx => (hgoodU x hx).1
  let U₁ : X₁.Opens := ⟨{x | boundaryGoodAt (π₁ ⁻¹ᵁ U) H x}, goodSet_isOpen hX₁ (π₁ ⁻¹ᵁ U) H⟩
  have hU₁ : ∀ x, x ∈ U₁ ↔ boundaryGoodAt (π₁ ⁻¹ᵁ U) H x := fun x => Iff.rfl
  have hD : LogFirstStageData p₀ d X₁ (π₁ ⁻¹ᵁ U) H U₁ :=
    { excellent := hX₁
      residueChar := hres₁
      good_iff := hU₁
      le := fun x hx => hgoodU x hx
      generic := hgen
      natCast_mem := fun x hx =>
        goodSet_natCast_mem hX₁ hres₁ (π₁ ⁻¹ᵁ U) H U₁ hU₁ (fun y hy => hgood0 y hy) x hx }
  obtain ⟨st, vert, hst⟩ := logFirstStage_exists hD
  obtain ⟨st', vert', hst', hmu⟩ :=
    logPhaseOne_reaches_end LI hX₁ hres₁ (π₁ ⁻¹ᵁ U) hU₀reg st vert hst
  have h2 := logPhaseOne_end_isLogPhaseTwo LI hX₁ hres₁ (π₁ ⁻¹ᵁ U) hU₀reg st' vert' hst' hmu
  have hKbs : ∀ x, x ∈ (inverseImageIdeal (I * K) π₁).support ↔ x ∉ π₁ ⁻¹ᵁ U := fun x => by
    rw [phaseTwo_mem_support_inverseImageIdeal, idealSheafFacts_mem_support_mul, hKs]
    constructor
    · rintro (h | h) hx
      · exact ((hU _).1 hx).2 h
      · exact h hx
    · intro h
      exact Or.inr h
  have hph2 := logPhaseTwo_isPhaseTwo hX₁ (π₁ ⁻¹ᵁ U) _ hcart₁ hKbs st' h2
  have hhyp : StageHypotheses ((π₁ ⁻¹ᵁ U : X₁.Opens) : Set X₁) (inverseImageIdeal (I * K) π₁) :=
    ⟨hU₀reg, fun x hx h => (hKbs x).1 h hx, fun x hx y hyx => hyx.mem_open (π₁ ⁻¹ᵁ U).isOpen hx,
      fun x hx h => (hKbs x).1 h (hgen x hx)⟩
  obtain ⟨st'', hlast⟩ := phaseTwo_reaches_last_excellent hX₁ hhyp st' hph2
  have hU₀iff : ∀ x, x ∈ π₁ ⁻¹ᵁ U ↔ IsRegularLocalRing (X₁.presheaf.stalk x) ∧
      x ∉ (inverseImageIdeal (I * K) π₁).support := fun x =>
    ⟨fun hx => ⟨hU₀reg x hx, fun h => (hKbs x).1 h hx⟩, fun ⟨_, h⟩ => by
      by_contra hx
      exact h ((hKbs x).2 hx)⟩
  obtain ⟨J₂, W, π₂, hπ₂, hJ₂, hreg, hsnc, hcart₂⟩ :=
    Excellent.exists_blowUp_of_isLast_excellent hX₁ _ (π₁ ⁻¹ᵁ U) hU₀iff st'' hlast
  have hfg₁ : ∀ V : X.affineOpens, (J₁.ideal V).FG := fun V => by
    have := Excellent.isNoetherianRing_affineOpen_of_excellent hX.2.2.1 V
    exact IsNoetherian.noetherian _
  have hfg₂ : ∀ V : X₁.affineOpens, (J₂.ideal V).FG := fun V => by
    have := Excellent.isNoetherianRing_affineOpen_of_excellent hX₁.2.2.1 V
    exact IsNoetherian.noetherian _
  have hp₁ : IsProper π₁ := BlowUp.isProper_of_isBlowUp hπ₁ hfg₁
  have hp₂ : IsProper π₂ := BlowUp.isProper_of_isBlowUp hπ₂ hfg₂
  have hle₁ : U ≤ J₁.support.compl := fun x hx hxJ => hJ₁ hxJ hx
  have hiso₁ : IsIso (π₁ ∣_ U) :=
    BlowUp.isIso_morphismRestrict_of_le π₁ hle₁ (BlowUp.isIso_restrict_compl_support hπ₁)
  have hle₂ : π₁ ⁻¹ᵁ U ≤ J₂.support.compl := fun x hx => hJ₂ x hx
  have hiso₂ : IsIso (π₂ ∣_ (π₁ ⁻¹ᵁ U)) :=
    BlowUp.isIso_morphismRestrict_of_le π₂ hle₂ (BlowUp.isIso_restrict_compl_support hπ₂)
  have hiso : IsIso ((π₂ ≫ π₁) ∣_ U) := by
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' hiso₂ hiso₁
  have hcart : IsEffectiveCartier (inverseImageIdeal I (π₂ ≫ π₁)) := by
    have h1 : IsEffectiveCartier (inverseImageIdeal (I * K) (π₂ ≫ π₁)) := by
      rw [phaseTwo_inverseImageIdeal_comp]
      exact hcart₂
    rw [idealSheafFacts_inverseImageIdeal_mul] at h1
    exact idealSheafFacts_isEffectiveCartier_of_mul _ _ h1
  refine ⟨W, π₂ ≫ π₁, U,
    ⟨J₁, X₁, π₁, J₂, π₂, hπ₁, hJ₁, hπ₂, fun x hxJ hxU => hJ₂ x hxU hxJ, rfl⟩,
    inferInstance, hreg, hiso, hU, fun w => hsnc w, hcart⟩

theorem principalisationMixedCharacteristic : PrincipalisationMixedCharacteristic.{u} := by
  intro d
  obtain ⟨p₀, ⟨LI⟩⟩ := exists_logStageInvariant.{u} d
  exact ⟨p₀, principalisationMixedDimAtMost_of_logStageInvariant LI⟩

theorem resolutionMixedCharacteristic : ResolutionMixedCharacteristic.{u} :=
  resolutionMixedCharacteristic_of_principalisation principalisationMixedCharacteristic

end LargeCharacteristic.Mixed

end
