import Desingularization.FunctorialResolution.JetTubes.TorusCoaction.LocallyClosedImages
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

noncomputable section

namespace Desingularization.FunctorialResolution.JetTubes.TorusCoaction

open AddMonoidAlgebra Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes.CharacterGradings

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m} {hρ : IsRepresentation S.ρ}
  {h : MvPolynomial (Fin S.L) k} {wh : CharacterLattice S.jetData.rank}
  {hwh : coactionPoly S hρ (MvPolynomial.rename Sum.inl h) = single wh (MvPolynomial.rename Sum.inl h)}

set_option maxHeartbeats 4000000 in
variable (S hρ h hwh) in
theorem mapsToLocallyClosed_torusAction_iff (hLift : S.LocalPointsLift) (h63 : S.FormalFiberInvariance) (hh : h ∈ S.quotientIdealA)
    (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) (hφ : S.IsCoordinateCompatible h φ)
    (hsm : φ.Smooth) (hsurj : Function.Surjective (PrimeSpectrum.comap φ)) {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)}
    (hchar : S.BlowupChartCharacterizesFrameLocus h φ 𝔞 𝔟) (hT : S.chartParameter h ^ S.innerBound ∈ 𝔞)
    (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (y : S.DilatationPolynomialRing h →ₐ[k] Λ) (s : Fin (S.jetData.rank + 2) → Λˣ) :
    MapsToLocallyClosed 𝔞 𝔟 (y : S.DilatationPolynomialRing h →+* Λ) ↔ MapsToLocallyClosed 𝔞 𝔟 (torusAction S hρ h hwh s y : S.DilatationPolynomialRing h →+* Λ) := by
  classical
  have hpow : ∀ {M : Type u} [CommRing M] [Algebra k M] (s : Fin (S.jetData.rank + 2) → Mˣ)
      (y : S.DilatationPolynomialRing h →ₐ[k] M),
      (torusAction S hρ h hwh s y) (S.chartParameter h) ^ S.innerBound = 0 ↔
        y (S.chartParameter h) ^ S.innerBound = 0 := by
    intro M _ _ s y
    rw [torusAction_T, mul_pow]
    exact ((Units.isUnit _).pow _).mul_right_eq_zero
  have hnil : ∀ {M : Type u} [CommRing M] (g : S.DilatationPolynomialRing h →+* M),
      MapsToLocallyClosed 𝔞 𝔟 g → g (S.chartParameter h) ^ S.innerBound = 0 := by
    intro M _ g hg
    rw [← map_pow]
    exact (RingHom.mem_ker).1 (hg.1 hT)
  have hker : ∀ {M M' : Type u} [CommRing M] [CommRing M'] (ι : M →+* M')
      (g : S.DilatationPolynomialRing h →+* M), Function.Injective ι →
      (𝔞 ≤ RingHom.ker (ι.comp g) ↔ 𝔞 ≤ RingHom.ker g) := by
    intro M M' _ _ ι g hι
    simp only [SetLike.le_def, RingHom.mem_ker, RingHom.comp_apply, map_eq_zero_iff ι hι]
  have hfield : ∀ (F : Type u) [Field F] [Algebra k F] (y : S.DilatationPolynomialRing h →ₐ[k] F)
      (s : Fin (S.jetData.rank + 2) → Fˣ),
      MapsToLocallyClosed 𝔞 𝔟 (y : S.DilatationPolynomialRing h →+* F) ↔
        MapsToLocallyClosed 𝔞 𝔟 (torusAction S hρ h hwh s y : S.DilatationPolynomialRing h →+* F) := by
    intro F _ _ y s
    by_cases hy : y (S.chartParameter h) ^ S.innerBound = 0
    · obtain ⟨Λ'', _, _, _, ι, hι, hiff⟩ :=
        exists_extension_mapsToLocallyClosed_torusAction_iff S hρ h hwh hLift h63 hh φ hφ hsm hsurj hchar
          F y s hy
      have desc : ∀ g : S.DilatationPolynomialRing h →+* F,
          MapsToLocallyClosed 𝔞 𝔟 ((ι : F →+* Λ'').comp g) ↔ MapsToLocallyClosed 𝔞 𝔟 g := by
        intro g
        unfold MapsToLocallyClosed
        rw [hker (ι : F →+* Λ'') g hι, ← Ideal.map_map]
        refine and_congr_right fun _ => ⟨fun H => ?_, fun H => by rw [H, Ideal.map_top]⟩
        rcases Ideal.eq_bot_or_top (Ideal.map g 𝔟) with h0 | h0
        · rw [h0, Ideal.map_bot] at H
          exact absurd H bot_ne_top
        · exact h0
      rw [← desc (y : S.DilatationPolynomialRing h →+* F),
        ← desc (torusAction S hρ h hwh s y : S.DilatationPolynomialRing h →+* F)]
      exact hiff
    · exact ⟨fun H => absurd (hnil _ H) hy, fun H => absurd ((hpow s y).1 (hnil _ H)) hy⟩
  have hres : ∀ g : S.DilatationPolynomialRing h →+* Λ,
      Ideal.map ((IsLocalRing.residue Λ).comp g) 𝔟 = ⊤ → Ideal.map g 𝔟 = ⊤ := by
    intro g hg
    by_contra hne
    have hle : Ideal.map (IsLocalRing.residue Λ) (Ideal.map g 𝔟) ≤ ⊥ :=
      Ideal.map_le_iff_le_comap.2 (by
        rw [← RingHom.ker_eq_comap_bot, IsLocalRing.ker_residue]
        exact IsLocalRing.le_maximalIdeal hne)
    rw [Ideal.map_map, hg] at hle
    exact top_ne_bot (le_bot_iff.1 hle)
  let π : Λ →ₐ[k] IsLocalRing.ResidueField Λ := IsScalarTower.toAlgHom k Λ (IsLocalRing.ResidueField Λ)
  have hπ : (π : Λ →+* IsLocalRing.ResidueField Λ) = IsLocalRing.residue Λ := rfl
  let s' : Fin (S.jetData.rank + 2) → (IsLocalRing.ResidueField Λ)ˣ :=
    fun a => Units.map (π : Λ →* IsLocalRing.ResidueField Λ) (s a)
  have e : (torusAction S hρ h hwh s' (π.comp y) : S.DilatationPolynomialRing h →+* _) =
      (π : Λ →+* IsLocalRing.ResidueField Λ).comp (torusAction S hρ h hwh s y) :=
    RingHom.ext fun f => (map_torusAction S hρ h hwh π s y f).symm
  constructor
  · intro H
    obtain ⟨Λ'', _, _, _, ι, hι, hiff⟩ :=
      exists_extension_mapsToLocallyClosed_torusAction_iff S hρ h hwh hLift h63 hh φ hφ hsm hsurj hchar
        Λ y s (hnil _ H)
    refine ⟨(hker (ι : Λ →+* Λ'') _ hι).1 (hiff.1 (H.comp _)).1, hres _ ?_⟩
    have H' := (hfield _ (π.comp y) s').1 (H.comp (π : Λ →+* IsLocalRing.ResidueField Λ))
    rw [e, hπ] at H'
    exact H'.2
  · intro H
    obtain ⟨Λ'', _, _, _, ι, hι, hiff⟩ :=
      exists_extension_mapsToLocallyClosed_torusAction_iff S hρ h hwh hLift h63 hh φ hφ hsm hsurj hchar
        Λ y s ((hpow s y).1 (hnil _ H))
    refine ⟨(hker (ι : Λ →+* Λ'') _ hι).1 (hiff.2 (H.comp _)).1, hres _ ?_⟩
    have H' := H.comp (π : Λ →+* IsLocalRing.ResidueField Λ)
    rw [← e] at H'
    have H'' := (hfield _ (π.comp y) s').2 H'
    exact H''.2

end Desingularization.FunctorialResolution.JetTubes.TorusCoaction
