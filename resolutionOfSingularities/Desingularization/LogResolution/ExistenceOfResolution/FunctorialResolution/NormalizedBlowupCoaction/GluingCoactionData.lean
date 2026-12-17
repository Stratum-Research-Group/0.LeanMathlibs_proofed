import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.CoactionOnStandardOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.RefiningCoactionData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.StandardWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.UniquenessOfCoaction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.GluingCoactionData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {X0 : Scheme.{u}} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {Nu : Scheme.{u}} {F : Nu ⟶ Er.EE}
  {q : Er.EE ⟶ X0} (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.LocalCoactionHypotheses Er F q)
include hL

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionDatum_basicOpen_mem : ∀ U ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionDatum Er F q).charts, ∀ (l : ℤ) (f : Γ(Nu, U.1)),
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionDatum Er F q).coaction U f = AddMonoidAlgebra.single l f → Nu.affineBasicOpen f ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionDatum Er F q).charts := by
  intro V hV l f hf
  have hVg := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_hasStandardWeights_of_mem_standardOpens hL V hV
  obtain ⟨U, s, m, hs, hVs⟩ := hV
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOn Er F q V f = _ at hf
  obtain ⟨V, hVa⟩ := V
  simp only at hVs hVg hf f ⊢
  subst hVs
  have hW := (hL.affine U).2
  have := hW.isLocalization_basicOpen s
  have hle : Nu.basicOpen s ≤ F ⁻¹ᵁ (q ⁻¹ᵁ U.1) := Nu.basicOpen_le s
  have hGV := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOn_hasStandardWeights hL ⟨Nu.basicOpen s, hVa⟩ hVg U hle
  have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coaction_restrict_eq hL hW hle le_rfl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnPreimage Er F q U) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnPreimage_hasStandardWeights hL U) hGV
  have eA : ∀ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOn Er F q ⟨Nu.basicOpen s, hVa⟩ (algebraMap _ Γ(Nu, Nu.basicOpen s) x) =
      AddMonoidAlgebra.mapRingHom ℤ (algebraMap _ Γ(Nu, Nu.basicOpen s)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnPreimage Er F q U x) := fun x =>
    congrArg (fun φ : Γ(Nu, F ⁻¹ᵁ (q ⁻¹ᵁ U.1)) →+* LaurentPolynomial Γ(Nu, Nu.basicOpen s) => φ x) e
  obtain ⟨⟨b0, ⟨_, k, rfl⟩⟩, hb0⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) f
  simp only at hb0
  have hfb : f * algebraMap _ Γ(Nu, Nu.basicOpen s) s ^ k = algebraMap _ Γ(Nu, Nu.basicOpen s) b0 := by
    rw [← hb0, ← map_pow]
    exact IsLocalization.mk'_spec _ _ _
  have hsA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOn Er F q ⟨Nu.basicOpen s, hVa⟩ (algebraMap _ Γ(Nu, Nu.basicOpen s) s) =
      AddMonoidAlgebra.single m (algebraMap _ Γ(Nu, Nu.basicOpen s) s) := by
    rw [eA, hs, AddMonoidAlgebra.mapRingHom_single]
  set L : ℤ := l + (k : ℤ) * m with hL'
  have hbA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOn Er F q ⟨Nu.basicOpen s, hVa⟩ (algebraMap _ Γ(Nu, Nu.basicOpen s) b0) =
      AddMonoidAlgebra.single L (algebraMap _ Γ(Nu, Nu.basicOpen s) b0) := by
    rw [← hfb, map_mul, map_pow, hf, hsA, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single,
      nsmul_eq_mul]
  set c := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnPreimage Er F q U b0).coeff L with hc
  have hcw : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnPreimage Er F q U c = AddMonoidAlgebra.single L c :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coaction_coassoc hL hW le_rfl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnPreimage Er F q U) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnPreimage_hasStandardWeights hL U) b0 L
  have hcA : algebraMap _ Γ(Nu, Nu.basicOpen s) c = algebraMap _ Γ(Nu, Nu.basicOpen s) b0 := by
    have := congrArg (fun y : LaurentPolynomial Γ(Nu, Nu.basicOpen s) => y.coeff L) ((eA b0).symm.trans hbA)
    simp only [AddMonoidAlgebra.coeff_mapRingHom] at this
    rw [this, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite, if_pos rfl]
  refine ⟨U, s * c, m + L, ?_, ?_⟩
  · rw [map_mul, hs, hcw, AddMonoidAlgebra.single_mul_single]
  · show Nu.basicOpen f = Nu.basicOpen (s * c)
    have h1 : Nu.basicOpen (algebraMap _ Γ(Nu, Nu.basicOpen s) b0) = Nu.basicOpen f := by
      rw [← hfb, Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _
        ((IsLocalization.Away.algebraMap_isUnit s).pow k)]
      exact inf_eq_left.mpr (Nu.basicOpen_le f)
    have h2 : Nu.basicOpen (algebraMap _ Γ(Nu, Nu.basicOpen s) c) = Nu.basicOpen s ⊓ Nu.basicOpen c :=
      Scheme.basicOpen_res _ _ _
    rw [← h1, ← hcA, h2, Scheme.basicOpen_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionDatum_ok : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionDatum Er F q).IsAdmissible := by
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionDatum_cover hL, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionDatum_refine hL, ?_, ?_, ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionDatum_basicOpen_mem hL⟩
  · intro V hV f
    obtain ⟨U, hh, ρ, hG⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_hasStandardWeights_of_mem_standardOpens hL V hV
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coaction_counit hL V.2 hh _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOn_hasStandardWeights hL V ⟨U, hh, ρ, hG⟩ U hh) f
  · intro V hV f l
    obtain ⟨U, hh, ρ, hG⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_hasStandardWeights_of_mem_standardOpens hL V hV
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coaction_coassoc hL V.2 hh _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOn_hasStandardWeights hL V ⟨U, hh, ρ, hG⟩ U hh) f l
  · intro V hV V' hV' h f l
    obtain ⟨U, hh, ρ, hG⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_hasStandardWeights_of_mem_standardOpens hL V hV
    have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coaction_restrict_eq hL V.2 h hh (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOn Er F q V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOn Er F q V') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOn_hasStandardWeights hL V ⟨U, hh, ρ, hG⟩ U hh)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOn_hasStandardWeights hL V' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_hasStandardWeights_of_mem_standardOpens hL V' hV') U (h.trans hh))
    have := congrArg (fun φ : Γ(Nu, V.1) →+* LaurentPolynomial Γ(Nu, V'.1) => (φ f).coeff l) e
    simp only [RingHom.coe_comp, Function.comp_apply, AddMonoidAlgebra.coeff_mapRingHom] at this
    exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionDatum_isUp : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionDatum Er F q).IsWeightedOver Er q F := by
  refine ⟨fun y => ?_, fun U U' hU' h => ?_⟩
  · obtain ⟨U, hy⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_affine_preimage_mem hL y
    exact ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.preimage_mem_standardOpens hL U, U, (hL.affine U).1, hy, le_rfl⟩
  · have hG := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOn_hasStandardWeights hL U' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_hasStandardWeights_of_mem_standardOpens hL U' hU') U h
    exact ⟨fun g => hG.1 g, hG.2.1, hG.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_coactionDatum_of_local : ∃ c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Nu, c.IsAdmissible ∧ c.IsWeightedOver Er q F := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionDatum Er F q, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionDatum_ok hL, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionDatum_isUp hL⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.GluingCoactionData
