import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupPrincipalChartCover
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalLift
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.BlowupCompIsBlowup

open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup

theorem germ_mem_nonZeroDivisors {X : Scheme.{u}} (V : X.affineOpens) {e : Γ(X, V.1)}
    (he : e ∈ nonZeroDivisors Γ(X, V.1)) (y : X) (hy : y ∈ V.1) :
    X.presheaf.germ V.1 y hy e ∈ nonZeroDivisors (X.presheaf.stalk y) := by
  have hloc := V.2.isLocalization_stalk ⟨y, hy⟩
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨y, hy⟩ : V.1)
  show algebraMap Γ(X, V.1) (X.presheaf.stalk y) e ∈ _
  exact IsLocalization.map_nonZeroDivisors_le (V.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl _ ⟨e, he, rfl⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem isIso_stalkMap_of_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) [IsIso (f ∣_ U)]
    (x : X) (hx : x ∈ f ⁻¹ᵁ U) : IsIso (f.stalkMap x) := by
  have h1 : IsIso ((f ∣_ U).stalkMap (⟨x, hx⟩ : (f ⁻¹ᵁ U : X.Opens))) := inferInstance
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (morphismRestrictStalkMap f U ⟨x, hx⟩)).1 h1

theorem isLocallyGeneratedByNonZeroDivisor_comap_of_isBlowupAlongIdealSheaf {Y Y' : Scheme.{u}} {π : Y' ⟶ Y} {J : Y.IdealSheafData}
    (hπ : Desingularization.Blowup.IsBlowupAlongIdealSheaf π J) {E : Y.IdealSheafData} (hE : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor E) :
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (E.comap π) := by
  intro x
  obtain ⟨V, e, hxV, he, hEV⟩ := hE (π x)
  obtain ⟨U₀, t₀, hxU₀, ht₀, hJU₀⟩ := hπ.1 x
  obtain ⟨r, hrV, hxr⟩ := U₀.2.exists_basicOpen_le (V := π ⁻¹ᵁ V.1) ⟨x, hxV⟩ hxU₀
  let U : Y'.affineOpens := Y'.affineBasicOpen r
  obtain ⟨t, ht, hJU⟩ := exists_ideal_eq_span_of_basicOpen (J.comap π) U₀ ht₀ hJU₀ r U rfl
  have hUV : U.1 ≤ π ⁻¹ᵁ V.1 := hrV
  have hiso : IsIso (π ∣_ J.support.compl) := Desingularization.Blowup.blowupIsIsoOffCenter _ _ π J hπ
  refine ⟨U, π.appLE V.1 U.1 hUV e, hxr, ?_, ?_⟩
  · rw [mem_nonZeroDivisors_iff_right]
    intro g hg
    have inst := U.2.isLocalization_basicOpen t
    have hg0 : algebraMap Γ(Y', U.1) Γ(Y', Y'.basicOpen t) g = 0 := by
      refine eq_zero_of_germ_eq_zero _ _ (fun y hy => ?_)
      have hyU : y ∈ U.1 := Y'.basicOpen_le t hy
      show Y'.presheaf.germ _ y hy (Y'.presheaf.map (homOfLE (Y'.basicOpen_le t)).op g) = 0
      rw [TopCat.Presheaf.germ_res_apply]
      have hmul := congrArg (Y'.presheaf.germ U.1 y hyU) hg
      rw [map_mul, map_zero, germ_appLE] at hmul
      have hys : y ∉ (J.comap π).support := by
        rw [Scheme.IdealSheafData.mem_support_iff_of_mem hyU, hJU]
        simp only [Scheme.mem_zeroLocus_iff, not_forall, not_not]
        exact ⟨t, Ideal.subset_span rfl, hy⟩
      have hy' : y ∈ π ⁻¹ᵁ J.support.compl := by
        rw [Scheme.IdealSheafData.support_comap] at hys
        exact hys
      have hst : IsIso (π.stalkMap y) := isIso_stalkMap_of_restrict π J.support.compl y hy'
      have hnzd := Desingularization.Blowup.map_mem_nonZeroDivisors_of_iso (asIso (π.stalkMap y))
        (germ_mem_nonZeroDivisors V he (π y) (hUV hyU))
      exact mem_nonZeroDivisors_iff_right.mp hnzd _ hmul
    obtain ⟨⟨m, hm⟩, hmg⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers t) _ g).1 hg0
    obtain ⟨k, rfl⟩ := hm
    exact mem_nonZeroDivisors_iff_right.mp (pow_mem ht k) g (by rw [mul_comm]; exact hmg)
  · rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE E π V U hUV, hEV, Ideal.map_span,
      Set.image_singleton]

theorem comap_mul_kernelOfPowMul {X X₁ : Scheme.{u}} (π₁ : X₁ ⟶ X) (J₁ : X.IdealSheafData) (J₂ : X₁.IdealSheafData) (d : ℕ)
    (hd : (kernelOfPowMul π₁ J₁ J₂ d).comap π₁ = (J₁.comap π₁) ^ d * J₂) :
    (J₁ * kernelOfPowMul π₁ J₁ J₂ d).comap π₁ = J₁.comap π₁ * ((J₁.comap π₁) ^ d * J₂) := by
  rw [Scheme.IdealSheafData.comap_mul, hd]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.BlowupCompIsBlowup

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.BlowupCompIsBlowup

theorem blowupCompIsBlowup : BlowupCompIsBlowup.{u} := by
  intro X X₁ X₂ _ π₁ π₂ J₁ J₂ h₁ h₂
  have hP : IsProper π₁ := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf h₁
  obtain ⟨d₀, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover.eventually_comap_kernelOfPowMul_eq_pow_mul π₁ J₁ J₂ h₁
  have hd' := hd (d₀ + 1) (by omega)
  set d := d₀ + 1 with hdd
  have hL2 : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((J₁.comap π₁).comap π₂) := isLocallyGeneratedByNonZeroDivisor_comap_of_isBlowupAlongIdealSheaf h₂ h₁.1
  refine ⟨J₁ * kernelOfPowMul π₁ J₁ J₂ d, ⟨?_, ?_⟩, ?_⟩
  · rw [Scheme.IdealSheafData.comap_comp, comap_mul_kernelOfPowMul π₁ J₁ J₂ d hd', Scheme.IdealSheafData.comap_mul,
      Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow]
    exact isLocallyPrincipalNonZeroDivisor_mul hL2 (isLocallyPrincipalNonZeroDivisor_mul (isLocallyPrincipalNonZeroDivisor_pow hL2 d) h₂.1)
  · intro W g hg
    rw [Scheme.IdealSheafData.comap_mul] at hg
    have hJ1 : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (J₁.comap g) :=
      Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_right_of_mul (I := (kernelOfPowMul π₁ J₁ J₂ d).comap g) (by rw [mul_comm]; exact hg)
    have hK : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((kernelOfPowMul π₁ J₁ J₂ d).comap g) :=
      Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_right_of_mul hg
    obtain ⟨g₁, hg₁, hu₁⟩ := h₁.2 W g hJ1
    have hKg : (kernelOfPowMul π₁ J₁ J₂ d).comap g = ((J₁.comap π₁) ^ d * J₂).comap g₁ := by
      rw [← hg₁, Scheme.IdealSheafData.comap_comp, hd']
    rw [hKg, Scheme.IdealSheafData.comap_mul] at hK
    have hJ2 : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (J₂.comap g₁) := Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_right_of_mul hK
    obtain ⟨h, hh, hu⟩ := h₂.2 W g₁ hJ2
    refine ⟨h, show h ≫ π₂ ≫ π₁ = g by rw [← Category.assoc, hh, hg₁], fun h' hh' => hu h' (hu₁ _ ?_)⟩
    show (h' ≫ π₂) ≫ π₁ = g
    rw [Category.assoc]
    exact hh'
  · intro x hx
    rw [Scheme.IdealSheafData.support_mul] at hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · have hK : ((kernelOfPowMul π₁ J₁ J₂ d).support : Set X) =
          closure (π₁.base '' ((((J₁.comap π₁) ^ d * J₂).support : Set X₁))) := by
        show ((((J₁.comap π₁) ^ d * J₂).map π₁).support : Set X) = _
        rw [Scheme.IdealSheafData.support_map, TopologicalSpace.Closeds.coe_closure]
      have hx' : x ∈ closure (π₁.base '' ((((J₁.comap π₁) ^ d * J₂).support : Set X₁))) := hK ▸ hx
      have hcl : IsClosed ((J₁.support : Set X) ∪ π₁.base '' (J₂.support : Set X₁)) :=
        J₁.support.isClosed.union (π₁.isClosedMap _ J₂.support.isClosed)
      refine closure_minimal ?_ hcl hx'
      rintro _ ⟨w, hw, rfl⟩
      rw [Scheme.IdealSheafData.support_mul] at hw
      rcases hw with hw | hw
      · left
        rw [hdd, Scheme.IdealSheafData.support_pow_succ, Scheme.IdealSheafData.support_comap] at hw
        exact hw
      · exact Or.inr ⟨w, hw, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
