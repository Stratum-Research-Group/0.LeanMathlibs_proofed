import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.BasicOpenSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.FlatTransfer
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.SmoothLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChangeSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.LocalCover
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.intrinsicIdeal {A : Type u} [CommRing A] (I₀ K : Ideal A) (s d : ℕ) : Ideal A :=
  Ideal.comap (algebraMap A (integralClosure A (FractionRing A)))
    ((I₀.map (algebraMap A (integralClosure A (FractionRing A)))) ^ s *
      Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure ((K.map (algebraMap A (integralClosure A (FractionRing A)))) ^ d)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.coe_intrinsicIdeal {A : Type u} [CommRing A] (I₀ K : Ideal A) (s d : ℕ) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.intrinsicIdeal I₀ K s d : Set A) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.intrinsicSections I₀ K s d := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.isIntrinsicIdeal_comap_of_cover {X Y : Scheme.{u}} (g : Y ⟶ X) [IsLocallyNoetherian Y] [IsReduced Y]
    (W : X.affineOpens → Y.Opens) (hW : ∀ U, W U ≤ g ⁻¹ᵁ U) (hWa : ∀ U, IsAffineOpen (W U))
    (hcov : ∀ y : Y, ∃ U : X.affineOpens, y ∈ W U)
    (hRL : ∀ U : X.affineOpens, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.PreservesIntrinsicSections (g.appLE (U : X.Opens) (W U) (hW U)).hom)
    (J I₀ K : X.IdealSheafData) (s d : ℕ) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.IsIntrinsicIdeal J I₀ K s d) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.IsIntrinsicIdeal (J.comap g) (I₀.comap g) (K.comap g) s d := by
  have basis : ∀ (U : X.affineOpens) (V' : Y.affineOpens) (e : (V' : Y.Opens) ≤ g ⁻¹ᵁ U),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.PreservesIntrinsicSections (g.appLE U V' e).hom →
      ((J.comap g).ideal V' : Set Γ(Y, V')) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.intrinsicSections ((I₀.comap g).ideal V') ((K.comap g).ideal V') s d := by
    intro U V' e hR
    rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE J g U V' e,
      _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE I₀ g U V' e,
      _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE K g U V' e, hR, ← hJ U]
    rfl
  intro V
  have loc : ∀ y ∈ (V : Y.Opens), ∃ f : Γ(Y, V), y ∈ Y.basicOpen f ∧
      ((J.comap g).ideal (Y.affineBasicOpen f) : Set _) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.intrinsicSections ((I₀.comap g).ideal (Y.affineBasicOpen f))
          ((K.comap g).ideal (Y.affineBasicOpen f)) s d := by
    intro y hy
    obtain ⟨U, hyU⟩ := hcov y
    obtain ⟨f₁, f₂, heq, hy1⟩ := exists_basicOpen_le_affine_inter V.2 (hWa U) y ⟨hy, hyU⟩
    haveI : IsNoetherianRing Γ(Y, W U) :=
      IsLocallyNoetherian.component_noetherian ⟨W U, hWa U⟩
    have e₂ : Y.basicOpen f₂ ≤ g ⁻¹ᵁ U := (Y.basicOpen_le f₂).trans (hW U)
    have e₁ : Y.basicOpen f₁ ≤ g ⁻¹ᵁ U := heq ▸ e₂
    refine ⟨f₁, hy1, basis U (Y.affineBasicOpen f₁) e₁ ?_⟩
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.preservesIntrinsicSections_congr g U heq e₁ e₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.preservesIntrinsicSections_appLE_basicOpen g U (hWa U) (hW U) f₂ (hRL U))
  choose f hfy hfC using loc
  set F : Set Γ(Y, V) := {x | ∃ (y : Y) (hy : y ∈ (V : Y.Opens)), f y hy = x}
  have hF : Ideal.span F = ⊤ := by
    rw [← V.2.iSup_basicOpen_eq_self_iff]
    apply le_antisymm
    · exact iSup_le fun x => Y.basicOpen_le _
    · intro y hy
      rw [TopologicalSpace.Opens.mem_iSup]
      exact ⟨⟨f y hy, y, hy, rfl⟩, hfy y hy⟩
  haveI : IsNoetherianRing Γ(Y, V) := IsLocallyNoetherian.component_noetherian V
  have key : (J.comap g).ideal V = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.intrinsicIdeal ((I₀.comap g).ideal V) ((K.comap g).ideal V) s d := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.ideal_eq_of_away _ _ F hF fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := hx
    haveI := V.2.isLocalization_basicOpen (f y hy)
    refine ⟨Γ(Y, Y.basicOpen (f y hy)), inferInstance, inferInstance, inferInstance, ?_⟩
    have hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.PreservesIntrinsicSections (algebraMap Γ(Y, V) Γ(Y, Y.basicOpen (f y hy))) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.preservesIntrinsicSections_of_isLocalization (Submonoid.powers (f y hy))
    have e1 : ((J.comap g).ideal V).map (algebraMap Γ(Y, V) Γ(Y, Y.basicOpen (f y hy))) =
        (J.comap g).ideal (Y.affineBasicOpen (f y hy)) :=
      (J.comap g).map_ideal_basicOpen V (f y hy)
    have e2 : ((I₀.comap g).ideal V).map (algebraMap Γ(Y, V) Γ(Y, Y.basicOpen (f y hy))) =
        (I₀.comap g).ideal (Y.affineBasicOpen (f y hy)) :=
      (I₀.comap g).map_ideal_basicOpen V (f y hy)
    have e3 : ((K.comap g).ideal V).map (algebraMap Γ(Y, V) Γ(Y, Y.basicOpen (f y hy))) =
        (K.comap g).ideal (Y.affineBasicOpen (f y hy)) :=
      (K.comap g).map_ideal_basicOpen V (f y hy)
    have hC : (J.comap g).ideal (Y.affineBasicOpen (f y hy)) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.intrinsicIdeal ((I₀.comap g).ideal (Y.affineBasicOpen (f y hy)))
          ((K.comap g).ideal (Y.affineBasicOpen (f y hy))) s d :=
      SetLike.coe_injective (hfC y hy)
    rw [e1, hC, ← e2, ← e3]
    apply SetLike.coe_injective
    exact hR _ _ s d
  rw [key]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.LocalCover
