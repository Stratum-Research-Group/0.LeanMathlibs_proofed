import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.FlatTransfer
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.Pushout
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.SmoothLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.StalkLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.BasicOpenSections

universe u

open AlgebraicGeometry CategoryTheory

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.isLocalizationOfSmooth_specMap_appLE {O O' : CommRingCat.{u}} (φ : O ⟶ O') (hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.IsLocalizationOfSmooth φ.hom)
    (e : (⊤ : (Spec O').Opens) ≤ Spec.map φ ⁻¹ᵁ ⊤) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.IsLocalizationOfSmooth ((Spec.map φ).appLE ⊤ ⊤ e).hom := by
  have h0 : (Spec.map φ).appLE ⊤ ⊤ e = (Spec.map φ).appTop := by
    exact Scheme.Hom.appLE_eq_app _
  have h1 : (Spec.map φ).appTop = (Scheme.ΓSpecIso O).hom ≫ φ ≫ (Scheme.ΓSpecIso O').inv := by
    rw [← Scheme.ΓSpecIso_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h0, h1]
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.IsLocalizationOfSmooth.comp_ringEquiv hφ (Scheme.ΓSpecIso O).commRingCatIsoToRingEquiv
    (Scheme.ΓSpecIso O').symm.commRingCatIsoToRingEquiv
  exact h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.preservesIntrinsicSections_appLE_of_isPullback {X Y S T : Scheme.{u}} {f : T ⟶ S} {g : Y ⟶ X} {iX : X ⟶ S} {iY : Y ⟶ T}
    (H : IsPullback g iY iX f) [IsAffine S] [IsAffine T] (U : X.affineOpens)
    [IsNoetherianRing Γ(X, U)] [IsReduced Γ(X, U)]
    (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.IsLocalizationOfSmooth (f.appLE ⊤ ⊤ (by simp)).hom) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.PreservesIntrinsicSections (g.appLE U (g ⁻¹ᵁ U ⊓ iY ⁻¹ᵁ ⊤) inf_le_left).hom := by
  have hS : IsAffineOpen (⊤ : S.Opens) := isAffineOpen_top S
  have hT : IsAffineOpen (⊤ : T.Opens) := isAffineOpen_top T
  have hUST : (⊤ : T.Opens) ≤ f ⁻¹ᵁ ⊤ := by simp
  have hUSX : (U : X.Opens) ≤ iX ⁻¹ᵁ ⊤ := by simp
  have hI := isIso_pushoutSection_of_isAffineOpen H hUST hUSX rfl hS hT U.2
  have hP := (isIso_pushoutSection_iff H hUST hUSX rfl).1 hI
  let _ : Algebra Γ(S, ⊤) Γ(T, ⊤) := (f.appLE ⊤ ⊤ hUST).hom.toAlgebra
  let _ : Algebra Γ(S, ⊤) Γ(X, U) := (iX.appLE ⊤ U hUSX).hom.toAlgebra
  let _ : Algebra Γ(X, U) Γ(Y, g ⁻¹ᵁ U ⊓ iY ⁻¹ᵁ ⊤) :=
    (g.appLE U (g ⁻¹ᵁ U ⊓ iY ⁻¹ᵁ ⊤) inf_le_left).hom.toAlgebra
  let _ : Algebra Γ(T, ⊤) Γ(Y, g ⁻¹ᵁ U ⊓ iY ⁻¹ᵁ ⊤) :=
    (iY.appLE ⊤ (g ⁻¹ᵁ U ⊓ iY ⁻¹ᵁ ⊤) inf_le_right).hom.toAlgebra
  let _ : Algebra Γ(S, ⊤) Γ(Y, g ⁻¹ᵁ U ⊓ iY ⁻¹ᵁ ⊤) :=
    (iX.appLE ⊤ U hUSX ≫ g.appLE U (g ⁻¹ᵁ U ⊓ iY ⁻¹ᵁ ⊤) inf_le_left).hom.toAlgebra
  have _ : IsScalarTower Γ(S, ⊤) Γ(X, U) Γ(Y, g ⁻¹ᵁ U ⊓ iY ⁻¹ᵁ ⊤) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower Γ(S, ⊤) Γ(T, ⊤) Γ(Y, g ⁻¹ᵁ U ⊓ iY ⁻¹ᵁ ⊤) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hP.w)
  have hP' : Algebra.IsPushout Γ(S, ⊤) Γ(X, U) Γ(T, ⊤) Γ(Y, g ⁻¹ᵁ U ⊓ iY ⁻¹ᵁ ⊤) :=
    CommRingCat.isPushout_iff_isPushout.1 hP
  have _ : Algebra.IsPushout Γ(S, ⊤) Γ(T, ⊤) Γ(X, U) Γ(Y, g ⁻¹ᵁ U ⊓ iY ⁻¹ᵁ ⊤) := hP'.symm
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.preservesIntrinsicSections_of_isPushout hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.preservesIntrinsicSections_appLE_basicOpen {X Y : Scheme.{u}} (g : Y ⟶ X) (U : X.Opens) {V : Y.Opens} (hV : IsAffineOpen V)
    (e : V ≤ g ⁻¹ᵁ U) [IsNoetherianRing Γ(Y, V)] [IsReduced Γ(Y, V)] (h : Γ(Y, V))
    (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.PreservesIntrinsicSections (g.appLE U V e).hom) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.PreservesIntrinsicSections (g.appLE U (Y.basicOpen h) ((Y.basicOpen_le h).trans e)).hom := by
  have _ := hV.isLocalization_basicOpen h
  have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.PreservesIntrinsicSections (algebraMap Γ(Y, V) Γ(Y, Y.basicOpen h)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.preservesIntrinsicSections_of_isLocalization (Submonoid.powers h)
  have h3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.PreservesIntrinsicSections.comp hg h2
  rw [← Scheme.Hom.appLE_map g e (homOfLE (Y.basicOpen_le h)).op]
  exact h3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.preservesIntrinsicSections_congr {X Y : Scheme.{u}} (g : Y ⟶ X) (U : X.Opens) {V₁ V₂ : Y.Opens} (hV : V₁ = V₂)
    (e₁ : V₁ ≤ g ⁻¹ᵁ U) (e₂ : V₂ ≤ g ⁻¹ᵁ U) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.PreservesIntrinsicSections (g.appLE U V₂ e₂).hom) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.PreservesIntrinsicSections (g.appLE U V₁ e₁).hom := by
  subst hV
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.ideal_eq_of_away {A : Type u} [CommRing A] (I J : Ideal A) (F : Set A) (hF : Ideal.span F = ⊤)
    (h : ∀ f ∈ F, ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (_ : IsLocalization.Away f B),
      I.map (algebraMap A B) = J.map (algebraMap A B)) : I = J := by
  have key : ∀ (I J : Ideal A), (∀ f ∈ F, ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B)
      (_ : IsLocalization.Away f B), I.map (algebraMap A B) = J.map (algebraMap A B)) → I ≤ J := by
    intro I J h x hx
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem J F hF x ?_
    rintro ⟨f, hf⟩
    obtain ⟨B, _, _, _, hIJ⟩ := h f hf
    have hxB : algebraMap A B x ∈ J.map (algebraMap A B) := hIJ ▸ Ideal.mem_map_of_mem _ hx
    obtain ⟨⟨j, m⟩, hjm⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) B).1 hxB
    rw [← map_mul] at hjm
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f) B).1 hjm
    obtain ⟨a, ha⟩ := (Submonoid.mem_powers_iff _ _).1 c.2
    obtain ⟨b, hb⟩ := (Submonoid.mem_powers_iff _ _).1 m.2
    refine ⟨a + b, ?_⟩
    have e : (f ^ (a + b)) • x = (c : A) * (x * (m : A)) := by
      rw [smul_eq_mul, pow_add, ← ha, ← hb]; ring
    rw [e, hc]
    exact J.mul_mem_left _ j.2
  exact le_antisymm (key I J h) (key J I fun f hf => by
    obtain ⟨B, i1, i2, i3, e⟩ := h f hf
    exact ⟨B, i1, i2, i3, e.symm⟩)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.BasicOpenSections
