import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.CoactionOnStandardOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.StandardWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.UniquenessOfCoaction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.RefiningCoactionData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {X0 : Scheme.{u}} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {Nu : Scheme.{u}} {F : Nu ⟶ Er.EE}
  {q : Er.EE ⟶ X0} (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.LocalCoactionHypotheses Er F q)
include hL

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.preimage_mem_standardOpens (U : X0.affineOpens) :
    (⟨F ⁻¹ᵁ (q ⁻¹ᵁ U.1), (hL.affine U).2⟩ : Nu.affineOpens) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.standardOpens Er F q := by
  refine ⟨U, 1, 0, ?_, (Scheme.basicOpen_one _).symm⟩
  rw [map_one]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_affine_preimage_mem (x : Nu) : ∃ U : X0.affineOpens, x ∈ F ⁻¹ᵁ (q ⁻¹ᵁ U.1) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
    X0.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (q.base (F.base x))) isOpen_univ
  exact ⟨⟨U, hU⟩, hx⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnPreimage_restrict_single {U₁ U₃ : X0.affineOpens} (h : U₃.1 ≤ U₁.1) (s : Γ(Nu, F ⁻¹ᵁ (q ⁻¹ᵁ U₁.1))) (l : ℤ)
    (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnPreimage Er F q U₁ s = AddMonoidAlgebra.single l s) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnPreimage Er F q U₃ (Nu.presheaf.map (homOfLE (F.preimage_mono (q.preimage_mono h))).op s) =
      AddMonoidAlgebra.single l (Nu.presheaf.map (homOfLE (F.preimage_mono (q.preimage_mono h))).op s) := by
  have hle : F ⁻¹ᵁ (q ⁻¹ᵁ U₃.1) ≤ F ⁻¹ᵁ (q ⁻¹ᵁ U₁.1) := F.preimage_mono (q.preimage_mono h)
  have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coaction_restrict_eq hL (hL.affine U₁).2 hle le_rfl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnPreimage Er F q U₁) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnPreimage Er F q U₃) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnPreimage_hasStandardWeights hL U₁)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.hasStandardWeights_congr_base hL le_rfl (hle.trans le_rfl) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnPreimage_hasStandardWeights hL U₃))
  have := congrArg (fun φ : Γ(Nu, F ⁻¹ᵁ (q ⁻¹ᵁ U₁.1)) →+* LaurentPolynomial Γ(Nu, F ⁻¹ᵁ (q ⁻¹ᵁ U₃.1)) => φ s) e
  simp only [RingHom.coe_comp, Function.comp_apply] at this
  rw [this, hs, AddMonoidAlgebra.mapRingHom_single]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionDatum_cover : ∀ x : Nu, ∃ U ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionDatum Er F q).charts, x ∈ U.1 := by
  intro x
  obtain ⟨U, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.exists_affine_preimage_mem hL x
  exact ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.preimage_mem_standardOpens hL U, hx⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionDatum_refine : ∀ U ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionDatum Er F q).charts, ∀ V ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionDatum Er F q).charts, ∀ x : Nu, x ∈ U.1 → x ∈ V.1 →
    ∃ W ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionDatum Er F q).charts, x ∈ W.1 ∧ W.1 ≤ U.1 ∧ W.1 ≤ V.1 := by
  rintro V₁ ⟨U₁, s₁, l₁, hs₁, e₁⟩ V₂ ⟨U₂, s₂, l₂, hs₂, e₂⟩ x hx₁ hx₂
  rw [e₁] at hx₁
  rw [e₂] at hx₂
  have hy₁ : q.base (F.base x) ∈ U₁.1 := Nu.basicOpen_le s₁ hx₁
  have hy₂ : q.base (F.base x) ∈ U₂.1 := Nu.basicOpen_le s₂ hx₂
  obtain ⟨g₁, g₂, hg, hyg⟩ := exists_basicOpen_le_affine_inter U₁.2 U₂.2 (q.base (F.base x)) ⟨hy₁, hy₂⟩
  let U₃ : X0.affineOpens := ⟨X0.basicOpen g₁, U₁.2.basicOpen g₁⟩
  have h₁ : U₃.1 ≤ U₁.1 := X0.basicOpen_le g₁
  have h₂ : U₃.1 ≤ U₂.1 := by
    show X0.basicOpen g₁ ≤ U₂.1
    rw [hg]; exact X0.basicOpen_le g₂
  have k₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnPreimage_restrict_single hL h₁ s₁ l₁ hs₁
  have k₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnPreimage_restrict_single hL h₂ s₂ l₂ hs₂
  set t₁ := Nu.presheaf.map (homOfLE (F.preimage_mono (q.preimage_mono h₁))).op s₁ with ht₁
  set t₂ := Nu.presheaf.map (homOfLE (F.preimage_mono (q.preimage_mono h₂))).op s₂ with ht₂
  have hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOnPreimage Er F q U₃ (t₁ * t₂) = AddMonoidAlgebra.single (l₁ + l₂) (t₁ * t₂) := by
    rw [map_mul, k₁, k₂, AddMonoidAlgebra.single_mul_single]
  have hb₁ : Nu.basicOpen t₁ = F ⁻¹ᵁ (q ⁻¹ᵁ U₃.1) ⊓ Nu.basicOpen s₁ := Scheme.basicOpen_res _ _ _
  have hb₂ : Nu.basicOpen t₂ = F ⁻¹ᵁ (q ⁻¹ᵁ U₃.1) ⊓ Nu.basicOpen s₂ := Scheme.basicOpen_res _ _ _
  refine ⟨⟨Nu.basicOpen (t₁ * t₂), (hL.affine U₃).2.basicOpen _⟩, ⟨U₃, t₁ * t₂, l₁ + l₂, hs, rfl⟩, ?_, ?_, ?_⟩
  · show x ∈ Nu.basicOpen (t₁ * t₂)
    rw [Scheme.basicOpen_mul, hb₁, hb₂]
    exact ⟨⟨hyg, hx₁⟩, ⟨hyg, hx₂⟩⟩
  · show Nu.basicOpen (t₁ * t₂) ≤ V₁.1
    rw [e₁, Scheme.basicOpen_mul, hb₁]
    exact inf_le_left.trans inf_le_right
  · show Nu.basicOpen (t₁ * t₂) ≤ V₂.1
    rw [e₂, Scheme.basicOpen_mul, hb₂]
    exact inf_le_right.trans inf_le_right

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.RefiningCoactionData
