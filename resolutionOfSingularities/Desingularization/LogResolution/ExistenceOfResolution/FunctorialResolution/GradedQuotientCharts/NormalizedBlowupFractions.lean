import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupTowerProperness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.IntegralityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.RestrictionIsomorphisms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.SupportComplementCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.NormalSchemeSections
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.NormalizedBlowupFractions
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.germ_injective_of_domain {Y : Scheme.{u}} {D : Y.Opens} (hD : IsAffineOpen D) (hdom : IsDomain Γ(Y, D)) (w : Y)
    (hw : w ∈ D) : Function.Injective (Y.presheaf.germ D w hw) := by
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨w, hw⟩ : D)
  have := hD.isLocalization_stalk ⟨w, hw⟩
  exact IsLocalization.injective (Y.presheaf.stalk w) (M := (hD.primeIdealOf ⟨w, hw⟩).asIdeal.primeCompl)
    (Ideal.primeCompl_le_nonZeroDivisors _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.normalized_blowup_fractions : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.NormalizedBlowupFractions.{u} := by
  intro X W _ hreg I σ hN U D hD hDa hdom r
  have hN' := hN
  obtain ⟨B, b, ν, hb, hνb, hfin, hWn, UB, -, hiso, hdense⟩ := hN'
  have : IsReduced W := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isReduced_of_isNormalScheme hWn
  have hcov : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 := fun x => by
    obtain ⟨_, ⟨U', hU', rfl⟩, hxU', -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨⟨U', hU'⟩, hxU'⟩
  have hpt : ∃ w, w ∈ D ∧ w ∈ σ ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement I := by
    by_contra hne
    push Not at hne
    apply one_ne_zero (α := Γ(W, D))
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.eq_zero_of_restrict_eq_zero hb UB hiso hdense hcov D 1 ?_
    apply TopCat.Presheaf.section_ext W.sheaf
    intro x hx
    have hx2 : x ∈ σ ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement I := by rw [← hνb]; exact hx.2
    exact absurd hx2 (hne x hx.1)
  obtain ⟨w, hwD, hwO⟩ := hpt
  let V : X.Opens := U.1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement I
  have hwV : σ.base w ∈ V := ⟨hD hwD, hwO⟩
  have hψ : IsIso (σ ∣_ V) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerProperness.isIso_restrict_of_isNormalizedBlowup hN hreg V (fun x hx => hx.2)
  let D1 : (σ ⁻¹ᵁ V).toScheme.Opens := (σ ⁻¹ᵁ V).ι ⁻¹ᵁ D
  let Z : V.toScheme.Opens := (inv (σ ∣_ V)) ⁻¹ᵁ D1
  let Z' : X.Opens := V.ι ''ᵁ Z
  have hι : ∀ y : (σ ⁻¹ᵁ V).toScheme, V.ι.base ((σ ∣_ V).base y) = σ.base ((σ ⁻¹ᵁ V).ι.base y) := fun y => by
    have := congrArg (fun f => f.base y) (morphismRestrict_ι σ V)
    simpa only [Scheme.Hom.comp_base, TopCat.comp_app] using this
  have hinv : ∀ y, (inv (σ ∣_ V)).base ((σ ∣_ V).base y) = y := fun y => by
    show ((σ ∣_ V) ≫ inv (σ ∣_ V)).base y = y
    rw [IsIso.hom_inv_id]; rfl
  have hZ'1 : σ.base w ∈ Z' := by
    let w' : (σ ⁻¹ᵁ V).toScheme := ⟨w, hwV⟩
    have e1 : V.ι.base ((σ ∣_ V).base w') = σ.base w := hι w'
    rw [← e1]
    refine (Scheme.Opens.mem_ι_image_iff V).mpr ?_
    show (inv (σ ∣_ V)).base ((σ ∣_ V).base w') ∈ D1
    rw [hinv]; exact hwD
  have hZ'2 : ∀ y : W, σ.base y ∈ Z' → y ∈ D := by
    intro y hy
    have hyV : σ.base y ∈ V := Scheme.Opens.ι_image_le V Z hy
    let y' : (σ ⁻¹ᵁ V).toScheme := ⟨y, hyV⟩
    have e1 : V.ι.base ((σ ∣_ V).base y') = σ.base y := hι y'
    rw [← e1] at hy
    have h2 : (inv (σ ∣_ V)).base ((σ ∣_ V).base y') ∈ D1 := (Scheme.Opens.mem_ι_image_iff V).mp hy
    rw [hinv] at h2; exact h2
  obtain ⟨g3, hg3Z, hwg3⟩ := U.2.exists_basicOpen_le (V := Z') ⟨σ.base w, hZ'1⟩ (hD hwD)
  have hg3O : X.basicOpen g3 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement I := hg3Z.trans ((Scheme.Opens.ι_image_le V Z).trans inf_le_right)
  have hψ3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerProperness.isIso_restrict_of_isNormalizedBlowup hN hreg (X.basicOpen g3) (fun x hx => hg3O hx)
  have hD3 : σ ⁻¹ᵁ X.basicOpen g3 ≤ D := fun y hy => hZ'2 y (hg3Z hy)
  have hw3 : w ∈ σ ⁻¹ᵁ X.basicOpen g3 := hwg3
  obtain ⟨t, ht⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.app_bijective_of_isIso_restrict σ hψ3).2 (W.presheaf.map (homOfLE hD3).op r)
  let _ := (X.presheaf.map (homOfLE (X.basicOpen_le g3)).op).hom.toAlgebra
  have hloc := U.2.isLocalization_basicOpen g3
  obtain ⟨⟨g1, ⟨_, n, rfl⟩⟩, hmk⟩ := IsLocalization.mk'_surjective (Submonoid.powers g3) t
  have hspec := IsLocalization.mk'_spec Γ(X, X.basicOpen g3) g1 (⟨g3 ^ n, n, rfl⟩ : Submonoid.powers g3)
  change IsLocalization.mk' _ g1 (⟨g3 ^ n, n, rfl⟩ : Submonoid.powers g3) = t at hmk
  rw [hmk] at hspec
  refine ⟨g1, g3 ^ n, ?_, ?_⟩
  · intro h0
    have hu : IsUnit (X.presheaf.germ U.1 (σ.base w) (hD hwD) (g3 ^ n)) := by
      rw [map_pow]
      exact ((Scheme.mem_basicOpen X g3 (σ.base w) (hD hwD)).mp hwg3).pow n
    have hu2 := hu.map (σ.stalkMap w).hom
    erw [Scheme.Hom.germ_stalkMap_apply, ← W.presheaf.germ_res_apply (homOfLE hD) w hwD] at hu2
    rw [h0, map_zero] at hu2
    exact not_isUnit_zero hu2
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.germ_injective_of_domain hDa hdom w hwD
    rw [← W.presheaf.germ_res_apply (homOfLE hD3) w hw3, ← W.presheaf.germ_res_apply (homOfLE hD3) w hw3]
    congr 1
    rw [map_mul]
    have e1 : ∀ x : Γ(X, U.1), W.presheaf.map (homOfLE hD3).op (W.presheaf.map (homOfLE hD).op (σ.app U.1 x)) =
        σ.app (X.basicOpen g3) (X.presheaf.map (homOfLE (X.basicOpen_le g3)).op x) := fun x => by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.app_restrict σ (X.basicOpen_le g3), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrict_restrict]
    rw [e1, e1, ← ht, ← map_mul]
    congr 1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.NormalizedBlowupFractions
