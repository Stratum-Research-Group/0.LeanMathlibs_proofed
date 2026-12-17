import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.WallBlowupCenterExistence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsWallBlowupCodimLE
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

section
variable {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {z : Subalgebra vk.integer K} {u : SeminormPoint vk K}
  (τ : K →ₐ[k] MvPowerSeries σ K)

theorem isBoundedMove_of_mem_idealMul (FC : FamilyLemmas vk) (hu : u.HasCenter z) {R₀ : Subalgebra vk.integer K}
    (hR₀ : ∀ r ∈ R₀, HasCoeffsIn (z : Set K) (τ r)) {X Y : IdealSheaf vk K} {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂)
    (hX : ∀ x ∈ X R₀, IsBoundedMove z u τ t₁ x) (hY : ∀ y ∈ Y R₀, IsBoundedMove z u τ t₂ y) :
    ∀ f ∈ idealMul X Y R₀, IsBoundedMove z u τ (t₁ * t₂) f := by
  apply isBoundedMove_of_mem_span τ FC hu hR₀ (mul_nonneg h₁ h₂)
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact isBoundedMove_mul τ FC hu (hX x hx) (hY y hy)

theorem isBoundedMove_of_mem_idealAdd (FC : FamilyLemmas vk) (hu : u.HasCenter z) {R₀ : Subalgebra vk.integer K}
    (hR₀ : ∀ r ∈ R₀, HasCoeffsIn (z : Set K) (τ r)) {X Y : IdealSheaf vk K} {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁)
    (hX : ∀ x ∈ X R₀, IsBoundedMove z u τ t₁ x) (hY : ∀ y ∈ Y R₀, IsBoundedMove z u τ t₂ y) :
    ∀ f ∈ idealAdd X Y R₀, IsBoundedMove z u τ (max t₁ t₂) f := by
  apply isBoundedMove_of_mem_span τ FC hu hR₀ (le_max_of_le_left h₁)
  rintro x (hx | hx)
  · exact isBoundedMove_mono τ (le_max_left _ _) (hX x hx)
  · exact isBoundedMove_mono τ (le_max_right _ _) (hY x hx)

theorem isBoundedMove_of_expansion_eq_C (hu : u.HasCenter z) {x t : K} (hx : x ∈ z) (h : τ t = C x) : IsBoundedMove z u τ (u.v x) t := by
  classical
  have hv0 : u.v 0 = 0 := (u.supp 0 u.R.zero_mem).2 (fun h => h.2.1 rfl)
  refine ⟨?_, ?_⟩
  · intro d
    rw [h, coeff_C]
    split_ifs
    · exact hx
    · exact z.zero_mem
  · unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm
    apply ciSup_le
    intro d
    rw [h, coeff_C]
    split_ifs
    · exact le_rfl
    · rw [hv0]
      exact u.nonneg x
end

section
variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem isBoundedMove_map_of_supNormOnBall_le (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (FC : FamilyLemmas vk) (hcube : IsCubeInOneVariable A B i T N)
    {s : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) {V : ModelSpace vk A.K} (hVs : V ⊆ normalizedBlowup A.variety s) {y : Subalgebra vk.integer A.K} (hyV : y ∈ V)
    {p : LocalPresentation vk B.K} (hp : IsBallPresentation i A.boundaryIdeal y ![T] T p)
    {z : Subalgebra vk.integer B.K} (hzPt : CommutativeAlgebra.IsPoint z) (hyz : Dominates z (y.map (i.restrictScalars vk.integer))) (hTz : T ∈ z)
    {u : SeminormPoint vk B.K} (huz : u.HasCenter z) {w : SeminormPoint vk A.K} (hr : IsRestriction i u w) (hw : w ∈ A.F.tube A.variety)
    (hΛ1 : u.v T ≤ 1)
    {R₀ : Subalgebra vk.integer B.K} (hR₀ : R₀ ∈ B.variety) (hR₀z : Dominates z R₀) {R₁ : Subalgebra vk.integer A.K} (hR₁ : R₁ ∈ A.variety)
    (h01 : Dominates R₀ (R₁.map (i.restrictScalars vk.integer))) {t : IdealSheaf vk A.K} (ht : A.IsStableIdeal t) (hbd : supNormOnBall A.F s t (u.v T) w ≤ A.idealNorm t w) :
    ∀ x ∈ t R₁, IsBoundedMove z u p.τ (A.idealNorm t w) (i x) := by
  intro x hx
  have hyPt : CommutativeAlgebra.IsPoint y := isPoint_of_mem_variety L.var (L.normalizedBlowup_properties.var A.F.var hs.1.1).1 (hVs hyV)
  have hzl : CommutativeAlgebra.IsLocalSubalgebra z := (L.base.pt hzPt).1
  obtain ⟨c, τ₀, e, hτ0, hτT, hkeep, hcoef⟩ := exists_isLogTranslation_of_isBallPresentation L FC i A.boundaryIdeal hyPt hp
  have hy1 := dominates_of_mem_normalizedBlowup_of_dominates L (hVs hyV) hzl hyz hR₁ (dominates_trans hR₀z h01)
  have hxR₁ : x ∈ R₁ := subset_of_isCoherentIdealSheaf L A.F.var ht.1.1 hR₁ hx
  refine ⟨hasCoeffsIn_expansion_of_mem_of_dominates L FC Fm hcube (hVs hyV) hyPt hp hzPt hyz hR₀ hR₀z (i x)
    (h01.1 ((mem_map_iff (i := i)).2 hxR₁)), ?_⟩
  have hCn : IsCenterOnModel A.F s w y := ⟨hVs hyV, hasCenter_of_isRestriction hr huz hyz⟩
  have htay := (C.taylor_expansion A.K A.j A.F s t hs.1 ht.1 w hw y hCn c τ₀ hτ0 hτT).2 (u.v T) (u.nonneg T) hΛ1
  have hxp : x ∈ pullback A.variety t y := mem_span_of_mem ⟨R₁, hR₁, hy1, hx⟩
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm
  apply ciSup_le
  intro d
  have hcy := hkeep x (hy1.1 hxR₁) (Finsupp.equivMapDomain e d)
  have hciz : i (coeff (Finsupp.equivMapDomain e d) (τ₀ x)) ∈ z := hyz.1 ((mem_map_iff (i := i)).2 hcy)
  rw [hcoef, u.mul _ (u.R.pow_mem (huz.1 hTz) _) _ (huz.1 hciz), toFun_pow u (huz.1 hTz), ← hr.2]
  have := htay.1 x hxp (Finsupp.equivMapDomain e d)
  rw [degree_equivMapDomain] at this
  rw [mul_comm]
  exact this.trans hbd
end

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsWallBlowupCodimLE
