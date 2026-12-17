import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.MonomialsOfVariety
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallBlowupCompatibleWithCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf vk A.K} {V : ModelSpace vk A.K}
  {H a b c : IdealSheaf vk A.K} {M e : ℕ} {C : EquivariantVarietyWithBoundary vk B.K B.j} {c₀ c₁ : PresentationChain C C.X}

theorem mem_monomials_of_dominates (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (hc : IsCubeInOneVariable A B i T N) {R'' S : Subalgebra vk.integer B.K} (h'' : R'' ∈ B.variety)
    (hlS : CommutativeAlgebra.IsLocalSubalgebra S) (dS : Dominates S R'') : T ∈ monomials B.boundaryIdeal S := by
  refine Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialIdeals.monomials_subset_of_le dS.1 ?_ (mem_monomials_of_mem_variety L Fm hc h'')
  show pullback B.F.X B.F.π S = span S (pullback B.F.X B.F.π R'')
  rw [L.idls.pull_at B.F.var h'' hlS dS, L.idls.pull_self B.F.var B.F.idl h'']

theorem hasLogCoordinatesAtCenter_of_mem_tube (hR : IsBallFamilyRound A B i T N s V H a b c M e C c₀ c₁) {x : A.Point} (hx : x ∈ A.F.tube V) : HasLogCoordinatesAtCenter A.F s x := by
  obtain ⟨y, hyV, hcy⟩ := hx.2.2
  exact ⟨y, ⟨hR.rad.op.1 hyV, hcy⟩, hR.rad.good y hyV⟩

theorem supNormOnBall_pullbackIdeal_le (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (Cc : LogTaylorCalculus vk) (h4 : WallBlowupTubeDescription vk)
    (hR : IsBallFamilyRound A B i T N s V H a b c M e C c₀ c₁) {σ σ' : IdealSheaf vk B.K} (hσ' : B.IsStableIdeal σ')
    {u : B.Point} (hu : u ∈ C.tube C.X) (hc : ∀ R, IsCenterOnModel C σ u R ↔ IsCenterOnModel B.F σ' u R) (hg : HasLogCoordinatesAtCenter C σ u)
    {w : A.Point} (hw : IsRestriction i u w) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    supNormOnBall B.F σ' (pullbackIdeal i A.variety H) r u ≤ A.idealNorm c w * u.v T ^ e := by
  have tB := tube_subset_frame_tube Fm hR hu
  have rt := h4 A B i T N s V H a b c M e C c₀ c₁ hR
  have st := hR.rad.st
  have hJ := isStableIdeal_pullbackIdeal Fm hR.set.cube st.2.1
  obtain ⟨z, hz, hcz, hcn, -, pa, pb, pabc⟩ := exists_center_principal_pullbackIdeal L Fm Cc h4 hR hu
  obtain ⟨S, hS, gS⟩ := (hasLogCoordinatesAtCenter_congr hc (fun R h => pullback_boundaryIdeal_eq_of_isCenterOnModel L Fm hR h)).1 hg
  have dSz := dominates_of_isCenterOnModel L ((hc S).2 hS) hz hcz
  obtain ⟨R'', h'', dz⟩ := exists_dominates_of_mem_normalizedBlowup hcn.1
  have hlz := isLocalSubalgebra_of_mem_variety L.base L.var C.var hz
  have hlS := L.valuation_point.cen_loc hS.2
  have hZS := monomials_subset_of_dominates L h'' hlz hlS dz dSz
  obtain ⟨η, hηt, R', hcR', -, -, hR'eq, hm, hnorm⟩ :=
    Cc.ballPt B.K B.j B.F σ' B.pp hσ'.1 u tB S hS gS r hr0 hr1.le
  rw [hR'eq hr1] at hcR'
  have hηz : η.HasCenter z := hasCenter_of_dominates hcR'.2 dSz
  have hηC : η ∈ C.tube C.X := by rw [tube_variety_eq_frame_tube Fm hR]; exact ⟨hηt.1, hηt.2.1, z, hz, hηz⟩
  obtain ⟨w', hw'V, hwall'⟩ := (rt.2.2.1 η).1 hηC
  obtain ⟨w₀, hw₀V, hwall₀⟩ := (rt.2.2.1 u).1 hu
  obtain rfl := eq_of_isRestriction hwall₀.2.2.1 hw
  have hnumA := hR.rad.num w' hw'V (η.v T) (η.nonneg T) hwall'.2.2.2
  obtain ⟨-, -, -, -, -, hbs0, -, hmonoA, -, -⟩ :=
    (Cc.num A.K A.j A.F s H st.1.1 st.2.1.1 w' hwall'.2.1).2 (hasLogCoordinatesAtCenter_of_mem_tube hR hw'V)
  have hT : η.v T = u.v T := hm T (mem_monomials_of_dominates L Fm hR.set.cube h'' hlS (dominates_trans dSz dz))
  have e_a := idealNorm_eq_of_hasCenter_of_isPrincipalAt Fm Cc hR hcn.1 hZS tB hηt hcz hηz hm hwall₀.2.2.1 hwall'.2.2.1 st.2.2.1 pa
  have e_b := idealNorm_eq_of_hasCenter_of_isPrincipalAt Fm Cc hR hcn.1 hZS tB hηt hcz hηz hm hwall₀.2.2.1 hwall'.2.2.1 st.2.2.2.1 pb
  have e_abc := idealNorm_eq_of_hasCenter_of_isPrincipalAt Fm Cc hR hcn.1 hZS tB hηt hcz hηz hm hwall₀.2.2.1 hwall'.2.2.1
    (isStableIdeal_idealMul_idealMul Cc st.2.2.1 st.2.2.2.1 st.2.2.2.2) pabc
  have stbc := ((Cc.see.st A).2.2 _ _ st.2.2.2.1 st.2.2.2.2).1
  have mul_w : ∀ x : A.Point, (∃ R ∈ A.variety, x.HasCenter R) →
      A.idealNorm (idealMul a (idealMul b c)) x = A.idealNorm a x * (A.idealNorm b x * A.idealNorm c x) := fun x hx => by
    show idealNorm A.variety _ x = idealNorm A.variety a x * (idealNorm A.variety b x * idealNorm A.variety c x)
    rw [(L.valuation_point.norm_ops A.F.var st.2.2.1.1.1 stbc.1.1 hx).1, (L.valuation_point.norm_ops A.F.var st.2.2.2.1.1.1 st.2.2.2.2.1.1 hx).1]
  have h1 := mul_w w' hwall'.2.1.2.2
  have h2 := mul_w w₀ hwall₀.2.1.2.2
  rw [e_abc, e_a, e_b] at h1
  have numw := (Cc.num A.K A.j A.F s a st.1.1 st.2.2.1.1 w₀ hwall₀.2.1).2 (hasLogCoordinatesAtCenter_of_mem_tube hR hw₀V)
  have numb := (Cc.num A.K A.j A.F s b st.1.1 st.2.2.2.1.1 w₀ hwall₀.2.1).2 (hasLogCoordinatesAtCenter_of_mem_tube hR hw₀V)
  have ec : A.idealNorm c w' = A.idealNorm c w₀ :=
    mul_left_cancel₀ (ne_of_gt numb.2.1) (mul_left_cancel₀ (ne_of_gt numw.2.1) (h1.symm.trans h2))
  calc supNormOnBall B.F σ' (pullbackIdeal i A.variety H) r u = idealNorm B.variety (pullbackIdeal i A.variety H) η := ((hnorm _ hJ.1).1).symm
    _ = A.idealNorm H w' := idealNorm_pullbackIdeal Fm hR.set.cube hηt hwall'.2.2.1 st.2.1.1.1
    _ ≤ supNormOnBall A.F s H (η.v T) w' := by show idealNorm A.F.X H w' ≤ _; rw [← hbs0]; exact hmonoA 0 _ le_rfl (η.nonneg T) hnumA.1
    _ = A.idealNorm c w' * (η.v T) ^ e := hnumA.2.2.2.2.1
    _ = A.idealNorm c w₀ * u.v T ^ e := by rw [ec, hT]

theorem maxTaylorCoeffNorm_pred_eq_supNormOnBall (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (Cc : LogTaylorCalculus vk) (h4 : WallBlowupTubeDescription vk)
    (hR : IsBallFamilyRound A B i T N s V H a b c M e C c₀ c₁) {σ σ' : IdealSheaf vk B.K} (hσ : c₁.IsStableIdeal C.X σ) (hσ' : B.IsStableIdeal σ')
    {u : B.Point} (hu : u ∈ C.tube C.X) (hc : ∀ R, IsCenterOnModel C σ u R ↔ IsCenterOnModel B.F σ' u R) (hg : HasLogCoordinatesAtCenter C σ u) :
    ∀ w, IsRestriction i u w → ∀ n < e, maxTaylorCoeffNorm A.F s H n w * u.v T ^ n = A.idealNorm c w * u.v T ^ e →
      maxTaylorCoeffNorm B.F σ' (pullbackIdeal i A.variety H) (e - 1) u = supNormOnBall B.F σ' (pullbackIdeal i A.variety H) 1 u := by
  intro w hw n hn hEq
  have tB := tube_subset_frame_tube Fm hR hu
  have st := hR.rad.st
  have hJ := isStableIdeal_pullbackIdeal Fm hR.set.cube st.2.1
  have hlow := Fm.ballDn A B i T N s V C c₀ _ c₁ hR.set hR.app σ hσ u hu hg w hw H st.2.1.1 n
  rw [maxTaylorCoeffNorm_congr n hc (fun R h => pullback_boundaryIdeal_eq_of_isCenterOnModel L Fm hR h) (fun R h => pullback_pullback_eq_of_isCenterOnModel L Fm hR h _)] at hlow
  have hg' := (hasLogCoordinatesAtCenter_congr hc (fun R h => pullback_boundaryIdeal_eq_of_isCenterOnModel L Fm hR h)).1 hg
  obtain ⟨-, -, hmon, hle, -, -, -, -, hsup, -⟩ := (Cc.num B.K B.j B.F σ' (pullbackIdeal i A.variety H) hσ'.1 hJ.1 u tB).2 hg'
  have hup : supNormOnBall B.F σ' (pullbackIdeal i A.variety H) 1 u ≤ A.idealNorm c w * u.v T ^ e :=
    hsup _ (fun r hr0 hr1 => supNormOnBall_pullbackIdeal_le L Fm Cc h4 hR hσ' hu hc hg hw hr0 hr1)
  have hm : maxTaylorCoeffNorm B.F σ' (pullbackIdeal i A.variety H) n u ≤ maxTaylorCoeffNorm B.F σ' (pullbackIdeal i A.variety H) (e - 1) u := hmon (by omega)
  apply le_antisymm (hle _)
  calc supNormOnBall B.F σ' (pullbackIdeal i A.variety H) 1 u ≤ A.idealNorm c w * u.v T ^ e := hup
    _ = maxTaylorCoeffNorm A.F s H n w * u.v T ^ n := hEq.symm
    _ ≤ maxTaylorCoeffNorm B.F σ' (pullbackIdeal i A.variety H) n u := hlow
    _ ≤ _ := hm

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallBlowupCompatibleWithCube
