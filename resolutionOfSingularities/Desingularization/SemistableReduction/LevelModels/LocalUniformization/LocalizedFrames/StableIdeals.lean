import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.IntegralClosureIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsSimultaneousSlices
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem exists_dominates_of_mem_normalizedBlowup {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {J : IdealSheaf vk K} {R : Subalgebra vk.integer K}
    (h : R ∈ normalizedBlowup W J) : ∃ R₀ ∈ W, Dominates R R₀ := by
  obtain ⟨R₀, h0, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R₀, h0, hd⟩

theorem toFun_pow {K : Type u} [Field K] [Algebra k K] (w : SeminormPoint vk K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simpa using w.one
  | succ n ih => rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, ih, pow_succ]

theorem isRestriction_unique {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'} {u : SeminormPoint vk K'}
    {w w' : SeminormPoint vk K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' := by
  have e1 : w.R = w'.R := h.1.trans h'.1.symm
  have e2 : w.v = w'.v := funext fun f => (h.2 f).trans (h'.2 f).symm
  cases w; cases w'; simp only at e1 e2; subst e1; subst e2; rfl

section
variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ}

theorem isStableIdeal_pullbackIdeal (Fm : CubeFamilyProperties vk) (hc : IsCubeInOneVariable A B i μ N) {J : IdealSheaf vk A.K} (hJ : A.IsStableIdeal J) : B.IsStableIdeal (pullbackIdeal i A.variety J) :=
  (Fm.cube_properties A B i Unit _ _ hc).2.2.2.1 J hJ

theorem isStableIdeal_cubeVariable (Fm : CubeFamilyProperties vk) (hc : IsCubeInOneVariable A B i μ N) : B.IsStableIdeal (principalIdeal μ) :=
  ((Fm.cube_properties A B i Unit _ _ hc).2.2.2.2.2.1 ()).1

theorem cubeVariable_mem_monomials (Fm : CubeFamilyProperties vk) (hc : IsCubeInOneVariable A B i μ N) : ∀ R' ∈ B.variety, μ ∈ monomials B.F.π R' :=
  ((Fm.cube_properties A B i Unit _ _ hc).2.2.2.2.2.1 ()).2

theorem isStableIdeal_mul (C : LogTaylorCalculus vk) {F : LocalizedFrame vk} {a b : IdealSheaf vk F.K} (ha : F.IsStableIdeal a) (hb : F.IsStableIdeal b) : F.IsStableIdeal (idealMul a b) :=
  ((C.see.st F).2.2 a b ha hb).1
theorem isStableIdeal_idealAdd (C : LogTaylorCalculus vk) {F : LocalizedFrame vk} {a b : IdealSheaf vk F.K} (ha : F.IsStableIdeal a) (hb : F.IsStableIdeal b) : F.IsStableIdeal (idealAdd a b) :=
  ((C.see.st F).2.2 a b ha hb).2.1
theorem isStableIdeal_idealPow (C : LogTaylorCalculus vk) {F : LocalizedFrame vk} {a : IdealSheaf vk F.K} (ha : F.IsStableIdeal a) (n : ℕ) : F.IsStableIdeal (idealPow a n) :=
  ((C.see.st F).2.2 a a ha ha).2.2 n

theorem isStableIdeal_cubeVariable_pow (C : LogTaylorCalculus vk) (Fm : CubeFamilyProperties vk) (hc : IsCubeInOneVariable A B i μ N) (M : ℕ) : B.IsStableIdeal (principalIdeal (μ ^ M)) := by
  rw [principalIdeal_pow]; exact isStableIdeal_idealPow C (isStableIdeal_cubeVariable Fm hc) M

theorem isStableIdeal_wallIdeal (C : LogTaylorCalculus vk) (Fm : CubeFamilyProperties vk) (hc : IsCubeInOneVariable A B i μ N) (M : ℕ) {a b : IdealSheaf vk A.K} (ha : A.IsStableIdeal a)
    (hb : A.IsStableIdeal b) : B.IsStableIdeal (levelIdeal i A.variety μ M a b) :=
  isStableIdeal_idealAdd C (isStableIdeal_mul C (isStableIdeal_cubeVariable_pow C Fm hc M) (isStableIdeal_pullbackIdeal Fm hc hb)) (isStableIdeal_pullbackIdeal Fm hc ha)

theorem idealNorm_pullbackIdeal (Fm : CubeFamilyProperties vk) (hc : IsCubeInOneVariable A B i μ N) {u : B.Point} {w : A.Point} (hu : u ∈ B.F.tube B.variety)
    (hr : IsRestriction i u w) {J : IdealSheaf vk A.K} (hJ : IsCoherentIdealSheaf A.variety J) : B.idealNorm (pullbackIdeal i A.variety J) u = A.idealNorm J w := by
  obtain ⟨w', -, hr', -, hn, -⟩ := (Fm.cube_properties A B i Unit _ _ hc).2.2.2.2.2.2.1 u hu
  obtain rfl := isRestriction_unique hr hr'
  exact hn J hJ

theorem principalIdeal_isPrincipalAtPoint {F : LocalizedFrame vk} {s : IdealSheaf vk F.K} {u : F.Point} {R : Subalgebra vk.integer F.K} (h : IsCenterOnModel F.F s u R) (f : F.K) :
    IsPrincipalAtCenter F.F s (principalIdeal f) u := by
  obtain ⟨R₀, h0, hd⟩ := exists_dominates_of_mem_normalizedBlowup h.1
  exact ⟨R, h, f, pullback_principalIdeal h0 hd f⟩

theorem boundsIdealAt_principalIdeal (C : LogTaylorCalculus vk) {F : LocalizedFrame vk} {s : IdealSheaf vk F.K} (hs : F.IsStableIdeal s) {f : F.K} (hf : F.IsStableIdeal (principalIdeal f)) {u : F.Point}
    (hu : u ∈ F.F.tube F.variety) (hg : HasLogCoordinatesAtCenter F.F s u) : F.BoundsIdealAt s (principalIdeal f) u := by
  obtain ⟨R, hR, -⟩ := id hg
  exact C.cn.pr_see F.pp hs.1 hf.1 hu hg (principalIdeal_isPrincipalAtPoint hR f)

theorem boundsIdealAt_cubeVariable_pow (C : LogTaylorCalculus vk) (Fm : CubeFamilyProperties vk) (hc : IsCubeInOneVariable A B i μ N) {M : ℕ} (hM : 0 < M) {s : IdealSheaf vk B.K}
    (hs : B.IsStableIdeal s) {u : B.Point} (hu : u ∈ B.F.tube B.variety) (hg : HasLogCoordinatesAtCenter B.F s u) : B.BoundsIdealAt s (principalIdeal (μ ^ M)) u := by
  rw [principalIdeal_pow]
  exact ((C.see.ops B s _ _ hs.1 (isStableIdeal_cubeVariable Fm hc).1 (isStableIdeal_cubeVariable Fm hc).1 u hu).2.2.1 M hM).2 (boundsIdealAt_principalIdeal C hs (isStableIdeal_cubeVariable Fm hc) hu hg)

theorem boundsIdealAt_wallIdeal (C : LogTaylorCalculus vk) (Fm : CubeFamilyProperties vk) (hc : IsCubeInOneVariable A B i μ N) {M : ℕ} (hM : 0 < M) {a b : IdealSheaf vk A.K}
    (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) {s : IdealSheaf vk B.K} (hs : B.IsStableIdeal s) {u : B.Point} (hu : u ∈ B.F.tube B.variety)
    (h1 : B.BoundsIdealAt s (pullbackIdeal i A.variety a) u) (h2 : B.BoundsIdealAt s (pullbackIdeal i A.variety b) u) :
    B.BoundsIdealAt s (levelIdeal i A.variety μ M a b) u ∧
      B.BoundsIdealAt s (idealMul (pullbackIdeal i A.variety a) (idealMul (pullbackIdeal i A.variety b) (levelIdeal i A.variety μ M a b))) u := by
  have qa := (isStableIdeal_pullbackIdeal Fm hc ha).1
  have qb := (isStableIdeal_pullbackIdeal Fm hc hb).1
  have qm := (isStableIdeal_cubeVariable_pow C Fm hc M).1
  have qw := (isStableIdeal_wallIdeal C Fm hc M ha hb).1
  have qmb := (isStableIdeal_mul C (isStableIdeal_cubeVariable_pow C Fm hc M) (isStableIdeal_pullbackIdeal Fm hc hb)).1
  have hg : HasLogCoordinatesAtCenter B.F s u := (C.see.ops B s _ _ hs.1 qa qa u hu).2.2.2.2.1 h1
  have hm := boundsIdealAt_cubeVariable_pow C Fm hc hM hs hu hg
  have hmb : B.BoundsIdealAt s (idealMul (principalIdeal (μ ^ M)) (pullbackIdeal i A.variety b)) u := (C.see.ops B s _ _ hs.1 qm qb u hu).1.2 ⟨hm, h2⟩
  have hw : B.BoundsIdealAt s (levelIdeal i A.variety μ M a b) u := (C.see.ops B s _ _ hs.1 qmb qa u hu).2.1 hmb h1
  refine ⟨hw, (C.see.ops B s _ _ hs.1 qa (isStableIdeal_mul C (isStableIdeal_pullbackIdeal Fm hc hb) (isStableIdeal_wallIdeal C Fm hc M ha hb)).1 u hu).1.2
    ⟨h1, (C.see.ops B s _ _ hs.1 qb qw u hu).1.2 ⟨h2, hw⟩⟩⟩
end
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsSimultaneousSlices
