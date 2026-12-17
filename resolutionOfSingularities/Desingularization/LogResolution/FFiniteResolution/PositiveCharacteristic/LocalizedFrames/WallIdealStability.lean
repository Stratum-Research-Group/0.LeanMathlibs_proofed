import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.MonomialsIntegralClosure
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsSimultaneousSlices
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_dominates_of_mem_normalizedBlowup {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K}
    (h : R ∈ normalizedBlowup W J) : ∃ R₀ ∈ W, Dominates R R₀ := by
  obtain ⟨R₀, h0, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R₀, h0, hd⟩

theorem toFun_pow {K : Type u} [Field K] [Algebra k K] (w : SeminormPoint k K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simpa using w.one
  | succ n ih => rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, ih, pow_succ]

theorem isRestriction_unique {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'} {u : SeminormPoint k K'}
    {w w' : SeminormPoint k K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' := by
  have e1 : w.R = w'.R := h.1.trans h'.1.symm
  have e2 : w.v = w'.v := funext fun f => (h.2 f).trans (h'.2 f).symm
  cases w; cases w'; simp only at e1 e2; subst e1; subst e2; rfl

section
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ}

theorem isStable_pullbackIdeal (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i μ N) {J : IdealSheaf k A.K} (hJ : A.IsStable J) : B.IsStable (pullbackIdeal i A.space J) :=
  (Fm.cubeProperties A B i Unit _ _ hc).2.2.2.1 J hJ

theorem isStable_principalIdeal_of_isCubeOneVariable (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i μ N) : B.IsStable (principalIdeal μ) :=
  ((Fm.cubeProperties A B i Unit _ _ hc).2.2.2.2.2.1 ()).1

theorem mem_monomials_of_isCubeOneVariable (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i μ N) : ∀ R' ∈ B.space, μ ∈ monomials B.F.π R' :=
  ((Fm.cubeProperties A B i Unit _ _ hc).2.2.2.2.2.1 ()).2

theorem isStable_mulIdeal (C : OrderCalculus k) {F : LocalizedFrame k} {a b : IdealSheaf k F.K} (ha : F.IsStable a) (hb : F.IsStable b) : F.IsStable (mulIdeal a b) :=
  ((C.see.st F).2.2 a b ha hb).1
theorem isStable_addIdeal (C : OrderCalculus k) {F : LocalizedFrame k} {a b : IdealSheaf k F.K} (ha : F.IsStable a) (hb : F.IsStable b) : F.IsStable (addIdeal a b) :=
  ((C.see.st F).2.2 a b ha hb).2.1
theorem isStable_powIdeal (C : OrderCalculus k) {F : LocalizedFrame k} {a : IdealSheaf k F.K} (ha : F.IsStable a) (n : ℕ) : F.IsStable (powIdeal a n) :=
  ((C.see.st F).2.2 a a ha ha).2.2 n

theorem isStable_principalIdeal_pow_of_isCubeOneVariable (C : OrderCalculus k) (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i μ N) (M : ℕ) : B.IsStable (principalIdeal (μ ^ M)) := by
  rw [principalIdeal_pow]; exact isStable_powIdeal C (isStable_principalIdeal_of_isCubeOneVariable Fm hc) M

theorem isStable_wallIdeal (C : OrderCalculus k) (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i μ N) (M : ℕ) {a b : IdealSheaf k A.K} (ha : A.IsStable a)
    (hb : A.IsStable b) : B.IsStable (wallIdeal i A.space μ M a b) :=
  isStable_addIdeal C (isStable_mulIdeal C (isStable_principalIdeal_pow_of_isCubeOneVariable C Fm hc M) (isStable_pullbackIdeal Fm hc hb)) (isStable_pullbackIdeal Fm hc ha)

theorem idealNorm_pullbackIdeal (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i μ N) {u : B.Point} {w : A.Point} (hu : u ∈ B.F.tube B.space)
    (hr : IsRestriction i u w) {J : IdealSheaf k A.K} (hJ : IsCoherentIdeal A.space J) : B.idealNorm (pullbackIdeal i A.space J) u = A.idealNorm J w := by
  obtain ⟨w', -, hr', -, hn, -⟩ := (Fm.cubeProperties A B i Unit _ _ hc).2.2.2.2.2.2.1 u hu
  obtain rfl := isRestriction_unique hr hr'
  exact hn J hJ

theorem isPrincipalAtCenter_principalIdeal {F : LocalizedFrame k} {s : IdealSheaf k F.K} {u : F.Point} {R : Subalgebra k F.K} (h : IsCenterOnBlowup F.F s u R) (f : F.K) :
    IsPrincipalAtCenter F.F s (principalIdeal f) u := by
  obtain ⟨R₀, h0, hd⟩ := exists_dominates_of_mem_normalizedBlowup h.1
  exact ⟨R, h, f, pullback_principalIdeal h0 hd f⟩

theorem isDominatedAt_principalIdeal (C : OrderCalculus k) {F : LocalizedFrame k} {s : IdealSheaf k F.K} (hs : F.IsStable s) {f : F.K} (hf : F.IsStable (principalIdeal f)) {u : F.Point}
    (hu : u ∈ F.F.tube F.space) (hg : IsLogRegularAtCenter F.F s u) : F.IsDominatedAt s (principalIdeal f) u := by
  obtain ⟨R, hR, -⟩ := id hg
  exact C.cn.pr_see F.pp hs.1 hf.1 hu hg (isPrincipalAtCenter_principalIdeal hR f)

theorem isDominatedAt_principalIdeal_pow_of_isCubeOneVariable (C : OrderCalculus k) (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i μ N) {M : ℕ} (hM : 0 < M) {s : IdealSheaf k B.K}
    (hs : B.IsStable s) {u : B.Point} (hu : u ∈ B.F.tube B.space) (hg : IsLogRegularAtCenter B.F s u) : B.IsDominatedAt s (principalIdeal (μ ^ M)) u := by
  rw [principalIdeal_pow]
  exact ((C.see.ops B s _ _ hs.1 (isStable_principalIdeal_of_isCubeOneVariable Fm hc).1 (isStable_principalIdeal_of_isCubeOneVariable Fm hc).1 u hu).2.2.1 M hM).2 (isDominatedAt_principalIdeal C hs (isStable_principalIdeal_of_isCubeOneVariable Fm hc) hu hg)

theorem isDominatedAt_wallIdeal_of_isDominatedAt_pullbackIdeal (C : OrderCalculus k) (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i μ N) {M : ℕ} (hM : 0 < M) {a b : IdealSheaf k A.K}
    (ha : A.IsStable a) (hb : A.IsStable b) {s : IdealSheaf k B.K} (hs : B.IsStable s) {u : B.Point} (hu : u ∈ B.F.tube B.space)
    (h1 : B.IsDominatedAt s (pullbackIdeal i A.space a) u) (h2 : B.IsDominatedAt s (pullbackIdeal i A.space b) u) :
    B.IsDominatedAt s (wallIdeal i A.space μ M a b) u ∧
      B.IsDominatedAt s (mulIdeal (pullbackIdeal i A.space a) (mulIdeal (pullbackIdeal i A.space b) (wallIdeal i A.space μ M a b))) u := by
  have qa := (isStable_pullbackIdeal Fm hc ha).1
  have qb := (isStable_pullbackIdeal Fm hc hb).1
  have qm := (isStable_principalIdeal_pow_of_isCubeOneVariable C Fm hc M).1
  have qw := (isStable_wallIdeal C Fm hc M ha hb).1
  have qmb := (isStable_mulIdeal C (isStable_principalIdeal_pow_of_isCubeOneVariable C Fm hc M) (isStable_pullbackIdeal Fm hc hb)).1
  have hg : IsLogRegularAtCenter B.F s u := (C.see.ops B s _ _ hs.1 qa qa u hu).2.2.2.2.1 h1
  have hm := isDominatedAt_principalIdeal_pow_of_isCubeOneVariable C Fm hc hM hs hu hg
  have hmb : B.IsDominatedAt s (mulIdeal (principalIdeal (μ ^ M)) (pullbackIdeal i A.space b)) u := (C.see.ops B s _ _ hs.1 qm qb u hu).1.2 ⟨hm, h2⟩
  have hw : B.IsDominatedAt s (wallIdeal i A.space μ M a b) u := (C.see.ops B s _ _ hs.1 qmb qa u hu).2.1 hmb h1
  refine ⟨hw, (C.see.ops B s _ _ hs.1 qa (isStable_mulIdeal C (isStable_pullbackIdeal Fm hc hb) (isStable_wallIdeal C Fm hc M ha hb)).1 u hu).1.2
    ⟨h1, (C.see.ops B s _ _ hs.1 qb qw u hu).1.2 ⟨h2, hw⟩⟩⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsSimultaneousSlices
