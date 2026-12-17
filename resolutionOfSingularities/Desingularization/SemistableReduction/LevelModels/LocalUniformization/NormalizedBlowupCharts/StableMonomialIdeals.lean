import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.GaussPointCubeHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.CenterUnderCubePoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCenterOfGaussPointOnCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem span_mul_span_singleton (S : Subalgebra vk.integer K) (x y : K) :
    span S {f | ∃ a ∈ span S {x}, ∃ b ∈ span S {y}, f = a * b} = span S {x * y} := by
  apply le_antisymm
  · unfold span
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_span_singleton.1 ha
    obtain ⟨r', hr', rfl⟩ := mem_span_singleton.1 hb
    have : r * x * (r' * y) = r * r' * (x * y) := by ring
    rw [this]
    exact mem_span_singleton.2 ⟨r * r', S.mul_mem hr hr', rfl⟩
  · unfold span
    rw [SetLike.coe_subset_coe, Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨x, mem_span_singleton.2 ⟨1, S.one_mem, by simp⟩, y,
      mem_span_singleton.2 ⟨1, S.one_mem, by simp⟩, rfl⟩

theorem principalIdeal_mul (f g : K) : idealMul (principalIdeal (vk := vk) f) (principalIdeal g) = principalIdeal (f * g) := by
  funext R; exact span_mul_span_singleton R f g

theorem span_singleton_one (R : Subalgebra vk.integer K) : span R {(1 : K)} = (R : Set K) := by
  ext x; rw [mem_span_singleton]; simp

theorem idealMul_principalIdeal (I : IdealSheaf vk K) (m : K) (R : Subalgebra vk.integer K) :
    idealMul I (principalIdeal m) R = span R ((fun g => g * m) '' I R) := by
  apply le_antisymm
  · unfold idealMul span
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_span_singleton.1 hb
    have : a * (r * m) = (⟨r, hr⟩ : R) • (a * m) := by show _ = r * (a * m); ring
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  · unfold idealMul span
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact Submodule.subset_span ⟨a, ha, m, mem_span_singleton.2 ⟨1, R.one_mem, by simp⟩, rfl⟩

theorem span_union_span (R : Subalgebra vk.integer K) (S T : Set K) :
    span R (span R S ∪ span R T) = span R (S ∪ T) := by
  unfold span
  rw [Submodule.span_union, Submodule.span_union, Submodule.span_span, Submodule.span_span]

def idealListProd : List (IdealSheaf vk K) → IdealSheaf vk K
  | [] => fun R => (R : Set K)
  | I :: l => idealMul I (idealListProd l)
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isStableIdeal_principalIdeal_prod (C : LogTaylorCalculus vk) (A : LocalizedFrame vk) {α : Type} (s : Finset α) (w : α → A.K) (h : ∀ a, A.IsStableIdeal (principalIdeal (w a))) :
    A.IsStableIdeal (principalIdeal (∏ a ∈ s, w a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : principalIdeal (k := k) (∏ a ∈ (∅ : Finset α), w a) = A.unitIdeal := by funext R; simp [principalIdeal, span_singleton_one]
    rw [this]; exact (C.see.st A).1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← principalIdeal_mul]
    exact ((C.see.st A).2.2 _ _ (h a) ih).1

theorem isStableIdeal_principalIdeal_pow (C : LogTaylorCalculus vk) (A : LocalizedFrame vk) (x : A.K) (h : A.IsStableIdeal (principalIdeal x)) (n : ℕ) : A.IsStableIdeal (principalIdeal (x ^ n)) := by
  have := isStableIdeal_principalIdeal_prod C A (Finset.range n) (fun _ => x) (fun _ => h)
  simpa using this

theorem isStableIdeal_idealListProd (hC : LogTaylorCalculus vk) (A : LocalizedFrame vk) (l : List (IdealSheaf vk A.K)) (h : ∀ I ∈ l, A.IsStableIdeal I) :
    A.IsStableIdeal (idealListProd l) := by
  induction l with
  | nil => exact (hC.see.st A).1
  | cons I l ih =>
    exact (((hC.see.st A).2.2 I (idealListProd l) (h I (by simp)) (ih fun J hJ => h J (by simp [hJ])))).1

theorem isPrincipalAt_of_isPrincipalAt_idealListProd (hC : LogTaylorCalculus vk) (A : LocalizedFrame vk) {s : IdealSheaf vk A.K} (hs : A.F.IsAdmissibleIdeal A.variety s) {R : Subalgebra vk.integer A.K}
    (hR : R ∈ normalizedBlowup A.variety s) (l : List (IdealSheaf vk A.K)) (h : ∀ I ∈ l, A.IsStableIdeal I)
    (hp : IsPrincipalAt (pullback A.variety (idealListProd l)) R) : ∀ I ∈ l, IsPrincipalAt (pullback A.variety I) R := by
  induction l with
  | nil => simp
  | cons I l ih =>
    have hl : ∀ J ∈ l, A.IsStableIdeal J := fun J hJ => h J (by simp [hJ])
    have := (hC.cn.pr_mul (F := A.F) hs (h I (by simp)).1 (isStableIdeal_idealListProd hC A l hl).1 hR).1 hp
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hJ
    · exact this.1
    · exact ih hl this.2 J hJ

noncomputable def monomial {B : LocalizedFrame vk} {ι : Type} [Fintype ι] (v : ι → B.K) (d : ι → ℕ) : B.K := ∏ b, v b ^ d b

theorem monomialIdealSum_singleton (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (d : ι → ℕ)
    (J : (ι → ℕ) → IdealSheaf vk A.K) :
    monomialIdealSum A B i v {d} J = idealMul (pullbackIdeal i A.variety (J d)) (principalIdeal (monomial v d)) := by
  funext R
  rw [idealMul_principalIdeal]
  unfold monomialIdealSum monomial
  simp

theorem monomialIdealSum_insert (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (d : ι → ℕ)
    (D : Finset (ι → ℕ)) (J : (ι → ℕ) → IdealSheaf vk A.K) [DecidableEq (ι → ℕ)] :
    monomialIdealSum A B i v (insert d D) J = idealAdd (idealMul (pullbackIdeal i A.variety (J d)) (principalIdeal (monomial v d))) (monomialIdealSum A B i v D J) := by
  funext R
  unfold idealAdd
  rw [idealMul_principalIdeal]
  unfold monomialIdealSum monomial
  rw [span_union_span]
  congr 1
  ext x
  simp only [Finset.mem_insert, Set.mem_iUnion, Set.mem_union, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨d', hd' | hd', h⟩
    · subst hd'; exact Or.inl h
    · exact Or.inr ⟨d', hd', h⟩
  · rintro (h | ⟨d', hd', h⟩)
    · exact ⟨d, Or.inl rfl, h⟩
    · exact ⟨d', Or.inr hd', h⟩

theorem isStableIdeal_monomialIdealSum (hFL : CubeFamilyProperties vk) (hC : LogTaylorCalculus vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι κ : Type} [Fintype ι] [Fintype κ]
    {w : κ → B.K} {N : κ → ℕ} (hc : IsCube A B i w N) (v : ι → B.K) (hv : ∀ b, ∃ a, v b = w a)
    (D : Finset (ι → ℕ)) (hD : D.Nonempty) (J : (ι → ℕ) → IdealSheaf vk A.K) (hJ : ∀ d, A.IsStableIdeal (J d)) :
    B.IsStableIdeal (monomialIdealSum A B i v D J) := by
  classical
  have hCF := hFL.cube_properties A B i κ w N hc
  have hm : ∀ d, B.IsStableIdeal (idealMul (pullbackIdeal i A.variety (J d)) (principalIdeal (monomial v d))) := by
    intro d
    refine ((hC.see.st B).2.2 _ _ (hCF.2.2.2.1 _ (hJ d)) ?_).1
    unfold monomial
    refine isStableIdeal_principalIdeal_prod hC B _ _ (fun b => isStableIdeal_principalIdeal_pow hC B _ ?_ _)
    obtain ⟨a, ha⟩ := hv b
    rw [ha]; exact (hCF.2.2.2.2.2.1 a).1
  induction D using Finset.induction_on with
  | empty => exact absurd hD Finset.not_nonempty_empty
  | insert d D hd ih =>
    rcases D.eq_empty_or_nonempty with rfl | hne
    · rw [show (insert d (∅ : Finset (ι → ℕ))) = {d} from rfl, monomialIdealSum_singleton]; exact hm d
    · rw [monomialIdealSum_insert]; exact ((hC.see.st B).2.2 _ _ (hm d) (ih hne)).2.1
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCenterOfGaussPointOnCube
