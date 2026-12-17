import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.CubeCoordinateDataConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.CubeBoundaryIdeal
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem spanIn_mul_spanIn_singleton (S : Subalgebra k K) (x y : K) :
    spanIn S {f | ∃ a ∈ spanIn S {x}, ∃ b ∈ spanIn S {y}, f = a * b} = spanIn S {x * y} := by
  apply le_antisymm
  · unfold spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.1 ha
    obtain ⟨r', hr', rfl⟩ := mem_spanIn_singleton.1 hb
    have e : r * x * (r' * y) = r * r' * (x * y) := by ring
    rw [e]
    exact mem_spanIn_singleton.2 ⟨r * r', S.mul_mem hr hr', rfl⟩
  · unfold spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨x, mem_spanIn_singleton.2 ⟨1, S.one_mem, by simp⟩, y,
      mem_spanIn_singleton.2 ⟨1, S.one_mem, by simp⟩, rfl⟩

theorem mulIdeal_principalIdeal_principalIdeal (f g : K) : mulIdeal (principalIdeal (k := k) f) (principalIdeal g) = principalIdeal (f * g) := by
  funext R
  exact spanIn_mul_spanIn_singleton R f g

theorem spanIn_one (R : Subalgebra k K) : spanIn R {(1 : K)} = (R : Set K) := by
  ext x
  rw [mem_spanIn_singleton]
  simp

theorem mulIdeal_principalIdeal_apply (I : IdealSheaf k K) (m : K) (R : Subalgebra k K) :
    mulIdeal I (principalIdeal m) R = spanIn R ((fun g => g * m) '' I R) := by
  apply le_antisymm
  · unfold mulIdeal spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.1 hb
    have e : a * (r * m) = (⟨r, hr⟩ : R) • (a * m) := by
      show _ = r * (a * m)
      ring
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  · unfold mulIdeal spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact Submodule.subset_span ⟨a, ha, m, mem_spanIn_singleton.2 ⟨1, R.one_mem, by simp⟩, rfl⟩

theorem spanIn_union_spanIn (R : Subalgebra k K) (S T : Set K) :
    spanIn R (spanIn R S ∪ spanIn R T) = spanIn R (S ∪ T) := by
  unfold spanIn
  rw [Submodule.span_union, Submodule.span_union, Submodule.span_span, Submodule.span_span]

def prodIdeal : List (IdealSheaf k K) → IdealSheaf k K
  | [] => fun R => (R : Set K)
  | I :: l => mulIdeal I (prodIdeal l)
end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isStable_principalIdeal_prod (C : OrderCalculus k) (A : LocalizedFrame k) {α : Type} (s : Finset α) (w : α → A.K) (h : ∀ a, A.IsStable (principalIdeal (w a))) :
    A.IsStable (principalIdeal (∏ a ∈ s, w a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : principalIdeal (k := k) (∏ a ∈ (∅ : Finset α), w a) = A.oneIdeal := by
      funext R
      simp [principalIdeal, spanIn_one]
    rw [e]
    exact (C.see.st A).1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← mulIdeal_principalIdeal_principalIdeal]
    exact ((C.see.st A).2.2 _ _ (h a) ih).1

theorem isStable_principalIdeal_pow (C : OrderCalculus k) (A : LocalizedFrame k) (x : A.K) (h : A.IsStable (principalIdeal x)) (n : ℕ) : A.IsStable (principalIdeal (x ^ n)) := by
  have hh := isStable_principalIdeal_prod C A (Finset.range n) (fun _ => x) (fun _ => h)
  simpa using hh

theorem isStable_prodIdeal (hC : OrderCalculus k) (A : LocalizedFrame k) (l : List (IdealSheaf k A.K)) (h : ∀ I ∈ l, A.IsStable I) :
    A.IsStable (prodIdeal l) := by
  induction l with
  | nil => exact (hC.see.st A).1
  | cons I l ih =>
    exact (((hC.see.st A).2.2 I (prodIdeal l) (h I (by simp)) (ih fun J hJ => h J (by simp [hJ])))).1

theorem isPrincipalAt_of_isPrincipalAt_prodIdeal (hC : OrderCalculus k) (A : LocalizedFrame k) {s : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) {R : Subalgebra k A.K}
    (hR : R ∈ normalizedBlowup A.space s) (l : List (IdealSheaf k A.K)) (h : ∀ I ∈ l, A.IsStable I)
    (hp : IsPrincipalAt (pullback A.space (prodIdeal l)) R) : ∀ I ∈ l, IsPrincipalAt (pullback A.space I) R := by
  induction l with
  | nil => simp
  | cons I l ih =>
    have hl : ∀ J ∈ l, A.IsStable J := fun J hJ => h J (by simp [hJ])
    have hh := (hC.cn.pr_mul (F := A.F) hs (h I (by simp)).1 (isStable_prodIdeal hC A l hl).1 hR).1 hp
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hJ
    · exact hh.1
    · exact ih hl hh.2 J hJ

noncomputable def monomial {B : LocalizedFrame k} {ι : Type} [Fintype ι] (v : ι → B.K) (d : ι → ℕ) : B.K := ∏ b, v b ^ d b

theorem monomialIdealSum_singleton (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (d : ι → ℕ)
    (J : (ι → ℕ) → IdealSheaf k A.K) :
    monomialIdealSum A B i v {d} J = mulIdeal (pullbackIdeal i A.space (J d)) (principalIdeal (monomial v d)) := by
  funext R
  rw [mulIdeal_principalIdeal_apply]
  unfold monomialIdealSum monomial
  simp

theorem monomialIdealSum_insert (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (d : ι → ℕ)
    (D : Finset (ι → ℕ)) (J : (ι → ℕ) → IdealSheaf k A.K) [DecidableEq (ι → ℕ)] :
    monomialIdealSum A B i v (insert d D) J = addIdeal (mulIdeal (pullbackIdeal i A.space (J d)) (principalIdeal (monomial v d))) (monomialIdealSum A B i v D J) := by
  funext R
  unfold addIdeal
  rw [mulIdeal_principalIdeal_apply]
  unfold monomialIdealSum monomial
  rw [spanIn_union_spanIn]
  congr 1
  ext x
  simp only [Finset.mem_insert, Set.mem_iUnion, Set.mem_union, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨d', hd' | hd', h⟩
    · subst hd'
      exact Or.inl h
    · exact Or.inr ⟨d', hd', h⟩
  · rintro (h | ⟨d', hd', h⟩)
    · exact ⟨d, Or.inl rfl, h⟩
    · exact ⟨d', Or.inr hd', h⟩

theorem isStable_monomialIdealSum (hFL : FamilyProperties k) (hC : OrderCalculus k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι κ : Type} [Fintype ι] [Fintype κ]
    {w : κ → B.K} {N : κ → ℕ} (hc : IsCube A B i w N) (v : ι → B.K) (hv : ∀ b, ∃ a, v b = w a)
    (D : Finset (ι → ℕ)) (hD : D.Nonempty) (J : (ι → ℕ) → IdealSheaf k A.K) (hJ : ∀ d, A.IsStable (J d)) :
    B.IsStable (monomialIdealSum A B i v D J) := by
  classical
  have hCF := hFL.cubeProperties A B i κ w N hc
  have hm : ∀ d, B.IsStable (mulIdeal (pullbackIdeal i A.space (J d)) (principalIdeal (monomial v d))) := by
    intro d
    refine ((hC.see.st B).2.2 _ _ (hCF.2.2.2.1 _ (hJ d)) ?_).1
    unfold monomial
    refine isStable_principalIdeal_prod hC B _ _ (fun b => isStable_principalIdeal_pow hC B _ ?_ _)
    obtain ⟨a, ha⟩ := hv b
    rw [ha]
    exact (hCF.2.2.2.2.2.1 a).1
  induction D using Finset.induction_on with
  | empty => exact absurd hD Finset.not_nonempty_empty
  | insert d D hd ih =>
    rcases D.eq_empty_or_nonempty with rfl | hne
    · rw [show (insert d (∅ : Finset (ι → ℕ))) = {d} from rfl, monomialIdealSum_singleton]
      exact hm d
    · rw [monomialIdealSum_insert]
      exact ((hC.see.st B).2.2 _ _ (hm d) (ih hne)).2.1
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
