import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.CubeCharts.CubeChartProperties
import Desingularization.SemistableReduction.SeriesFamilies.CubeChartDefs
import Desingularization.SemistableReduction.CubeCharts.CubeUniformizerIdeal
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem spanIn_mul_singleton (S : Subalgebra k K) (x y : K) :
    Desingularization.LogRegularModels.spanIn S {f | ∃ a ∈ Desingularization.LogRegularModels.spanIn S {x}, ∃ b ∈ Desingularization.LogRegularModels.spanIn S {y}, f = a * b} = Desingularization.LogRegularModels.spanIn S {x * y} := by
  apply le_antisymm
  · unfold Desingularization.LogRegularModels.spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 ha
    obtain ⟨r', hr', rfl⟩ := mem_spanIn_singleton_iff.1 hb
    have e : r * x * (r' * y) = r * r' * (x * y) := by ring
    rw [e]
    exact mem_spanIn_singleton_iff.2 ⟨r * r', S.mul_mem hr hr', rfl⟩
  · unfold Desingularization.LogRegularModels.spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨x, mem_spanIn_singleton_iff.2 ⟨1, S.one_mem, by simp⟩, y,
      mem_spanIn_singleton_iff.2 ⟨1, S.one_mem, by simp⟩, rfl⟩

theorem principalIdeal_mul (f g : K) : mulIdeal (principalIdeal (k := k) f) (principalIdeal g) = principalIdeal (f * g) := by
  funext R; exact spanIn_mul_singleton R f g

theorem spanIn_singleton_one (R : Subalgebra k K) : Desingularization.LogRegularModels.spanIn R {(1 : K)} = (R : Set K) := by
  ext x; rw [mem_spanIn_singleton_iff]; simp

theorem mulIdeal_principalIdeal (I : Desingularization.LogRegularModels.IdealSheaf k K) (m : K) (R : Subalgebra k K) :
    mulIdeal I (principalIdeal m) R = Desingularization.LogRegularModels.spanIn R ((fun g => g * m) '' I R) := by
  apply le_antisymm
  · unfold mulIdeal Desingularization.LogRegularModels.spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hb
    have e : a * (r * m) = (⟨r, hr⟩ : R) • (a * m) := by show _ = r * (a * m); ring
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  · unfold mulIdeal Desingularization.LogRegularModels.spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact Submodule.subset_span ⟨a, ha, m, mem_spanIn_singleton_iff.2 ⟨1, R.one_mem, by simp⟩, rfl⟩

theorem spanIn_union_spanIn (R : Subalgebra k K) (S T : Set K) :
    Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R S ∪ Desingularization.LogRegularModels.spanIn R T) = Desingularization.LogRegularModels.spanIn R (S ∪ T) := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_union, Submodule.span_union, Submodule.span_span, Submodule.span_span]

def listProdIdeal : List (Desingularization.LogRegularModels.IdealSheaf k K) → Desingularization.LogRegularModels.IdealSheaf k K
  | [] => fun R => (R : Set K)
  | I :: l => mulIdeal I (listProdIdeal l)
end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem isStable_principalIdeal_prod (C : NormCalculus k) (A : LocalizedFrame k) {α : Type} (s : Finset α) (w : α → A.K) (h : ∀ a, A.IsStable (principalIdeal (w a))) :
    A.IsStable (principalIdeal (∏ a ∈ s, w a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : principalIdeal (k := k) (∏ a ∈ (∅ : Finset α), w a) = A.unitIdeal := by funext R; simp [principalIdeal, spanIn_singleton_one]
    rw [e]; exact (C.see.st A).1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← principalIdeal_mul]
    exact ((C.see.st A).2.2 _ _ (h a) ih).1

theorem isStable_principalIdeal_pow (C : NormCalculus k) (A : LocalizedFrame k) (x : A.K) (h : A.IsStable (principalIdeal x)) (n : ℕ) : A.IsStable (principalIdeal (x ^ n)) := by
  have hh := isStable_principalIdeal_prod C A (Finset.range n) (fun _ => x) (fun _ => h)
  simpa using hh

theorem isStable_listProdIdeal (hC : NormCalculus k) (A : LocalizedFrame k) (l : List (Desingularization.LogRegularModels.IdealSheaf k A.K)) (h : ∀ I ∈ l, A.IsStable I) :
    A.IsStable (listProdIdeal l) := by
  induction l with
  | nil => exact (hC.see.st A).1
  | cons I l ih =>
    exact (((hC.see.st A).2.2 I (listProdIdeal l) (h I (by simp)) (ih fun J hJ => h J (by simp [hJ])))).1

theorem isPrincipalAt_of_listProdIdeal (hC : NormCalculus k) (A : LocalizedFrame k) {s : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) {R : Subalgebra k A.K}
    (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s) (l : List (Desingularization.LogRegularModels.IdealSheaf k A.K)) (h : ∀ I ∈ l, A.IsStable I)
    (hp : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space (listProdIdeal l)) R) : ∀ I ∈ l, IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space I) R := by
  induction l with
  | nil => simp
  | cons I l ih =>
    have hl : ∀ J ∈ l, A.IsStable J := fun J hJ => h J (by simp [hJ])
    have hh := (hC.cn.pr_mul (F := A.F) hs (h I (by simp)).1 (isStable_listProdIdeal hC A l hl).1 hR).1 hp
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hJ
    · exact hh.1
    · exact ih hl hh.2 J hJ

noncomputable def monomial {B : LocalizedFrame k} {ι : Type} [Fintype ι] (v : ι → B.K) (d : ι → ℕ) : B.K := ∏ b, v b ^ d b

theorem homogeneousIdeal_singleton (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (d : ι → ℕ)
    (J : (ι → ℕ) → Desingularization.LogRegularModels.IdealSheaf k A.K) :
    homogeneousIdeal A B i v {d} J = mulIdeal (pullAlong i A.space (J d)) (principalIdeal (monomial v d)) := by
  funext R
  rw [mulIdeal_principalIdeal]
  unfold homogeneousIdeal monomial
  simp

theorem homogeneousIdeal_insert (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (d : ι → ℕ)
    (D : Finset (ι → ℕ)) (J : (ι → ℕ) → Desingularization.LogRegularModels.IdealSheaf k A.K) [DecidableEq (ι → ℕ)] :
    homogeneousIdeal A B i v (insert d D) J = addIdeal (mulIdeal (pullAlong i A.space (J d)) (principalIdeal (monomial v d))) (homogeneousIdeal A B i v D J) := by
  funext R
  unfold addIdeal
  rw [mulIdeal_principalIdeal]
  unfold homogeneousIdeal monomial
  rw [spanIn_union_spanIn]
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

theorem isStable_homogeneousIdeal (hFL : CubeTorusBallProperties k) (hC : NormCalculus k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι κ : Type} [Fintype ι] [Fintype κ]
    {w : κ → B.K} {N : κ → ℕ} (hc : IsCube A B i w N) (v : ι → B.K) (hv : ∀ b, ∃ a, v b = w a)
    (D : Finset (ι → ℕ)) (hD : D.Nonempty) (J : (ι → ℕ) → Desingularization.LogRegularModels.IdealSheaf k A.K) (hJ : ∀ d, A.IsStable (J d)) :
    B.IsStable (homogeneousIdeal A B i v D J) := by
  classical
  have hCF := hFL.cubeProperties A B i κ w N hc
  have hm : ∀ d, B.IsStable (mulIdeal (pullAlong i A.space (J d)) (principalIdeal (monomial v d))) := by
    intro d
    refine ((hC.see.st B).2.2 _ _ (hCF.2.2.2.1 _ (hJ d)) ?_).1
    unfold monomial
    refine isStable_principalIdeal_prod hC B _ _ (fun b => isStable_principalIdeal_pow hC B _ ?_ _)
    obtain ⟨a, ha⟩ := hv b
    rw [ha]; exact (hCF.2.2.2.2.2.1 a).1
  induction D using Finset.induction_on with
  | empty => exact absurd hD Finset.not_nonempty_empty
  | insert d D hd ih =>
    rcases D.eq_empty_or_nonempty with rfl | hne
    · rw [show (insert d (∅ : Finset (ι → ℕ))) = {d} from rfl, homogeneousIdeal_singleton]; exact hm d
    · rw [homogeneousIdeal_insert]; exact ((hC.see.st B).2.2 _ _ (hm d) (ih hne)).2.1
end
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
