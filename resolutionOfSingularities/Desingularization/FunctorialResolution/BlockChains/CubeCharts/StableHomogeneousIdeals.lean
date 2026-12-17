import Desingularization.SemistableReduction.CubeCharts.StableHomogeneousIdeals
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.CubeUniformizerIdeal
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isStable_principalIdeal_prod (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {α : Type} (s : Finset α) (w : α → A.K) (h : ∀ a, A.IsStable (principalIdeal (w a))) :
    A.IsStable (principalIdeal (∏ a ∈ s, w a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : principalIdeal (k := k) (∏ a ∈ (∅ : Finset α), w a) = A.unitIdeal := by funext R; simp [principalIdeal, spanIn_singleton_one]
    rw [e]; exact (C.see.st A).1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← principalIdeal_mul]
    exact ((C.see.st A).2.2 _ _ (h a) ih).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isStable_principalIdeal_pow (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (x : A.K) (h : A.IsStable (principalIdeal x)) (n : ℕ) : A.IsStable (principalIdeal (x ^ n)) := by
  have hh := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isStable_principalIdeal_prod C A (Finset.range n) (fun _ => x) (fun _ => h)
  simpa using hh

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isStable_listProdIdeal (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (l : List (Desingularization.LogRegularModels.IdealSheaf k A.K)) (h : ∀ I ∈ l, A.IsStable I) :
    A.IsStable (listProdIdeal l) := by
  induction l with
  | nil => exact (hC.see.st A).1
  | cons I l ih =>
    exact (((hC.see.st A).2.2 I (listProdIdeal l) (h I (by simp)) (ih fun J hJ => h J (by simp [hJ])))).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isPrincipalAt_of_listProdIdeal (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {s : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) {R : Subalgebra k A.K}
    (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s) (l : List (Desingularization.LogRegularModels.IdealSheaf k A.K)) (h : ∀ I ∈ l, A.IsStable I)
    (hp : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space (listProdIdeal l)) R) : ∀ I ∈ l, IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space I) R := by
  induction l with
  | nil => simp
  | cons I l ih =>
    have hl : ∀ J ∈ l, A.IsStable J := fun J hJ => h J (by simp [hJ])
    have hh := (hC.cn.pr_mul (F := A.F) hs (h I (by simp)).1 (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isStable_listProdIdeal hC A l hl).1 hR).1 hp
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hJ
    · exact hh.1
    · exact ih hl hh.2 J hJ

noncomputable def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.monomial {B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {ι : Type} [Fintype ι] (v : ι → B.K) (d : ι → ℕ) : B.K := ∏ b, v b ^ d b

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.homogeneousIdeal_singleton (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (d : ι → ℕ)
    (J : (ι → ℕ) → Desingularization.LogRegularModels.IdealSheaf k A.K) :
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A B i v {d} J = mulIdeal (pullAlong i A.space (J d)) (principalIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.monomial v d)) := by
  funext R
  rw [mulIdeal_principalIdeal]
  unfold _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.monomial
  simp

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.homogeneousIdeal_insert (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (d : ι → ℕ)
    (D : Finset (ι → ℕ)) (J : (ι → ℕ) → Desingularization.LogRegularModels.IdealSheaf k A.K) [DecidableEq (ι → ℕ)] :
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A B i v (insert d D) J = addIdeal (mulIdeal (pullAlong i A.space (J d)) (principalIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.monomial v d))) (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A B i v D J) := by
  funext R
  unfold addIdeal
  rw [mulIdeal_principalIdeal]
  unfold _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.monomial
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

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isStable_homogeneousIdeal (hFL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι κ : Type} [Fintype ι] [Fintype κ]
    {w : κ → B.K} {N : κ → ℕ} (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i w N) (v : ι → B.K) (hv : ∀ b, ∃ a, v b = w a)
    (D : Finset (ι → ℕ)) (hD : D.Nonempty) (J : (ι → ℕ) → Desingularization.LogRegularModels.IdealSheaf k A.K) (hJ : ∀ d, A.IsStable (J d)) :
    B.IsStable (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A B i v D J) := by
  classical
  have hCF := hFL.cubeProperties A B i κ w N hc
  have hm : ∀ d, B.IsStable (mulIdeal (pullAlong i A.space (J d)) (principalIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.monomial v d))) := by
    intro d
    refine ((hC.see.st B).2.2 _ _ (hCF.2.2.2.1 _ (hJ d)) ?_).1
    unfold _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.monomial
    refine _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isStable_principalIdeal_prod hC B _ _ (fun b => _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isStable_principalIdeal_pow hC B _ ?_ _)
    obtain ⟨a, ha⟩ := hv b
    rw [ha]; exact (hCF.2.2.2.2.2.1 a).1
  induction D using Finset.induction_on with
  | empty => exact absurd hD Finset.not_nonempty_empty
  | insert d D hd ih =>
    rcases D.eq_empty_or_nonempty with rfl | hne
    · rw [show (insert d (∅ : Finset (ι → ℕ))) = {d} from rfl, _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.homogeneousIdeal_singleton]; exact hm d
    · rw [_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.homogeneousIdeal_insert]; exact ((hC.see.st B).2.2 _ _ (hm d) (ih hne)).2.1
end
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
