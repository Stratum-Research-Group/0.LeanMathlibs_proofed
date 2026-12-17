import Desingularization.WeakFactorization.WallCharts.FromData.LargeDegreeProducts
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts.FromData
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates Desingularization.WeakFactorization Desingularization.WeakFactorization.WallCharts
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {F : GradedExtension k K L} {Wd : Wall F Y I} {R0 : Subalgebra k K}

noncomputable def monomialOf (Tf : Finset L) (β : Tf → ℕ) : L := ∏ t : Tf, (t : L) ^ β t

theorem monomialOf_add (Tf : Finset L) (β β' : Tf → ℕ) : monomialOf Tf (β + β') = monomialOf Tf β * monomialOf Tf β' := by
  unfold monomialOf
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Pi.add_apply, pow_add]

theorem monomialOf_single (Tf : Finset L) [DecidableEq Tf] (t : Tf) : monomialOf Tf (Pi.single t 1) = t := by
  unfold monomialOf
  rw [Finset.prod_eq_single t (fun b _ hb => by rw [Pi.single_eq_of_ne hb, pow_zero]) (fun h => absurd (Finset.mem_univ t) h)]
  rw [Pi.single_eq_same, pow_one]

private theorem hasMuWeight_finset_prod {ι : Type*} (i : K →ₐ[k] L) {μ : L} (hμ : μ ≠ 0) (s : Finset ι) (f : ι → L) (e : ι → ℤ)
    (h : ∀ j ∈ s, Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ (e j) (f j)) :
    Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ (∑ j ∈ s, e j) (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact hasMuWeight_mul i hμ (h a (Finset.mem_insert_self a s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem eq_sum_filter_of_hasMuWeight {ι : Type*} (i : K →ₐ[k] L) {μ : L}
    (ht : Transcendental i.fieldRange μ) (s : Finset ι) (c : ι → L) (d : ι → ℤ)
    (hc : ∀ j, Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ (d j) (c j)) {w : ℤ} {x : L}
    (hx : Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ w x) (hsum : ∑ j ∈ s, c j = x) :
    x = ∑ j ∈ s with d j = w, c j := by
  classical
  have hμ : μ ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  choose g hg using hc
  obtain ⟨g0, hg0⟩ := hx
  have hP : (∑ j ∈ s, AddMonoidAlgebra.single (d j) (g j) : LaurentPolynomial K) = AddMonoidAlgebra.single w g0 := by
    apply Desingularization.SemistableReduction.BallFamilies.LaurentEvaluation.laurentEval_injective i μ hμ ht
    rw [map_sum]
    simp only [Desingularization.SemistableReduction.BallFamilies.LaurentEvaluation.laurentEval_single]
    rw [← hg0, ← hsum]
    exact Finset.sum_congr rfl fun j _ => (hg j).symm
  have hcoef := congrArg (fun P : LaurentPolynomial K => P.coeff w) hP
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.finsetSum_apply, Finsupp.single_apply, if_true] at hcoef
  rw [hg0, Finset.sum_filter, ← hcoef, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rw [hg j, hj]
  · simp

theorem exists_monomial_expansion [Desingularization.PerfectBaseField k] (o : OrbitPoint F Wd R0) : ∃ (Tf : Finset L) (wt : L → ℤ),
    (∀ t ∈ Tf, t ∈ o.chartAlgebra ∧ Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement (wt t) t) ∧ ∀ (w : ℤ) (b : L), b ∈ Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightSubmodule F.embedding F.gradingElement o.localAlgebra w →
      b ∈ Submodule.span (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra) {p | ∃ β : Tf → ℕ, ∑ t, (β t : ℤ) * wt t = w ∧ p = monomialOf Tf β} := by
  classical
  have hμ : F.gradingElement ≠ 0 := by
    intro h0
    exact F.transcendental (h0 ▸ isAlgebraic_zero)
  set A := o.chartAlgebra with hAdef
  obtain ⟨G, hG⟩ := ((Wd.cover.2.1 A o.chartAlgebra_mem_charts).1).1
  have hGA : ∀ g ∈ G, g ∈ A := fun g hg => hG ▸ Algebra.subset_adjoin hg
  choose T hTS hTspan using fun g : G =>
    Submodule.mem_span_finite_of_mem_span (o.chartAlgebra_invariant g (hGA g g.2))
  let Tf : Finset L := Finset.univ.biUnion T
  let wt : L → ℤ := fun t =>
    if h : Desingularization.SemistableReduction.BallFamilies.IsMuHomogeneous F.embedding F.gradingElement t then h.choose else 0
  have hTf : ∀ t ∈ Tf, t ∈ A ∧ Desingularization.SemistableReduction.BallFamilies.IsMuHomogeneous F.embedding F.gradingElement t := by
    intro t ht
    obtain ⟨g, -, hgt⟩ := Finset.mem_biUnion.1 ht
    exact hTS g hgt
  have hwt : ∀ t ∈ Tf, Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement (wt t) t := by
    intro t ht
    have hh := (hTf t ht).2
    simp only [wt, dif_pos hh]
    exact hh.choose_spec
  refine ⟨Tf, wt, fun t ht => ⟨(hTf t ht).1, hwt t ht⟩, ?_⟩
  
  have hle : A ≤ Algebra.adjoin k (Set.range fun t : Tf => (t : L)) := by
    rw [← hG, Algebra.adjoin_le_iff]
    intro g hg
    have hspan := hTspan ⟨g, hg⟩
    refine Algebra.span_le_adjoin k _ (Submodule.span_mono ?_ hspan)
    intro t ht
    exact ⟨⟨t, Finset.mem_biUnion.2 ⟨⟨g, hg⟩, Finset.mem_univ _, ht⟩⟩, rfl⟩
  intro w b hb
  obtain ⟨hbR, hbw⟩ := hb
  obtain ⟨u, hu, a, haA, haw, rfl⟩ := o.exists_eq_unit_mul_of_hasWeight hbR hbw
  have huZ := embedding_mem_invariants o hu.1
  have hsm : F.embedding u * a =
      (⟨F.embedding u, huZ⟩ : Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra) • a := rfl
  rw [hsm]
  refine Submodule.smul_mem _ _ ?_
  have haT := hle haA
  rw [Algebra.adjoin_range_eq_range_aeval] at haT
  obtain ⟨P, hP⟩ := haT
  let d : (Tf →₀ ℕ) → ℤ := fun β => ∑ t, (β t : ℤ) * wt t
  let c : (Tf →₀ ℕ) → L := fun β => algebraMap k L (P.coeff β) * monomialOf Tf β
  have hc : ∀ β, Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement (d β) (c β) := by
    intro β
    have h0 : Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement 0 (algebraMap k L (P.coeff β)) :=
      ⟨algebraMap k K (P.coeff β), by rw [AlgHom.commutes, zpow_zero, mul_one]⟩
    have h1 := hasMuWeight_finset_prod F.embedding hμ Finset.univ (fun t : Tf => (t : L) ^ β t) (fun t => (β t : ℤ) * wt t)
      (fun t _ => hasMuWeight_pow F.embedding hμ (hwt t t.2) (β t))
    have h2 := hasMuWeight_mul F.embedding hμ h0 h1
    rw [zero_add] at h2
    exact h2
  have hsum : ∑ β ∈ P.support, c β = a := by
    rw [← hP]
    change _ = MvPolynomial.aeval (fun t : Tf => (t : L)) P
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    rfl
  rw [eq_sum_filter_of_hasMuWeight F.embedding F.transcendental P.support c d hc haw hsum]
  refine Submodule.sum_mem _ fun β hβ => ?_
  have hdβ : d β = w := (Finset.mem_filter.1 hβ).2
  have hk : algebraMap k L (P.coeff β) ∈ Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra :=
    Subalgebra.algebraMap_mem _ _
  have hcβ : c β = (⟨algebraMap k L (P.coeff β), hk⟩ : Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra) • monomialOf Tf β := rfl
  rw [hcβ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, hdβ, rfl⟩)

end Desingularization.WeakFactorization.WallCharts.FromData
