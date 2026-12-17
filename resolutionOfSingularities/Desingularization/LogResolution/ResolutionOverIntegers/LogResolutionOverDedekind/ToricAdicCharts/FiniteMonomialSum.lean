import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.UnitClassSumOfChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.TensorQuotientUniformizerPow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricResolutionOfFlatSpreadAndToricLift
universe u
open scoped TensorProduct BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricTensorChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricBaseChange Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] {p : ℕ} {A : Subalgebra Λ K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ} (T : ToricAdicChart p A Q e α β) {Q' : AddSubmonoid (Fin r → ℤ)}
  (hQ : Q ≤ Q')

def IsFiniteMonomialSum (z : ToricTensor T hQ) : Prop :=
  ∃ c : Q' →₀ A, z = c.sum (fun q a => includeMonoidAlgebra T hQ (AddMonoidAlgebra.single q 1) * includeChart T hQ a)

theorem isFiniteMonomialSum_add {x y : ToricTensor T hQ} (hx : IsFiniteMonomialSum T hQ x) (hy : IsFiniteMonomialSum T hQ y) : IsFiniteMonomialSum T hQ (x + y) := by
  classical
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨d, rfl⟩ := hy
  refine ⟨c + d, ?_⟩
  rw [Finsupp.sum_add_index' (fun q => by rw [map_zero, mul_zero]) (fun q a b => by rw [map_add, mul_add])]

theorem isFiniteMonomialSum_single_mul (q : Q') (a : A) : IsFiniteMonomialSum T hQ (includeMonoidAlgebra T hQ (AddMonoidAlgebra.single q 1) * includeChart T hQ a) := by
  classical
  refine ⟨Finsupp.single q a, ?_⟩
  rw [Finsupp.sum_single_index (by rw [map_zero, mul_zero])]

theorem isFiniteMonomialSum (z : ToricTensor T hQ) : IsFiniteMonomialSum T hQ z := by
  classical
  induction z using toricTensor_induction_on T hQ with
  | h0 => exact ⟨0, by rw [Finsupp.sum_zero_index]⟩
  | hadd x y hx hy => exact isFiniteMonomialSum_add T hQ hx hy
  | hm m a =>
    induction m using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero, zero_mul]; exact ⟨0, by rw [Finsupp.sum_zero_index]⟩
    | add f g hf hg => rw [map_add, add_mul]; exact isFiniteMonomialSum_add T hQ hf hg
    | single q c =>
      rw [includeMonoidAlgebra_single_eq_mul_includeChart, mul_assoc, ← map_mul]
      exact isFiniteMonomialSum_single_mul T hQ q _

theorem toField_mem_adjoin {A' : Subalgebra Λ K} (hA' : A' = Algebra.adjoin Λ ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}))
    (z : ToricTensor T hQ) : toField T hQ z ∈ A' := by
  subst hA'
  induction z using toricTensor_induction_on T hQ with
  | h0 => rw [map_zero]; exact Subalgebra.zero_mem _
  | hadd x y hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | hm m a =>
    rw [map_mul, toField_includeMonoidAlgebra, toField_includeChart]
    refine Subalgebra.mul_mem _ ?_ (Algebra.subset_adjoin (Or.inl a.2))
    induction m using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact Subalgebra.zero_mem _
    | add f g hf hg => rw [map_add]; exact Subalgebra.add_mem _ hf hg
    | single q b =>
      exact monoidAlgebraLift_single_mem _ _ q b (by rw [monomialHomToField_apply]; exact Algebra.subset_adjoin (Or.inr ⟨q, q.2, rfl⟩))

end

theorem adjoinToricMonoidRelationsCompatible (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : AdjoinToricMonoidRelationsCompatible Λ := by
  intro p _ κ _ _ red ee mm sb t ph hB K _ _ _ A r Q Q' e α β hpu T hQ'T hQQ' A' hA' P' hP' hαP W _ _ θ χ hc hnz s a hrel
  classical
  let x : ToricTensor T hQQ' := ∑ q ∈ s, includeMonoidAlgebra T hQQ' (AddMonoidAlgebra.single q 1) * includeChart T hQQ' (a q)
  have hmu : toField T hQQ' x = 0 := by
    rw [map_sum, ← hrel]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [map_mul, toField_includeMonoidAlgebra, toField_includeChart, monoidAlgebraLift_single, monomialHomToField_apply]
  obtain ⟨y, hy⟩ := exists_one_sub_mul_uniformizerMonomial_mul_eq_zero T hQQ' hQ'T (toricFPairFlatOverMonoidAlgebra Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement.{u}) adicCompletionNoetherian.{u}
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtaleOfRelativelyPerfect.{u, u} p) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.CompletionRelativelyPerfect.adicCompletionIsRelPerf.{u} p) Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtale_of_formallyEtale_mod_nilpotent.{u, u, u} x hmu
  let L : ToricTensor T hQQ' →+* W := lift T hQQ' (monoidAlgebraLift χ) θ (fun q => by
    rw [monoidAlgebraLift_single]; exact hc q q.2 _)
  have hLx : L x = ∑ q ∈ s, χ (Multiplicative.ofAdd q) * θ (a q) := by
    rw [map_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [map_mul, lift_includeMonoidAlgebra, lift_includeChart, monoidAlgebraLift_single]
  set tt : ToricTensor T hQQ' := 1 - y * uniformizerMonomial T hQQ' with htt
  have hLt : L tt ≠ 0 := by
    obtain ⟨c, hc'⟩ := isFiniteMonomialSum T hQQ' tt
    have hmt : toField T hQQ' tt = ∑ q ∈ c.support, unitMonomial e (q : Fin r → ℤ) * (c q : K) := by
      rw [hc', Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [map_mul, toField_includeMonoidAlgebra, toField_includeChart, monoidAlgebraLift_single, monomialHomToField_apply]
    have hLt' : L tt = ∑ q ∈ c.support, χ (Multiplicative.ofAdd q) * θ (c q) := by
      rw [hc', Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [map_mul, lift_includeMonoidAlgebra, lift_includeChart, monoidAlgebraLift_single]
    rw [hLt']
    refine hnz c.support c ?_
    rw [← hmt]
    have hyA := toField_mem_adjoin T hQQ' hA' y
    have hαA : unitMonomial e α ∈ A' := by
      rw [hA']; exact Algebra.subset_adjoin (Or.inl (T.emem α T.αmem))
    have hαP' : (⟨unitMonomial e α, hαA⟩ : A') ∈ P' := by
      by_contra hn
      exact hαP.2 ((UnitFace.isUnitIn_localizationAt_iff hP' ⟨unitMonomial e α, hαA⟩).2 hn)
    have e1 : toField T hQQ' tt = ((1 - ⟨toField T hQQ' y, hyA⟩ * ⟨unitMonomial e α, hαA⟩ : A') : K) := by
      rw [htt, map_sub, map_one, map_mul, uniformizerMonomial, toField_includeChart]; rfl
    rw [e1, UnitFace.isUnitIn_localizationAt_iff hP']
    intro hmem
    have h1 : (1 : A') ∈ P' := by
      have := P'.add_mem hmem (P'.mul_mem_left ⟨toField T hQQ' y, hyA⟩ hαP')
      rwa [sub_add_cancel] at this
    exact hP'.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have h0 : L tt * L x = 0 := by rw [← map_mul, hy, map_zero]
  rw [← hLx]
  exact (mul_eq_zero.mp h0).resolve_left hLt

theorem unitClassSumNotMemNonunitMonomialIdeal_of_chartMonomialProperties {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] (hM : ChartMonomialProperties Λ) : UnitClassSumNotMemNonunitMonomialIdeal Λ :=
  unitClassSumNotMemNonunitMonomialIdeal_of_adjoinToricMonoidRelationsCompatible hM (adjoinToricMonoidRelationsCompatible Λ)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricTensorChart
