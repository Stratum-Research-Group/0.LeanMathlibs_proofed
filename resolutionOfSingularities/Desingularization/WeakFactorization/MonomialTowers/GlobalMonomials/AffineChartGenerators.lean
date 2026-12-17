import Desingularization.WeakFactorization.MonomialTowers.GlobalMonomials.UnitsOfProducts
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.GlobalMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] [Desingularization.PerfectBaseField k] (H : BirationalAlgebraFacts k)
include H

private theorem isUnitIn_mul_aux {R : Subalgebra k K} {a b : K}
    (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) :
    Desingularization.LogRegularModels.IsUnitIn R (a * b) := by
  unfold Desingularization.LogRegularModels.IsUnitIn at *
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  refine ⟨R.mul_mem ha1 hb1, mul_ne_zero ha2 hb2, ?_⟩
  rw [mul_inv]
  exact R.mul_mem ha3 hb3

private theorem isUnitIn_of_mul_aux {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (hb : b ∈ R)
    (h : Desingularization.LogRegularModels.IsUnitIn R (a * b)) :
    Desingularization.LogRegularModels.IsUnitIn R a ∧ Desingularization.LogRegularModels.IsUnitIn R b := by
  unfold Desingularization.LogRegularModels.IsUnitIn at *
  obtain ⟨-, h2, h3⟩ := h
  have ha0 : a ≠ 0 := left_ne_zero_of_mul h2
  have hb0 : b ≠ 0 := right_ne_zero_of_mul h2
  refine ⟨⟨ha, ha0, ?_⟩, ⟨hb, hb0, ?_⟩⟩
  · have : a⁻¹ = b * (a * b)⁻¹ := by field_simp
    rw [this]; exact R.mul_mem hb h3
  · have : b⁻¹ = a * (a * b)⁻¹ := by field_simp
    rw [this]; exact R.mul_mem ha h3

private theorem exists_common_unit_aux {ι : Type*} {A0 R : Subalgebra k K} (hAR : A0 ≤ R) (s : Finset ι)
    (Q : ι → K → Prop)
    (h : ∀ i ∈ s, ∃ b ∈ A0, Desingularization.LogRegularModels.IsUnitIn R b ∧ Q i b) :
    ∃ f ∈ A0, Desingularization.LogRegularModels.IsUnitIn R f ∧
      ∀ R' : Subalgebra k K, A0 ≤ R' → Desingularization.LogRegularModels.IsUnitIn R' f →
        ∀ i ∈ s, ∃ b, Desingularization.LogRegularModels.IsUnitIn R' b ∧ Q i b := by
  classical
  choose! b hbA hbU hQ using h
  refine ⟨∏ i ∈ s, b i, prod_mem hbA, isUnitIn_prod s b hbU, ?_⟩
  intro R' hR' hf i hi
  exact ⟨b i, isUnitIn_of_prod s b (fun j hj => hR' (hbA j hj)) hf i hi, hQ i hi⟩

private theorem spanIn_subset_iff_aux {R : Subalgebra k K} {S T : Set K} :
    Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T ↔
      S ⊆ Desingularization.LogRegularModels.spanIn R T := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.coe_subset_coe, Submodule.span_le]

private theorem spanIn_subset_radical_aux {R' : Subalgebra k K} {T : Set K} {m : K}
    (hLoc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R')
    (hT : T ⊆ R')
    (hpr : ∃ g, Desingularization.LogRegularModels.spanIn R' T = Desingularization.LogRegularModels.spanIn R' {g})
    (hpow : ∀ t ∈ T, ∃ n, t ^ n ∈ Desingularization.LogRegularModels.spanIn R' {m}) :
    Desingularization.LogRegularModels.spanIn R' T ⊆ Desingularization.LogRegularModels.radical R' {m} := by
  obtain ⟨g, hg⟩ := hpr
  intro x hx
  by_cases hg0 : g = 0
  · rw [hg, hg0] at hx
    unfold Desingularization.LogRegularModels.spanIn at hx
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx
    obtain ⟨a, rfl⟩ := hx
    rw [smul_zero]
    unfold Desingularization.LogRegularModels.radical
    refine ⟨R'.zero_mem, 1, ?_⟩
    rw [pow_one]
    exact (Submodule.span (↥R') {m}).zero_mem
  · obtain ⟨t0, ht0T, -, ht0⟩ := H.subalgebra_spectrum.gen_of_princ hLoc hg0 hg
    rw [ht0] at hx
    obtain ⟨n, hn⟩ := hpow t0 ht0T
    unfold Desingularization.LogRegularModels.spanIn at hx hn
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx
    obtain ⟨a, rfl⟩ := hx
    unfold Desingularization.LogRegularModels.radical
    refine ⟨?_, n, ?_⟩
    · rw [Subalgebra.smul_def]
      exact R'.mul_mem a.2 (hT ht0T)
    · unfold Desingularization.LogRegularModels.spanIn
      rw [smul_pow]
      exact Submodule.smul_mem _ _ hn

theorem exists_affineChart_monomial_generators {X : _root_.Desingularization.LogRegularModels.Model k K} {π F : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hF : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X F) {R : Subalgebra k K}
    (hR : R ∈ X) (hM : _root_.Desingularization.LogRegularModels.IsMonomialIdeal π F R) :
    ∃ (A : Subalgebra k K) (S : Set K), Desingularization.LogRegularModels.IsAffineChart A ∧ Desingularization.LogRegularModels.spec A ⊆ X ∧ R ∈ Desingularization.LogRegularModels.spec A ∧
      S.Finite ∧ ∀ R' ∈ Desingularization.LogRegularModels.spec A, S ⊆ _root_.Desingularization.LogRegularModels.monomials π R' ∧ F R' = _root_.Desingularization.LogRegularModels.spanIn R' S := by
  classical
  have SP := H.subalgebra_spectrum
  have hMono : ∀ {R₁ : Subalgebra k K} {x : K}, x ∈ _root_.Desingularization.LogRegularModels.monomials π R₁ →
      x ∈ R₁ ∧ x ≠ 0 ∧ π R₁ ⊆ _root_.Desingularization.LogRegularModels.radical R₁ {x} := fun h => h
  obtain ⟨hN, hπ, hpr, -⟩ := hX
  obtain ⟨A0, hA0, hRA0, hA0X⟩ := H.normal_variety.pt hN hR
  obtain ⟨S0, hS0f, hS0A, -, hS0⟩ := hF A0 hA0 hA0X
  obtain ⟨T0, hT0f, hT0A, -, hT0⟩ := hπ A0 hA0 hA0X
  have hle : ∀ R' ∈ _root_.Desingularization.LogRegularModels.spec A0, A0 ≤ R' :=
    fun R' hR' x hx => SP.mem_local.1 hx R' hR'
  have hAR := hle R hRA0
  have hloc := (SP.spec_iff.1 hRA0).2
  
  have hS0R : ∀ s ∈ hS0f.toFinset, ∃ T : Finset K,
      (↑T : Set K) ⊆ F R ∩ _root_.Desingularization.LogRegularModels.monomials π R ∧
        s ∈ Submodule.span (↥R) (↑T : Set K) := by
    intro s hs
    rw [Set.Finite.mem_toFinset] at hs
    have h1 : s ∈ F R := by
      rw [hS0 R hRA0]
      exact Submodule.subset_span hs
    rw [hM] at h1
    exact Submodule.mem_span_finite_of_mem_span h1
  choose! Tf hTf hsT using hS0R
  let M : Finset K := hS0f.toFinset.biUnion Tf
  have hMsub : (↑M : Set K) ⊆ F R ∩ _root_.Desingularization.LogRegularModels.monomials π R := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_biUnion] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    exact hTf s hs hxs
  have hS0M : ∀ s ∈ hS0f.toFinset, s ∈ _root_.Desingularization.LogRegularModels.spanIn R (↑M : Set K) := by
    intro s hs
    exact Submodule.span_mono (fun x hx => Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨s, hs, hx⟩)) (hsT s hs)
  
  obtain ⟨f1, hf1A, hf1U, hMaway⟩ := SP.spread hRA0 M.finite_toSet (fun x hx => (hMono (hMsub hx).2).1)
  obtain ⟨f2, hf2A, hf2U, hf2⟩ := exists_common_unit_aux H hAR M
    (fun m b => b * m ∈ _root_.Desingularization.LogRegularModels.spanIn A0 S0) (by
      intro m hm
      have h1 : m ∈ _root_.Desingularization.LogRegularModels.spanIn R S0 := by
        rw [← hS0 R hRA0]; exact (hMsub hm).1
      exact (SP.span_loc hloc).1 h1)
  obtain ⟨f3, hf3A, hf3U, hf3⟩ := exists_common_unit_aux H hAR hS0f.toFinset
    (fun s b => b * s ∈ _root_.Desingularization.LogRegularModels.spanIn A0 (↑M : Set K))
    (fun s hs => (SP.span_loc hloc).1 (hS0M s hs))
  obtain ⟨f4, hf4A, hf4U, hf4⟩ := exists_common_unit_aux H hAR (M ×ˢ hT0f.toFinset)
    (fun p b => ∃ n : ℕ, b * p.2 ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn A0 {p.1}) (by
      intro p hp
      rw [Finset.mem_product] at hp
      obtain ⟨hm, ht⟩ := hp
      have htπ : p.2 ∈ π R := by
        rw [hT0 R hRA0]
        exact Submodule.subset_span ((Set.Finite.mem_toFinset hT0f).1 ht)
      have hrad := (hMono (hMsub hm).2).2.2 htπ
      unfold _root_.Desingularization.LogRegularModels.radical at hrad
      obtain ⟨-, n, hn⟩ := hrad
      obtain ⟨b, hbA, hbU, hb⟩ := (SP.span_loc hloc).1 hn
      exact ⟨b, hbA, hbU, n, hb⟩)
  have hfA : f1 * f2 * f3 * f4 ∈ A0 :=
    A0.mul_mem (A0.mul_mem (A0.mul_mem hf1A hf2A) hf3A) hf4A
  have hfU : _root_.Desingularization.LogRegularModels.IsUnitIn R (f1 * f2 * f3 * f4) :=
    isUnitIn_mul_aux H (isUnitIn_mul_aux H (isUnitIn_mul_aux H hf1U hf2U) hf3U) hf4U
  have hf0 : f1 * f2 * f3 * f4 ≠ 0 := hfU.2.1
  have hf10 : f1 ≠ 0 := hf1U.2.1
  obtain ⟨hAc, hspec⟩ := SP.away_chart hA0 hfA hf0
  refine ⟨_, ↑M, hAc, ?_, ?_, M.finite_toSet, ?_⟩
  · rw [hspec]
    intro R' hR'
    exact hA0X hR'.1
  · rw [hspec]
    exact ⟨hRA0, hfU⟩
  · intro R' hR'
    rw [hspec] at hR'
    obtain ⟨hR'A0, hfU'⟩ := hR'
    have hle' := hle R' hR'A0
    obtain ⟨hu123, hu4⟩ := isUnitIn_of_mul_aux H (hle' (A0.mul_mem (A0.mul_mem hf1A hf2A) hf3A)) (hle' hf4A) hfU'
    obtain ⟨hu12, hu3⟩ := isUnitIn_of_mul_aux H (hle' (A0.mul_mem hf1A hf2A)) (hle' hf3A) hu123
    obtain ⟨hu1, hu2⟩ := isUnitIn_of_mul_aux H (hle' hf1A) (hle' hf2A) hu12
    have hMR' : ∀ m ∈ M, m ∈ R' := by
      intro m hm
      refine SP.mem_local.1 (hMaway hm) R' ?_
      rw [(SP.away_chart hA0 hf1A hf10).2]
      exact ⟨hR'A0, hu1⟩
    have hSM : _root_.Desingularization.LogRegularModels.spanIn R' S0 =
        _root_.Desingularization.LogRegularModels.spanIn R' (↑M : Set K) := by
      apply Set.Subset.antisymm
      · rw [spanIn_subset_iff_aux H]
        intro s hs
        obtain ⟨b, hbU, hb⟩ := hf3 R' hle' hu3 s ((Set.Finite.mem_toFinset hS0f).2 hs)
        exact mem_spanIn_of_unit_mul_mem hle' hbU hb
      · rw [spanIn_subset_iff_aux H]
        intro m hm
        obtain ⟨b, hbU, hb⟩ := hf2 R' hle' hu2 m hm
        exact mem_spanIn_of_unit_mul_mem hle' hbU hb
    refine ⟨?_, by rw [hS0 R' hR'A0, hSM]⟩
    intro m hm
    refine ⟨hMR' m hm, (hMono (hMsub hm).2).2.1, ?_⟩
    rw [hT0 R' hR'A0]
    refine spanIn_subset_radical_aux H (SP.spec_iff.1 hR'A0).1 (fun t ht => hle' (hT0A ht)) ?_ ?_
    · obtain ⟨g, hg⟩ := hpr R' (hA0X hR'A0)
      exact ⟨g, (hT0 R' hR'A0).symm.trans hg⟩
    · intro t ht
      obtain ⟨b, hbU, n, hb⟩ := hf4 R' hle' hu4 (m, t)
        (Finset.mem_product.2 ⟨hm, (Set.Finite.mem_toFinset hT0f).2 ht⟩)
      exact ⟨n, mem_spanIn_of_unit_mul_mem hle' hbU hb⟩

end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem exists_principal_monomial_families_of_isMonomialIdeal : MonomialIdealDecomposition k := by
  intro K _ _ X π F Z hX hZ hF hM
  refine exists_principal_monomial_families_of_local_generators k K X π F Z hX hZ ?_
  intro R hR
  obtain ⟨A, S, hA, hAX, hRA, hS, hgen⟩ :=
    exists_affineChart_monomial_generators (MonomialIdealPairs.birational_algebra_facts k) hX hF (hZ hR) (hM R hR)
  exact ⟨A, S, hA, hAX, hRA, hS, fun R' hR' _ => hgen R' hR'⟩

end Desingularization.WeakFactorization.MonomialTowers.GlobalMonomials
