import Desingularization.WeakFactorization.ToricPointConstruction.ChartPointData.BlowupData
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ToricPointConstruction
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.SemistableReduction.BirationalAlgebra

universe u

namespace ChartPointData
variable {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] {D : ChartPointData k K}

theorem point_mem_spec_monoidAlgebra (H : D.Hypotheses) (hsm : D.chart.IsSmoothAt D.chart.center) {R1 : Subalgebra k K}
    (hR1 : R1 ∈ _root_.Desingularization.LogRegularModels.spec (D.chart.adjoinMonomials (D.weightSlice 0)))
    (hR : D.point ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup {R1} (idealProduct (fun l R' => _root_.Desingularization.LogRegularModels.spanIn R' (D.chart.monomial '' D.weightSlice l)) D.levels)) :
    D.point ∈ _root_.Desingularization.LogRegularModels.spec (D.chart.adjoinMonomials ((D.reducedMonoid ⊔ AddSubmonoid.closure (D.unitVector '' (D.freeIndices : Set (Fin D.chart.dim))) :
      AddSubmonoid (Fin D.chart.dim → ℤ)) : Set (Fin D.chart.dim → ℤ))) := by
  classical
  have hB := subalgebraSpectrumProperties k
  obtain ⟨j, hjJ, hj0, N, hN, hpN, hdom⟩ := exists_blowup_data hR
  set Q : AddSubmonoid (Fin D.chart.dim → ℤ) :=
    D.reducedMonoid ⊔ AddSubmonoid.closure (D.unitVector '' (D.freeIndices : Set (Fin D.chart.dim))) with hQdef
  have hQL : Q = D.localizedMonoid := reducedMonoid_sup_closure_eq H
  obtain ⟨A0, d, W, hA0, hOA0, hchar, hunr⟩ := hsm
  obtain ⟨a₀, ha₀, ha₀'⟩ :=
    Desingularization.SemistableReduction.BallFamilies.TorificationLatticeSplits.exists_nsmul_sub_mem
      D.reducedMonoid (reducedMonoid_fg H)
  have hC' := FreeFactorSplitting.chart_of_weight_kernel_face D.chart hA0 hchar hunr D.reducedMonoid
    D.freeIndices D.unitVector (unitVector_spec H) (reducedMonoid_fg H) reducedMonoid_saturated
    (fun q hq => weight_eq_zero_of_mem_localizedMonoid H hq.1) (fun q hq => hq.2)
    (cone_subset_sup_closure H) ha₀ ha₀'
  set C' : Subalgebra k K := Algebra.adjoin k ((A0 : Set K) ∪ D.chart.monomial '' (Q : Set (Fin D.chart.dim → ℤ)))
    with hC'def
  
  have hA0O : A0 ≤ D.chart.center := (hB.spec_iff.1 hOA0).2.1
  have hA0'R1 : D.chart.adjoinMonomials (D.weightSlice 0) ≤ R1 := (hB.spec_iff.1 hR1).2.1
  have hOA0' : D.chart.center ≤ D.chart.adjoinMonomials (D.weightSlice 0) := by
    intro x hx
    unfold ToricChart.adjoinMonomials
    exact Algebra.subset_adjoin (Or.inl hx)
  have hR1pt : R1 ≤ D.point := hdom.1
  have hOpt : D.chart.center ≤ D.point := le_trans hOA0' (le_trans hA0'R1 hR1pt)
  have hQpt : ∀ q ∈ Q, D.chart.monomial q ∈ D.point := fun q hq =>
    monomial_mem_of_mem_localizedMonoid H (hQL ▸ hq)
  have hC'pt : C' ≤ D.point := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hOpt (hA0O hx)) ?_)
    rintro _ ⟨q, hq, rfl⟩
    exact hQpt q hq
  have hQC' : ∀ q ∈ Q, D.chart.monomial q ∈ C' := fun q hq =>
    Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩)
  
  obtain ⟨E, hE⟩ : ∃ E : Subalgebra k K, ∀ x, x ∈ E ↔
      ∃ s ∈ C', _root_.Desingularization.LogRegularModels.IsUnitIn D.point s ∧ s * x ∈ C' := by
    refine ⟨{ carrier := {x | ∃ s ∈ C', _root_.Desingularization.LogRegularModels.IsUnitIn D.point s ∧ s * x ∈ C'}
              mul_mem' := ?_, add_mem' := ?_, algebraMap_mem' := ?_ }, fun x => Iff.rfl⟩
    · rintro x y ⟨s, hs, hsU, hsx⟩ ⟨t, ht, htU, hty⟩
      refine ⟨s * t, C'.mul_mem hs ht, isUnitIn_mul hsU htU, ?_⟩
      have : s * t * (x * y) = (s * x) * (t * y) := by ring
      rw [this]; exact C'.mul_mem hsx hty
    · rintro x y ⟨s, hs, hsU, hsx⟩ ⟨t, ht, htU, hty⟩
      refine ⟨s * t, C'.mul_mem hs ht, isUnitIn_mul hsU htU, ?_⟩
      have : s * t * (x + y) = t * (s * x) + s * (t * y) := by ring
      rw [this]; exact C'.add_mem (C'.mul_mem ht hsx) (C'.mul_mem hs hty)
    · intro r
      refine ⟨1, C'.one_mem, isUnitIn_one D.point, ?_⟩
      rw [one_mul]; exact C'.algebraMap_mem r
  have hC'E : C' ≤ E := fun x hx =>
    (hE x).2 ⟨1, C'.one_mem, isUnitIn_one D.point, by rw [one_mul]; exact hx⟩
  have hEpt : ∀ x ∈ E, x ∈ D.point := by
    intro x hx
    obtain ⟨s, hs, ⟨_, hs0, hsinv⟩, hsx⟩ := (hE x).1 hx
    have : x = (s * x) * s⁻¹ := by field_simp
    rw [this]; exact D.point.mul_mem (hC'pt hsx) hsinv
  have hinvE : ∀ y ∈ E, y ∈ D.point → y⁻¹ ∈ D.point → y⁻¹ ∈ E := by
    intro y hy hypt hyinv
    by_cases hy0 : y = 0
    · rw [hy0, inv_zero]; exact E.zero_mem
    obtain ⟨s, hs, hsU, hsy⟩ := (hE y).1 hy
    refine (hE _).2 ⟨s * y, hsy, isUnitIn_mul hsU ⟨hypt, hy0, hyinv⟩, ?_⟩
    have : s * y * y⁻¹ = s := by field_simp
    rw [this]; exact hs
  
  have hintE : ∀ x : K, IsIntegral E x → x ∈ E := by
    intro x hx
    let M : Submonoid C' :=
      { carrier := {s | _root_.Desingularization.LogRegularModels.IsUnitIn D.point (s : K)}
        mul_mem' := fun {a b} ha hb => isUnitIn_mul ha hb
        one_mem' := isUnitIn_one D.point }
    let _ : Algebra C' E := (Subalgebra.inclusion hC'E).toAlgebra
    have : IsScalarTower C' E K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsLocalization M E := by
      constructor
      constructor
      · rintro ⟨y, hyU⟩
        have hy0 : (y : K) ≠ 0 := hyU.2.1
        have hyE : (y : K)⁻¹ ∈ E :=
          (hE _).2 ⟨y, y.2, hyU, by rw [mul_inv_cancel₀ hy0]; exact C'.one_mem⟩
        refine isUnit_iff_exists_inv.2 ⟨⟨(y : K)⁻¹, hyE⟩, Subtype.ext ?_⟩
        show (y : K) * (y : K)⁻¹ = 1
        exact mul_inv_cancel₀ hy0
      · intro z
        obtain ⟨s, hs, hsU, hsz⟩ := (hE z).1 z.2
        refine ⟨(⟨s * z, hsz⟩, ⟨⟨s, hs⟩, hsU⟩), Subtype.ext ?_⟩
        show (z : K) * s = s * z
        ring
      · intro a b hab
        refine ⟨1, ?_⟩
        have : (a : K) = b := by
          have h' := congrArg Subtype.val hab
          exact h'
        rw [Subtype.ext this]
    obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M x hx
    have hmx : ((m : C') : K) * x ∈ C' := hC'.2.2 _ hm
    exact (hE x).2 ⟨(m : C'), (m : C').2, m.2, hmx⟩
  
  have hOE : D.chart.center ≤ E := by
    obtain ⟨p, -, hp⟩ := hOA0
    intro x hx
    have hx' := hx
    rw [hp, LogRegularModels.localizationAt] at hx'
    refine Algebra.adjoin_le (Set.union_subset (fun y hy => hC'E (Algebra.subset_adjoin (Or.inl hy))) ?_) hx'
    rintro _ ⟨b, hb, rfl⟩
    have hbinv : (b : K)⁻¹ ∈ D.chart.center := by
      rw [hp, LogRegularModels.localizationAt]
      exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
    exact hinvE _ (hC'E (Algebra.subset_adjoin (Or.inl b.2))) (hOpt (hA0O b.2)) (hOpt hbinv)
  have hwsQ : ∀ m ∈ D.weightSlice 0, m ∈ Q := fun m hm =>
    hQL ▸ generatedMonoid_le_localizedMonoid
      (generatorSet_subset_generatedMonoid (mem_generatorSet_of_mem_weightSlice_zero hm))
  have hA0'E : D.chart.adjoinMonomials (D.weightSlice 0) ≤ E := by
    unfold ToricChart.adjoinMonomials
    refine Algebra.adjoin_le (Set.union_subset (fun y hy => hOE hy) ?_)
    rintro _ ⟨m, hm, rfl⟩
    exact hC'E (hQC' m (hwsQ m hm))
  have hR1E : R1 ≤ E := by
    obtain ⟨p, -, hp⟩ := hR1
    intro x hx
    have hx' := hx
    rw [hp, LogRegularModels.localizationAt] at hx'
    refine Algebra.adjoin_le (Set.union_subset (fun y hy => hA0'E hy) ?_) hx'
    rintro _ ⟨b, hb, rfl⟩
    have hbinv : (b : K)⁻¹ ∈ R1 := by
      rw [hp, LogRegularModels.localizationAt]
      exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
    exact hinvE _ (hA0'E b.2) (hR1pt (hA0'R1 b.2)) (hR1pt hbinv)
  
  set Mg : K := D.chart.monomial (∑ l ∈ D.levels, D.generator l) with hMgdef
  have hMg0 : Mg ≠ 0 := FreeFactorSplitting.monomial_ne_zero _ _
  have hslice : ∀ l ∈ D.levels, ∀ g ∈ _root_.Desingularization.LogRegularModels.spanIn R1
      (D.chart.monomial '' D.weightSlice l), g / D.chart.monomial (D.generator l) ∈ E := by
    intro l hl g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      rw [← FreeFactorSplitting.monomial_sub]
      refine hC'E (hQC' _ ?_)
      exact hQL ▸ generatedMonoid_le_localizedMonoid
        (generatorSet_subset_generatedMonoid (sub_generator_mem_generatorSet hl hm))
    | zero => rw [zero_div]; exact E.zero_mem
    | add x y _ _ hx hy => rw [add_div]; exact E.add_mem hx hy
    | smul r x _ hx =>
      have : (r • x) / D.chart.monomial (D.generator l) = (r : K) * (x / D.chart.monomial (D.generator l)) := by
        rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
      rw [this]; exact E.mul_mem (hR1E r.2) hx
  have hJE : ∀ f ∈ idealProduct (fun l R' => _root_.Desingularization.LogRegularModels.spanIn R'
      (D.chart.monomial '' D.weightSlice l)) D.levels R1, f / Mg ∈ E := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      rw [hMgdef, monomial_sum, ← Finset.prod_div_distrib]
      exact Subalgebra.prod_mem _ (fun l hl => hslice l hl (g l) (hg l hl))
    | zero => rw [zero_div]; exact E.zero_mem
    | add x y _ _ hx hy => rw [add_div]; exact E.add_mem hx hy
    | smul r x _ hx =>
      have : (r • x) / Mg = (r : K) * (x / Mg) := by
        rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
      rw [this]; exact E.mul_mem (hR1E r.2) hx
  have hMgJ : Mg ∈ idealProduct (fun l R' => _root_.Desingularization.LogRegularModels.spanIn R'
      (D.chart.monomial '' D.weightSlice l)) D.levels R1 := by
    refine Submodule.subset_span ⟨fun l => D.chart.monomial (D.generator l), fun l hl => ?_, ?_⟩
    · exact Submodule.subset_span ⟨D.generator l, H.generator_mem l hl, rfl⟩
    · rw [hMgdef, monomial_sum]
  
  have hNpt : N ≤ D.point := (hB.spec_iff.1 hpN).2.1
  have hB0N : Algebra.adjoin k ((R1 : Set K) ∪ (fun f => f / j) '' idealProduct (fun l R' =>
      _root_.Desingularization.LogRegularModels.spanIn R' (D.chart.monomial '' D.weightSlice l)) D.levels R1) ≤ N := by
    intro x hx
    rw [hN]
    exact Algebra.subset_adjoin (isIntegral_algebraMap (R := Algebra.adjoin k ((R1 : Set K) ∪ (fun f => f / j) ''
      idealProduct (fun l R' => _root_.Desingularization.LogRegularModels.spanIn R'
        (D.chart.monomial '' D.weightSlice l)) D.levels R1)) (A := K) (x := ⟨x, hx⟩))
  have hB0E : Algebra.adjoin k ((R1 : Set K) ∪ (fun f => f / j) '' idealProduct (fun l R' =>
      _root_.Desingularization.LogRegularModels.spanIn R' (D.chart.monomial '' D.weightSlice l)) D.levels R1) ≤ E := by
    refine Algebra.adjoin_le (Set.union_subset (fun y hy => hR1E hy) ?_)
    rintro _ ⟨f, hf, rfl⟩
    have hjM : j / Mg ∈ E := hJE j hjJ
    have hMj : Mg / j ∈ E := by
      have h1 : (j / Mg)⁻¹ = Mg / j := inv_div j Mg
      rw [← h1]
      refine hinvE _ hjM (hEpt _ hjM) ?_
      rw [h1]
      exact hNpt (hB0N (Algebra.subset_adjoin (Or.inr ⟨Mg, hMgJ, rfl⟩)))
    have : f / j = (f / Mg) * (Mg / j) := by field_simp
    show f / j ∈ E
    rw [this]; exact E.mul_mem (hJE f hf) hMj
  have hNE : N ≤ E := by
    rw [hN]
    refine Algebra.adjoin_le ?_
    intro x hx
    apply hintE
    have := IsIntegral.map_of_comp_eq (Subalgebra.inclusion hB0E).toRingHom (RingHom.id K)
      (RingHom.ext fun _ => rfl) hx
    simpa using this
  have hptE : D.point ≤ E := by
    obtain ⟨q, -, hq⟩ := hpN
    intro x hx
    have hx' := hx
    rw [hq, LogRegularModels.localizationAt] at hx'
    refine Algebra.adjoin_le (Set.union_subset (fun y hy => hNE hy) ?_) hx'
    rintro _ ⟨b, hb, rfl⟩
    have hbinv : (b : K)⁻¹ ∈ D.point := by
      rw [hq, LogRegularModels.localizationAt]
      exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
    exact hinvE _ (hNE b.2) (hNpt b.2) hbinv
  
  have hptC' : D.point ∈ _root_.Desingularization.LogRegularModels.spec C' := by
    refine hB.spec_iff.2 ⟨(hB.spec_iff.1 hpN).1, hC'pt, fun x hx => ?_⟩
    obtain ⟨s, hs, hsU, hsx⟩ := (hE x).1 (hptE hx)
    exact ⟨s * x, hsx, s, hs, hsU, by field_simp [hsU.2.1]⟩
  refine hB.mid hptC' ?_ ?_
  · unfold ToricChart.adjoinMonomials
    refine Algebra.adjoin_le (Set.union_subset (fun y hy => Algebra.subset_adjoin (Or.inl (hA0O hy))) ?_)
    rintro _ ⟨q, hq, rfl⟩
    exact Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩)
  · unfold ToricChart.adjoinMonomials
    refine Algebra.adjoin_le (Set.union_subset (fun y hy => hOpt hy) ?_)
    rintro _ ⟨q, hq, rfl⟩
    exact hQpt q hq

end ChartPointData
end Desingularization.WeakFactorization.ToricPointConstruction
