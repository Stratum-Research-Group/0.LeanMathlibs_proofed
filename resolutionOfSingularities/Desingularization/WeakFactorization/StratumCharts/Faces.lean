import Desingularization.WeakFactorization.StratumCharts.ChartGenerators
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
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.StratumCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs Desingularization.WeakFactorization.BarycentricBlowups

universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k) {K : Type u} [Field K] [Algebra k K]
include F

theorem isStratum_and_components_eq_of_face {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {V : _root_.Desingularization.LogRegularModels.Model k K} (hG : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ V) {R : Subalgebra k K}
    (hR : R ∈ V) (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (_root_.Desingularization.LogRegularModels.pullback X π₀ R)) (hCd : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord Cd) (A : Set (Subalgebra k K))
    (hA : A ⊆ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R) (S : Set (Fin Cd.r)) (hS : ∀ i ∈ S, ∃ ξ ∈ A, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ξ (Cd.e i : K))
    (hN : _root_.Desingularization.LogRegularModels.nonUnits R ⊆ _root_.Desingularization.LogRegularModels.spanIn R ((fun i => (Cd.e i : K)) '' S)) :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X π₀) R ∧ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R = A := by
  classical
  have hB := F.subalgebra_spectrum
  have hNV := F.normal_variety
  have hI := F.coherent_ideals
  have hSP := F.snc_log_coordinates
  have hVn : _root_.Desingularization.LogRegularModels.IsNormalVariety V := hG.2.2.1
  have hPc : _root_.Desingularization.LogRegularModels.IsCoherentIdeal V (_root_.Desingularization.LogRegularModels.pullback X π₀) := _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.isIdealSheaf_pullback hI hNV hG
  have hUmul : ∀ {T : Subalgebra k K} {x y : K}, _root_.Desingularization.LogRegularModels.IsUnitIn T x → _root_.Desingularization.LogRegularModels.IsUnitIn T y → _root_.Desingularization.LogRegularModels.IsUnitIn T (x * y) :=
    fun {T} {x y} hx hy => ⟨T.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact T.mul_mem hx.2.2 hy.2.2⟩
  have hUone : ∀ {T : Subalgebra k K}, _root_.Desingularization.LogRegularModels.IsUnitIn T 1 :=
    fun {T} => ⟨T.one_mem, one_ne_zero, by rw [inv_one]; exact T.one_mem⟩
  have hUpow : ∀ {T : Subalgebra k K} {x : K} (m : ℕ), _root_.Desingularization.LogRegularModels.IsUnitIn T x → _root_.Desingularization.LogRegularModels.IsUnitIn T (x ^ m) := by
    intro T x m hx
    induction m with
    | zero => rw [pow_zero]; exact hUone
    | succ m ih => rw [pow_succ]; exact hUmul ih hx
  have hUle : ∀ {T T' : Subalgebra k K} {x : K}, T ≤ T' → _root_.Desingularization.LogRegularModels.IsUnitIn T x → _root_.Desingularization.LogRegularModels.IsUnitIn T' x :=
    fun {T T'} {x} h hx => ⟨h hx.1, hx.2.1, h hx.2.2⟩
  have hUcancel : ∀ {T : Subalgebra k K} {r x : K}, r ∈ T → x ∈ T → x ≠ 0 → _root_.Desingularization.LogRegularModels.IsUnitIn T (r * x) → _root_.Desingularization.LogRegularModels.IsUnitIn T x := by
    intro T r x hr hx hx0 h
    have hr0 : r ≠ 0 := left_ne_zero_of_mul h.2.1
    refine ⟨hx, hx0, ?_⟩
    have hinv : x⁻¹ = r * (r * x)⁻¹ := by field_simp
    rw [hinv]
    exact T.mul_mem hr h.2.2
  have hE : _root_.Desingularization.SemistableReduction.SingularLocusIdeals.IsEssentiallyFiniteType R := by
    obtain ⟨A0, hA0, hRA0, -⟩ := hNV.pt hVn hR
    exact ⟨A0, hA0.1, hA0.2.1, hRA0⟩
  have hπR : (_root_.Desingularization.LogRegularModels.pullback X π₀) R ⊆ R := (hI.at_pt (_root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.isOpenIn_self hNV hVn) hPc hR).1
  have hmem := hSP.mem Cd hE hCd
  have hemono : ∀ i, (Cd.e i : K) ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X π₀) R := by
    intro i
    refine ⟨(hmem.1 i).1, (Cd.e i).ne_zero, fun f hf => ?_⟩
    have hf' : f ∈ _root_.Desingularization.LogRegularModels.radical R ((_root_.Desingularization.LogRegularModels.pullback X π₀) R) := _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.subset_radical hπR hf
    rw [hmem.2.2.2.2] at hf'
    obtain ⟨n, hn⟩ := hf'.2
    obtain ⟨r, hr, hfr⟩ := _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.mem_spanIn_singleton_iff.1 hn
    refine ⟨hf'.1, n, _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.mem_spanIn_singleton_iff.2 ⟨r * ∏ i' ∈ Finset.univ.erase i, (Cd.e i' : K),
      R.mul_mem hr (Subalgebra.prod_mem R (fun i' _ => (hmem.1 i').1)), ?_⟩⟩
    rw [hfr, mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hstrat : IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X π₀) R := by
    refine ⟨hG.2.2.2.2 R hR, fun f hf => ?_⟩
    refine _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.spanIn_subset_radical ?_ (hN hf)
    rintro _ ⟨i, -, rfl⟩
    exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.subset_radical (by intro x hx; exact hx.1.1) ⟨hmem.1 i, hemono i⟩
  have hallS : ∀ j, j ∈ S := by
    intro j
    by_contra hj
    obtain ⟨η, hηR, hcl, hu, -, -⟩ := hSP.face Cd hE hCd S.toFinset ∅
    have hRη : R ≤ η := ((hNV.gen hVn hR).1 hηR).2
    have h1 : (Cd.e j : K) ∈ _root_.Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η R := by
      rw [hcl]
      have h0 := hN (hmem.1 j)
      simpa [Set.coe_toFinset] using h0
    have h2 := ((_root_.Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_closureIdeal_iff hRη).1 h1).2
    exact h2.2 (hu j (by simpa using hj))
  have huniq : ∀ j : Fin Cd.r, ∃ ξj : Subalgebra k K, ∀ ζ ∈ components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R,
      ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ζ (Cd.e j : K) → ζ = ξj := by
    intro j
    obtain ⟨ξj, hξjR, hclj, huj, -, -⟩ := hSP.face Cd hE hCd {j} ∅
    have hξjV := (hNV.gen hVn hR).1 hξjR
    have hclj' : _root_.Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξj R = _root_.Desingularization.LogRegularModels.spanIn R {(Cd.e j : K)} := by
      rw [hclj]; simp
    have hejn : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ξj (Cd.e j : K) := by
      have h1 : (Cd.e j : K) ∈ _root_.Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξj R := by
        rw [hclj']; exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.subset_spanIn _ _ rfl
      exact ((_root_.Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_closureIdeal_iff hξjV.2).1 h1).2.2
    refine ⟨ξj, fun ζ hζ hζu => ?_⟩
    obtain ⟨hζV, hRζ, hζc⟩ := hζ
    have hζspecR : ζ ∈ _root_.Desingularization.LogRegularModels.spec R := (hNV.gen hVn hR).2 ⟨hζV, hRζ⟩
    have hle : ζ ≤ ξj := by
      obtain ⟨p, hp, hpu, hζeq, -⟩ := hB.atPrime hRζ hζspecR
      rw [hζeq]
      refine Algebra.adjoin_le ?_
      rintro x (hx | ⟨b, hbp, rfl⟩)
      · exact hξjV.2 hx
      · have hbu : _root_.Desingularization.LogRegularModels.IsUnitIn ξj (b : K) := by
          by_contra hbn
          have hb1 : (b : K) ∈ _root_.Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξj R :=
            (_root_.Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_closureIdeal_iff hξjV.2).2 ⟨b.2, hξjV.2 b.2, hbn⟩
          rw [hclj'] at hb1
          obtain ⟨r, hr, hbr⟩ := _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.mem_spanIn_singleton_iff.1 hb1
          have hbuζ : _root_.Desingularization.LogRegularModels.IsUnitIn ζ (b : K) := by
            by_contra h
            exact hbp ((hpu b).2 h)
          rw [hbr] at hbuζ
          exact hζu (hUcancel (hRζ hr) (hRζ (hmem.1 j).1) (Cd.e j).ne_zero hbuζ)
        exact hbu.2.2
    have hξjspec : ξj ∈ _root_.Desingularization.LogRegularModels.spec ζ := (hNV.gen hVn hζV).2 ⟨hξjV.1, hle⟩
    obtain ⟨g, hgm, hgu, hgall⟩ := hζc.2
    have hζloc := (hB.pt (_root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.isPoint_of_mem_variety hNV hVn hζV)).1
    have hejζ : (Cd.e j : K) ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ :=
      _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.mem_monomials_of_le hI hVn hPc hR hζV hRζ (hemono j)
    obtain ⟨n, hn⟩ := hgall _ hejζ
    have hg' : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ξj g := by
      intro hgξ
      apply hejn
      have h3 := hUmul (hUle hle hn) (hUpow n hgξ)
      rwa [div_mul_cancel₀ _ (pow_ne_zero _ hgm.2.1)] at h3
    exact (_root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.eq_of_mem_spec_of_not_isUnit_generator hB hζloc hζc ⟨hgm, hgu, hgall⟩ hξjspec hg').symm
  refine ⟨hstrat, Set.Subset.antisymm (fun ξ hξ => ?_) hA⟩
  have hj : ∃ j, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ξ (Cd.e j : K) := by
    by_contra hcon
    push Not at hcon
    have hprodR : (∏ i, (Cd.e i : K)) ∈ R := Subalgebra.prod_mem R (fun i _ => (hmem.1 i).1)
    have hrad : (∏ i, (Cd.e i : K)) ∈ _root_.Desingularization.LogRegularModels.radical R ((_root_.Desingularization.LogRegularModels.pullback X π₀) R) := by
      rw [hmem.2.2.2.2]
      exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.subset_radical (Set.singleton_subset_iff.2 hprodR) rfl
    obtain ⟨n, hn⟩ := hrad.2
    have hPξ := hI.gen hVn hPc hR hξ.1 hξ.2.1
    have hmemξ : (∏ i, (Cd.e i : K)) ^ n ∈ (_root_.Desingularization.LogRegularModels.pullback X π₀) ξ := by
      rw [hPξ]; exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.spanIn_subset_of_le hξ.2.1 _ hn
    have hnu := _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.subset_nonUnits_of_isBoundaryComponent hξ.2.2 hmemξ
    apply hnu.2
    refine hUpow n ?_
    exact Finset.prod_induction _ (fun x => _root_.Desingularization.LogRegularModels.IsUnitIn ξ x) (fun a b ha hb => hUmul ha hb) hUone (fun i _ => hcon i)
  obtain ⟨j, hjn⟩ := hj
  obtain ⟨ξ', hξ'A, hξ'n⟩ := hS j (hallS j)
  obtain ⟨ξj, hξj⟩ := huniq j
  have e1 := hξj ξ hξ hjn
  have e2 := hξj ξ' (hA hξ'A) hξ'n
  rw [e1, ← e2]
  exact hξ'A

end
end Desingularization.WeakFactorization.StratumCharts
