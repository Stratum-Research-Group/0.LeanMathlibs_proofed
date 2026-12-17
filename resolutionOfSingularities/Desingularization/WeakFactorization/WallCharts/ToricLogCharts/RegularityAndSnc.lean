import Desingularization.WeakFactorization.WallCharts.ToricLogCharts.BasisEquivalences
import Desingularization.LogResolution.RegularSystemMonomials.FreenessOfLogChartNonUnits
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
import Desingularization.SemistableReduction.LogChartAlgebra.SncRegularityResidue
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallCharts.ToricLogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity IsLocalRing

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem log_coordinates_trivial {R : Subalgebra k K} {S : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R S) (h1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.radical R S) :
    C.r = 0 ∧ ∀ a ∈ C.Q, a = 0 := by
  obtain ⟨b₀, hb₀, hord, hrad⟩ := C.bdry
  have key : ∀ a ∈ C.Q, a ≠ 0 → Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a ∈ _root_.Desingularization.LogRegularModels.nonUnits R := fun a ha h0 => by
    rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)
  have hne : ∀ a, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a ≠ 0 := fun a => by unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial; exact Units.ne_zero _
  have hinv : ∀ a, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (-a) = 1 := fun a => by
    rw [← Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.laurentMonomial_add, add_neg_cancel, Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.laurentMonomial_zero]
  have h1' : (1 : K) ∈ _root_.Desingularization.LogRegularModels.radical R {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e b₀} := by unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial; rw [← hrad]; exact h1
  obtain ⟨-, n, hn⟩ := h1'
  rw [one_pow, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.mem_spanIn_singleton] at hn
  obtain ⟨s, hs, hse⟩ := hn
  have hb0 : b₀ = 0 := by
    by_contra h
    have hn := key b₀ hb₀ h
    apply hn.2
    refine ⟨hn.1, hne b₀, ?_⟩
    have : (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e b₀)⁻¹ = s := (eq_inv_of_mul_eq_one_left hse.symm).symm
    rw [this]; exact hs
  have hQ : ∀ a ∈ C.Q, a = 0 := by
    intro a ha
    by_contra h
    obtain ⟨m, hm⟩ := hord a ha
    rw [hb0, smul_zero, zero_sub] at hm
    have hna := key (-a) hm (neg_ne_zero.2 h)
    have ha' := key a ha h
    apply ha'.2
    refine ⟨ha'.1, hne a, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right (hinv a)]; exact hna.1
  refine ⟨?_, hQ⟩
  by_contra hr
  have hpos : 0 < C.r := Nat.pos_of_ne_zero hr
  have hle : AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) ≤ ⊥ := by
    rw [AddSubgroup.closure_le]; intro a ha; rw [hQ a ha]; exact zero_mem _
  rw [C.gen] at hle
  have h2 := hle (AddSubgroup.mem_top (Pi.single (⟨0, hpos⟩ : Fin C.r) (1 : ℤ)))
  rw [AddSubgroup.mem_bot] at h2
  have := congrFun h2 ⟨0, hpos⟩; simp at this

theorem snc_of_one_mem_radical {R : Subalgebra k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)) (h1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.radical R (π R)) :
    _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R := by
  obtain ⟨hr, -⟩ := log_coordinates_trivial C h1
  refine ⟨C, fun a => ?_⟩
  have ha : a = 0 := funext fun i => absurd i.2 (by omega)
  subst ha
  exact ⟨fun _ i => absurd i.2 (by omega), fun _ => zero_mem _⟩
end

section
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem regular_of_log_chart {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra k K} {r f d : ℕ} (e : Fin r → Kˣ)
    (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin f → K) (W : Fin d → K)
    (hL : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart (fun _ => ({Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e 0} : Set K)) A e Q y W 0) (hR : R ∈ _root_.Desingularization.LogRegularModels.spec A) (hy : ∀ l, y l ∈ _root_.Desingularization.LogRegularModels.nonUnits R) :
    ∃ (c' : ℕ) (z : Fin c' → K) (b' : Fin f ↪ Fin c'), (∀ l, z (b' l) = y l) ∧ (∀ j, z j ∈ R) ∧
      _root_.Desingularization.LogRegularModels.nonUnits R = _root_.Desingularization.LogRegularModels.spanIn R (Set.range z) ∧ IsRegularLocalRing R ∧ ringKrullDim R = c' := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  set π : _root_.Desingularization.LogRegularModels.IdealSheaf k K := fun _ => ({Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e 0} : Set K) with hπdef
  have h1 : ∀ S : Subalgebra k K, (1 : K) ∈ _root_.Desingularization.LogRegularModels.radical S (π S) := fun S =>
    ⟨one_mem _, 1, by rw [pow_one]; show (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn S {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e 0}; rw [Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.laurentMonomial_zero]
                      exact Submodule.subset_span rfl⟩
  obtain ⟨C, -⟩ := _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord k K π A r f d e Q y W 0 hL R hR
  have hsnc := snc_of_one_mem_radical C (h1 R)
  have hπ : π R ⊆ R := by
    intro g hg; rw [hπdef, Set.mem_singleton_iff] at hg; rw [hg, Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.laurentMonomial_zero]; exact one_mem _
  obtain ⟨C', b', -, hyb⟩ := Desingularization.LogResolution.RegularSystemMonomials.freeOfLogChartNonUnits k K π A R r f d f e Q y W 0 (Function.Embedding.refl _)
    hL hR hπ hsnc (fun l => hy l)
  obtain ⟨hr', hQ'⟩ := log_coordinates_trivial C' (h1 R)
  have hPt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R := ⟨A, hL.1, hR⟩
  obtain ⟨hloc, -, -, hNoeth, -, -, -⟩ := hB.pt hPt
  haveI : IsLocalRing R := hB.loc_iff.1 hloc
  haveI : IsNoetherianRing R := hNoeth
  have hmax : _root_.Desingularization.LogRegularModels.nonUnits R = _root_.Desingularization.LogRegularModels.spanIn R (Set.range C'.y) := by
    rw [C'.maxl]; congr 1; ext g; simp only [Set.mem_union]; constructor
    · rintro (⟨a, ha, h0, -⟩ | h)
      · exact absurd (hQ' a ha) h0
      · exact h
    · exact Or.inr
  have hyR : ∀ j, C'.y j ∈ R := fun j =>
    (show C'.y j ∈ _root_.Desingularization.LogRegularModels.nonUnits R by rw [hmax]; exact Submodule.subset_span ⟨j, rfl⟩).1
  set z : Fin C'.c → R := fun j => ⟨C'.y j, hyR j⟩
  have hspan : Ideal.span (Set.range z) = maximalIdeal R := by
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩
      exact (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.coe_mem_nonUnits_iff_mem_maximalIdeal R _).1 (by rw [hmax]; exact Submodule.subset_span ⟨j, rfl⟩)
    · intro w hw
      have h2 : (w : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.coe_mem_nonUnits_iff_mem_maximalIdeal R w).2 hw
      rw [hmax] at h2
      have hr : Set.range C'.y = ((↑) : R → K) '' Set.range z := by rw [← Set.range_comp]; rfl
      rw [hr, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.spanIn_image_eq_image_span] at h2
      obtain ⟨w', hw', hww⟩ := h2
      rwa [← Subtype.coe_injective hww]
  have hres := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.trdeg_residueField_eq R C'.W C'.res
  obtain ⟨h, d', hdim, hd', hsum⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.dimensionFormulaAtPoint k K R (C'.r + C'.c + C'.d) hPt C'.dim
  have hdd : d' = C'.d := by rw [hres] at hd'; exact_mod_cast hd'.symm
  have hh : h = C'.c := by omega
  subst hh
  have hreg : IsRegularLocalRing R := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [← hspan, hdim]
    have h3 : (Ideal.span (Set.range z)).spanFinrank ≤ (Set.range z).ncard :=
      Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range z)
    have h4 : (Set.range z).ncard ≤ C'.c := by
      rw [← Set.image_univ]
      calc (z '' Set.univ).ncard ≤ (Set.univ : Set (Fin C'.c)).ncard := Set.ncard_image_le Set.finite_univ
        _ = C'.c := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact_mod_cast h3.trans h4
  exact ⟨C'.c, C'.y, b', fun l => by rw [hyb l]; rfl, hyR, hmax, hreg, hdim⟩
end

end Desingularization.WeakFactorization.WallCharts.ToricLogCharts
