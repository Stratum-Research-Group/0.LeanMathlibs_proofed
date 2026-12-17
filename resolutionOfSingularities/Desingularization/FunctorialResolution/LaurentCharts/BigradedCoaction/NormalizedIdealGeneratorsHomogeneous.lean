import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartDenominators
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembershipCriteria
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.ComponentProducts
import Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.LocalComponents
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneityConditions
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.GradedSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.HomogeneousOfWeight
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.NormalizedIdealGeneratorsHomogeneous
universe u

section

open AddMonoidAlgebra
open scoped Pointwise

noncomputable section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.ofIdeal_eq_span (IS : Ideal A) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) IS = Submodule.span A (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) '' (IS : Set A)) := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal]
  conv_lhs => rw [← Submodule.span_eq IS]
  rw [Submodule.map_span]
  rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.isHomogeneouslyGenerated_normalized_generators (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A] (𝔈 : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))
    (IS : Ideal A) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hR : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) (hFG : Q.bigradedAlgebra.FG) (hSp : _root_.Desingularization.FunctorialResolution.GoodSetups.SplitsAlong Q (_root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r))
    (hHS : Submodule.span A {x | x ∈ 𝔈 ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction x} = 𝔈) (mc : ℕ) (cc : Fin mc → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)
    (hspan : Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (hu : ∀ i, IsUnit (cc i))
    (hcc : ∀ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (cc i)) (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)
    (hX : ∀ i l, nnG i l ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i))
    (hOK : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsMatchFitting k 𝔈 IS Q (fun i => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (fun i => Set.range (nnG i))) (i : Fin mc) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneouslyGenerated (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (Set.range (nnG i)) := by
  classical
  have hQ := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isGradedModuleFamily_of_splits Q hSp
  have hXg := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isGraded_chainSubalgebra k cc hcc i
  have hmem : cc i ∈ Submodule.span A ({x | x ∈ 𝔈 ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction x} *
      ({x | x ∈ 𝔈 ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction x} * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) '' (IS : Set A)))) := by
    have h0 : cc i ∈ 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) := hspan ▸ Submodule.subset_span ⟨i, rfl⟩
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.ofIdeal_eq_span, ← hHS, Submodule.span_mul_span, Submodule.span_mul_span] at h0
    exact h0
  obtain ⟨m, f, g, hg⟩ := Submodule.mem_span_set'.1 hmem
  have hdec : ∀ t, ∃ a b : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r, ∃ s : A, (a ∈ 𝔈 ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction a) ∧ (b ∈ 𝔈 ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction b) ∧ s ∈ IS ∧
      a * (b * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s) = (g t : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) := by
    intro t
    obtain ⟨a, ha, y, hy, e⟩ := Set.mem_mul.1 (g t).2
    obtain ⟨b, hb, z, hz, e'⟩ := Set.mem_mul.1 hy
    obtain ⟨s, hs, rfl⟩ := hz
    exact ⟨a, b, s, ha, hb, hs, by rw [e', e]⟩
  choose a b s ha hb hs hab using hdec
  have hc'E : ∀ t, b t * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (s t) ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS := fun t =>
    Submodule.mul_mem_mul (hb t).1 (Submodule.mem_map_of_mem (hs t))
  have hbs : ∀ t, a t * (b t * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (s t)) ∈ Submodule.span A (Set.range cc) := fun t => by
    rw [hspan]; exact Submodule.mul_mem_mul (ha t).1 (hc'E t)
  let d : Fin m → _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) := fun t => ⟨_, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mem_chart cc (hbs t) (cc i)⟩
  have hone : (1 : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) = ∑ t, algebraMap A (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (f t) * d t := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    show (1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) = ∑ t, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (f t) * _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio (a t * (b t * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (s t))) (cc i)
    simp only [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio, hab, ← mul_assoc, ← Finset.sum_mul]
    rw [← Ring.mul_inverse_cancel _ (hu i)]
    congr 1
    rw [← hg]
    exact Finset.sum_congr rfl fun t _ => Algebra.smul_def _ _
  have hspanD : Ideal.span (d '' ((Finset.univ : Finset (Fin m)) : Set (Fin m))) = ⊤ := by
    rw [Ideal.eq_top_iff_one, hone]
    exact Ideal.sum_mem _ fun t _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, Finset.mem_coe.2 (Finset.mem_univ t), rfl⟩)
  have hcomp : ∀ w ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (Set.range (nnG i)), ∀ n,
      _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n w ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (Set.range (nnG i)) := by
    intro w hw n
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mem_of_mem_localizations _ _ _ Finset.univ d hspanD fun t _ => ?_
    by_cases hun : IsUnit (a t * (b t * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (s t)))
    · obtain ⟨n₁, h₁⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.exists_isHomogeneousOfWeight_of_isHomogeneous (ha t).2
      obtain ⟨n₂, h₂⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.exists_isHomogeneousOfWeight_of_isHomogeneous (hb t).2
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.componentsIn_span_of_local Q hQ k hFG 𝔈 IS hR cc hspan hu hcc i _ (hOK i) (ha t).1 (hc'E t) hun h₁
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_mul h₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_algebraMap (s t))) hw n
    · have h0 : a t * (b t * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (s t)) = 0 := by
        by_contra h; exact hun (isUnit_iff_ne_zero.2 h)
      refine ⟨1, ?_⟩
      show _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio (a t * (b t * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (s t))) (cc i) ^ 1 * _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n w ∈ _
      rw [h0, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio, zero_mul, zero_pow one_ne_zero, zero_mul]
      exact Submodule.zero_mem _
  refine le_antisymm (Submodule.span_le.2 fun z hz => ?_) (Submodule.span_le.2 fun x hx => hx.1)
  obtain ⟨l, rfl⟩ := hz
  have hzr := (hXg _ (hX i l)).1
  rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.sum_component hzr]
  refine Submodule.sum_mem _ fun n _ => ?_
  by_cases h0 : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n (nnG i l) = 0
  · rw [h0]; exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨hcomp _ (Submodule.subset_span ⟨l, rfl⟩) n, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneous_of_isHomogeneousOfWeight (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_component n _) h0⟩

end

end

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.normalized_ideal_generators_homogeneous : _root_.Desingularization.FunctorialResolution.LaurentCharts.NormalizedIdealGeneratorsHomogeneous.{u} := by
  intro k _ _ _ p _ _ A _ _ _ r hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hRD hU1 hU2 hHS hD hFF
    hP hSp hII wt hwt mc cc hspan hu hcc mn nnG hCl hTie hOK i
  have _ := hft
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.isHomogeneouslyGenerated_normalized_generators k 𝔈 IS Q hRD.2.2.1 hRD.2.2.2.2.2.2.1 hSp hHS mc cc hspan hu hcc mn nnG
    (fun i l => (hCl.1 i l).1) hOK i

end

end Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.NormalizedIdealGeneratorsHomogeneous
