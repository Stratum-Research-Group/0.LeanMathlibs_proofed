import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ProductChartData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ProductChartBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorusVarietyExistence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.AdjoinInverseChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.Domination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.MixedLaurentExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TorusTorsorChart
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
namespace HomogeneousParts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}

theorem pow_mem_component (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading k K j) {s : K} {l : Fin j → ℤ} (hs : s ∈ G.pc l) (n : ℕ) :
    s ^ n ∈ G.pc (n • l) := by
  induction n with
  | zero => simpa using G.one
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact G.mul _ _ _ _ ih hs

theorem prod_mem_component (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading k K j) {ι : Type} (s : Finset ι) (x : ι → K) (w : ι → Fin j → ℤ) :
    (∀ i ∈ s, x i ∈ G.pc (w i)) → ∏ i ∈ s, x i ∈ G.pc (∑ i ∈ s, w i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using G.one
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact G.mul _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem finsupp_prod_pow_mem_component (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading k K j) {N : ℕ} (β : Fin N → K) (wβ : Fin N → Fin j → ℤ)
    (hβ : ∀ b, β b ∈ G.pc (wβ b)) (d : Fin N →₀ ℕ) :
    (d.prod fun i e => β i ^ e) ∈ G.pc (∑ b, d b • wβ b) := by
  classical
  unfold Finsupp.prod
  have := prod_mem_component G d.support (fun i => β i ^ d i) (fun i => d i • wβ i)
    (fun i _ => pow_mem_component G (hβ i) (d i))
  convert this using 2
  exact (Finset.sum_subset (Finset.subset_univ _)
    (fun i _ hi => by rw [Finsupp.notMem_support_iff.1 hi, zero_smul])).symm

theorem aeval_map_mem_component_zero (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading k K j) {N : ℕ} (β : Fin N → K) (wβ : Fin N → Fin j → ℤ)
    (hβ : ∀ b, β b ∈ G.pc (wβ b)) {R : Type u} [CommRing R] (f : R →+* K) (H : MvPolynomial (Fin N) R)
    (hH : ∀ d ∈ H.support, ∃ w', f (H.coeff d) ∈ G.pc w' ∧ w' + ∑ b, d b • wβ b = 0) :
    MvPolynomial.aeval β (MvPolynomial.map f H) ∈ G.pc 0 := by
  classical
  rw [MvPolynomial.as_sum H, map_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨w', hw', hsum⟩ := hH d hd
  rw [MvPolynomial.map_monomial, MvPolynomial.aeval_monomial, Algebra.algebraMap_self,
    RingHom.id_apply, ← hsum]
  exact G.mul _ _ _ _ hw' (finsupp_prod_pow_mem_component G β wβ hβ d)

abbrev homogeneousPart (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading k K j) (A : Subalgebra k K) : Submodule k K :=
  ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A

theorem mul_mem_homogeneousPart (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading k K j) (A : Subalgebra k K) {x y : K} (hx : x ∈ homogeneousPart G A)
    (hy : y ∈ homogeneousPart G A) : x * y ∈ homogeneousPart G A := by
  refine Submodule.iSup_induction (motive := fun x => x * y ∈ homogeneousPart G A) _ hx ?_ (by simp) ?_
  · intro l x hxl
    refine Submodule.iSup_induction (motive := fun y => x * y ∈ homogeneousPart G A) _ hy ?_ (by simp) ?_
    · intro l' y hyl
      obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hxl
      obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.1 hyl
      exact Submodule.mem_iSup_of_mem (l + l') (Submodule.mem_inf.2 ⟨G.mul _ _ _ _ hx1 hy1,
        (Subalgebra.mem_toSubmodule A).2 (A.mul_mem ((Subalgebra.mem_toSubmodule A).1 hx2)
          ((Subalgebra.mem_toSubmodule A).1 hy2))⟩)
    · intro a b ha hb
      rw [mul_add]
      exact Submodule.add_mem _ ha hb
  · intro a b ha hb
    rw [add_mul]
    exact Submodule.add_mem _ ha hb

theorem isGradedSubalgebra_of_eq_adjoin (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading k K j) (A : Subalgebra k K) (T : Set K)
    (hA : A = Algebra.adjoin k T) (hT : ∀ t ∈ T, t ∈ homogeneousPart G A) : G.IsGradedSubalgebra A := by
  intro x hx
  have hx' : x ∈ Algebra.adjoin k T := by rw [← hA]; exact hx
  change x ∈ homogeneousPart G A
  clear hx
  induction hx' using Algebra.adjoin_induction with
  | mem x hx => exact hT x hx
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.2 ⟨G.one,
      (Subalgebra.mem_toSubmodule A).2 A.one_mem⟩))
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy => exact mul_mem_homogeneousPart G A hx hy

theorem mem_homogeneousPart_of_mem_component (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading k K j) (A : Subalgebra k K) {x : K} (l : Fin j → ℤ)
    (h1 : x ∈ G.pc l) (h2 : x ∈ A) : x ∈ homogeneousPart G A :=
  Submodule.mem_iSup_of_mem l (Submodule.mem_inf.2 ⟨h1, (Subalgebra.mem_toSubmodule A).2 h2⟩)
end

end HomogeneousParts
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
