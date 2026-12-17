import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapDegreeZeroSide
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapPiInverse
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapRatios
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapChartSide
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.overlap_side_conditions {R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {C C' : Subalgebra A (FractionRing A)}
    {s s' : ℕ} {zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {zG' : Fin s' → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    {cπ cπ' : FractionRing A} {nπ nπ' : Fin r → ℤ} {τ τ' : Fin r → FractionRing A} {Dset : Finset (Fin r)}
    {dG dG' : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG) (hI' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R' zG' cπ' nπ' τ' Dset dG')
    (hC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) '' (C : Set (FractionRing A)))
    (hC' : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) '' (C' : Set (FractionRing A)))
    {c c' : FractionRing A} {m m' : Fin r → ℤ} (hc : c ≠ 0) (hm : single m c ∈ R)
    (hc' : c' ≠ 0) (hm' : single m' c' ∈ R') (hTT : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R' c' m')
    (hT0 : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      (fun x => single 0 x) '' (Algebra.adjoin A ((C : Set (FractionRing A)) ∪ C') : Set (FractionRing A)))
    {D : Fin r} {a a' : FractionRing A} {μ μ' : Fin r → ℤ} (ha : a ≠ 0) (hf : single μ a ∈ R) (ha' : a' ≠ 0)
    (hf' : single μ' a' ∈ R') (hft : (⟨_, hf⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) (hft' : (⟨_, hf'⟩ : R') ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R') :
    ∃ Qv : FractionRing A, Qv ≠ 0 ∧ (single 0 Qv : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R a μ) ∧
      Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R a μ) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪
          _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R' a' μ')) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R a μ)) Qv 0 ∧
      Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R a μ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R' a' μ') =
          _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R a μ) Qv 0 ∧
      (∃ x' : FractionRing A, (single 0 x' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R' a' μ') ∧
        ∃ s ∈ Algebra.adjoin A ((C : Set (FractionRing A)) ∪ C'), Qv⁻¹ = x' * s) ∧
      single μ a * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a' μ' ∈
        Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R a μ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R' a' μ') := by
  have hto : ∀ z : R', z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R' →
      ∃ M : ℕ, ∃ y : R, y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R ∧ (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * single m c ^ M = y :=
    fun z hz => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.exists_mem_traceIdeal_of_monomialInverted_eq hI.1 hI.2.1 hI'.1 hI'.2.1 hc hm hc' hm' hTT D z hz
  have H1 := hto _ hft'
  have H2 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.exists_mem_traceIdeal_of_monomialInverted_eq hI'.1 hI'.2.1 hI.1 hI.2.1 hc' hm' hc hm hTT.symm D _ hft
  refine H1.elim fun N hN => hN.elim fun y hy => H2.elim fun N' hN' => hN'.elim fun y' hy' => ?_
  have he : single (μ' + N • m - μ) (a' * c ^ N * a⁻¹) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R a μ := by
    have e : (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a μ = single (μ' + N • m - μ) (a' * c ^ N * a⁻¹) := by
      rw [← hy.2]; simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_pow, single_mul_single, sub_eq_add_neg]
    rw [← e]; exact Algebra.subset_adjoin (Or.inr ⟨y, hy.1, rfl⟩)
  have he' : single (μ + N' • m' - μ') (a * c' ^ N' * a'⁻¹) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R' a' μ' := by
    have e : (y' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a' μ' = single (μ + N' • m' - μ') (a * c' ^ N' * a'⁻¹) := by
      rw [← hy'.2]; simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_pow, single_mul_single, sub_eq_add_neg]
    rw [← e]; exact Algebra.subset_adjoin (Or.inr ⟨y', hy'.1, rfl⟩)
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.degreeZeroPart_side_eq_of_monomialInverted_eq hI hI' hC hC' hc hm hc' hm' hTT hT0 ha hf ha' hf' hto he he'

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapChartSide
