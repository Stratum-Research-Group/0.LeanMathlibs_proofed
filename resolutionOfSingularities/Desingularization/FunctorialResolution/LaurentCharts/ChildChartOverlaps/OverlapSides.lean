import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.EvenPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildNormalizedBlowup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.OverlapWeights
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapDegreeZeroSide
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapRatios
import Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.CentersAcrossOverlaps
import Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.DegreeZeroLocalization
import Desingularization.FunctorialResolution.LaurentCharts.ColumnChartDefinitions
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
namespace Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.OverlapSides
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.le_gradedChart (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (b : ℕ) (c : K) (n : Fin r → ℤ) :
    R ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R ρ b c n := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.mul_monomialInverse_mem_gradedChart {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {b : ℕ} {c : K} {n : Fin r → ℤ} {y : R}
    (hy : y ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ b) : (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R ρ b c n :=
  Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)

end

section

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.overlap_side {R R' U : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {S T : Subalgebra A (FractionRing A)}
    {s s' : ℕ} {e : Fin s → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} {e' : Fin s' → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r}
    {ρ ρ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} {cπ cπ' : FractionRing A} {nπ nπ' : Fin r → ℤ}
    {τ τ' : Fin r → FractionRing A} {b : ℕ}
    (hI : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariant R e ρ cπ nπ τ b) (hI' : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariant R' e' ρ' cπ' nπ' τ' b)
    {c c' : FractionRing A} {m m' : Fin r → ℤ} (hc : c ≠ 0) (hm : single m c ∈ R)
    (hc' : c' ≠ 0) (hm' : single m' c' ∈ R')
    (hU : U = Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ R'))
    (hT : U = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m) (hT' : U = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R' c' m') (hsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U {ρ} = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U {ρ'})
    (hT0 : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart U : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) '' (S : Set (FractionRing A)))
    (hST : S ≤ T) {f f' : FractionRing A × (Fin r → ℤ)}
    (hf : f.1 ≠ 0 ∧ ∃ h : single f.2 f.1 ∈ R, (⟨_, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ b)
    (hf' : f'.1 ≠ 0 ∧ ∃ h : single f'.2 f'.1 ∈ R', (⟨_, h⟩ : R') ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R' ρ' b)
    (hGT : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ f.1 f.2 * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ' f'.1 f'.2)⁻¹ ∈ T) :
    ∃ (cQ : FractionRing A) (wQ : Fin r → ℤ), cQ ≠ 0 ∧ single wQ cQ ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R ρ b f.1 f.2 ∧
      Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R ρ b f.1 f.2 : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R' ρ' b f'.1 f'.2) =
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R ρ b f.1 f.2) cQ wQ ∧ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ cQ wQ)⁻¹ ∈ T ∧
      single f'.2 f'.1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f.1 f.2 ∈
        Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R ρ b f.1 f.2 : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R' ρ' b f'.1 f'.2) := by
  have := hI.2.2.1.2.1
  have := hI'.2.2.1.2.1
  have hτ : ∀ D, τ D ≠ 0 := fun D => (hI.2.2.2.2.2.2.2.2.1 D).1
  have hτ' : ∀ D, τ' D ≠ 0 := fun D => (hI'.2.2.2.2.2.2.2.2.1 D).1
  have hf1 : f.1 ≠ 0 := hf.1
  have hf1' : f'.1 ≠ 0 := hf'.1
  have hRR1 : R ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R ρ b f.1 f.2 := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.le_gradedChart R ρ b f.1 f.2
  have hR'R1' : R' ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R' ρ' b f'.1 f'.2 := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.le_gradedChart R' ρ' b f'.1 f'.2
  set R1 := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R ρ b f.1 f.2 with hR1
  set R1' := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R' ρ' b f'.1 f'.2 with hR1'
  set U1 := Algebra.adjoin k ((R1 : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ R1') with hU1
  have hR1U1 : R1 ≤ U1 := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  have hR1'U1 : R1' ≤ U1 := fun _ hx => Algebra.subset_adjoin (Or.inr hx)
  have hUU1 : U ≤ U1 := by rw [hU]; exact Algebra.adjoin_mono (Set.union_subset_union hRR1 hR'R1')
  have hRU : R ≤ U := by rw [hT]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted
  have hR'U : R' ≤ U := by rw [hT']; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted
  have hih : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m ∈ U := by rw [hT]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.monomialInverse_mem_homogeneousLocalization _ _ _
  have hih' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' m' ∈ U := by rw [hT']; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.monomialInverse_mem_homogeneousLocalization _ _ _
  have hG := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse f.1 f.2 hf1
  obtain ⟨M, y, hy, hyv⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.gradedCenter_across_overlap hI'.2.2.1.1 hI.2.2.1.1 hI'.2.2.1.2.2.1 hI.2.2.1.2.2.1 hc' hm' hc hm hT' hT
    hsp.symm ⟨_, hf'.2.fst⟩ hf'.2.snd
  obtain ⟨M2, y2, hy2, hy2v⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.gradedCenter_across_overlap hI.2.2.1.1 hI'.2.2.1.1 hI.2.2.1.2.2.1 hI'.2.2.1.2.2.1 hc hm hc' hm' hT hT'
    hsp ⟨_, hf.2.fst⟩ hf.2.snd
  have hyq : (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f.1 f.2 ∈ R1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.mul_monomialInverse_mem_gradedChart hy
  have hy2q : (y2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f'.1 f'.2 ∈ R1' := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.mul_monomialInverse_mem_gradedChart hy2
  have EM := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.monomialInverse_pow_mul_single_pow hc m M
  have EM2 := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.monomialInverse_pow_mul_single_pow hc' m' M2
  have gq1 : single f'.2 f'.1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f.1 f.2 ∈ U1 := by
    have e0 : (single f'.2 f'.1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f.1 f.2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) =
        ((y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f.1 f.2) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m ^ M := by
      rw [hyv]; linear_combination (-(single f'.2 f'.1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f.1 f.2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) * EM
    rw [e0]; exact U1.mul_mem (hR1U1 hyq) (U1.pow_mem (hUU1 hih) _)
  have gq2 : single f.2 f.1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f'.1 f'.2 ∈ U1 := by
    have e0 : (single f.2 f.1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f'.1 f'.2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) =
        ((y2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f'.1 f'.2) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' m' ^ M2 := by
      rw [hy2v]; linear_combination (-(single f.2 f.1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f'.1 f'.2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) * EM2
    rw [e0]; exact U1.mul_mem (hR1'U1 hy2q) (U1.pow_mem (hUU1 hih') _)
  set cQ := f'.1 * c ^ (M + 1) * f.1⁻¹ with hcQ
  set wQ := f'.2 + (M + 1) • m - f.2 with hwQ
  have hcQ0 : cQ ≠ 0 := mul_ne_zero (mul_ne_zero hf1' (pow_ne_zero _ hc)) (inv_ne_zero hf1)
  have hQeq : (single wQ cQ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single m c * ((y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f.1 f.2) := by
    rw [hyv]; simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_pow, single_mul_single]
    congr 1
    · rw [hwQ, succ_nsmul]; abel
    · rw [hcQ]; ring
  have hQ : single wQ cQ ∈ R1 := by rw [hQeq]; exact R1.mul_mem (hRR1 hm) hyq
  have EQ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse cQ wQ hcQ0
  have hEh := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse c m hc
  have hiQ_U1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cQ wQ ∈ U1 := by
    have e0 : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cQ wQ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) =
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m ^ (M + 1) * (single f.2 f.1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f'.1 f'.2) := by
      simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_pow, single_mul_single]
      congr 1
      · rw [hwQ, smul_neg]; abel
      · rw [hcQ]; simp only [mul_inv, inv_inv, inv_pow]; ring
    rw [e0]; exact U1.mul_mem (U1.pow_mem (hUU1 hih) _) gq2
  have hiQ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cQ wQ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R1 cQ wQ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.monomialInverse_mem_homogeneousLocalization _ _ _
  have hR1V : R1 ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R1 cQ wQ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted
  have hihV : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R1 cQ wQ := by
    have e0 : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cQ wQ * ((y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f.1 f.2) := by
      linear_combination (-(_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) * EQ + (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cQ wQ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m) * hQeq +
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cQ wQ * ((y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f.1 f.2)) * hEh
    rw [e0]; exact Subalgebra.mul_mem _ hiQ (hR1V hyq)
  have hUV : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R1 cQ wQ :=
    Algebra.adjoin_le (Set.union_subset (fun _ hx => hR1V (hRR1 hx)) (Set.singleton_subset_iff.2 hihV))
  have hR'V : R' ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R1 cQ wQ := fun x hx => hUV (by rw [← hT]; exact hR'U hx)
  have hggV : single f.2 f.1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f'.1 f'.2 ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R1 cQ wQ := by
    have e0 : (single f.2 f.1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f'.1 f'.2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cQ wQ * single m c ^ (M + 1) := by
      simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_pow, single_mul_single]
      congr 1
      · rw [hwQ]; abel
      · rw [hcQ]; field_simp
    rw [e0]; exact Subalgebra.mul_mem _ hiQ (Subalgebra.pow_mem _ (hR1V (hRR1 hm)) _)
  have hR1'V : R1' ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R1 cQ wQ := by
    refine Algebra.adjoin_le (Set.union_subset (fun _ hx => hR'V hx) ?_)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨M3, z, hz, hzv⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.gradedCenter_across_overlap hI'.2.2.1.1 hI.2.2.1.1 hI'.2.2.1.2.2.1 hI.2.2.1.2.2.1 hc' hm' hc hm hT'
      hT hsp.symm x hx
    have EM3 := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.monomialInverse_pow_mul_single_pow hc m M3
    show (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f'.1 f'.2 ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R1 cQ wQ
    have e0 : (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f'.1 f'.2 = ((z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f.1 f.2) *
        (single f.2 f.1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f'.1 f'.2) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m ^ M3 := by
      rw [hzv]
      linear_combination (-((x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f'.1 f'.2 * (single f.2 f.1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f.1 f.2))) * EM3 +
        (-((x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f'.1 f'.2)) * hG
    rw [e0]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hR1V (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.mul_monomialInverse_mem_gradedChart hz)) hggV)
      (Subalgebra.pow_mem _ hihV _)
  have hV1 : U1 ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R1 cQ wQ := Algebra.adjoin_le (Set.union_subset (fun _ hx => hR1V hx) (fun _ hx => hR1'V hx))
  have hnq : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ cQ wQ)⁻¹ = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ f.1 f.2 * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ' f'.1 f'.2)⁻¹) *
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.weightsRatio τ τ' (-f'.2) * ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ c m)⁻¹) ^ (M + 1)) := by
    rw [hcQ, hwQ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.normQuotient_mul_pow_div hτ, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.normQuotient_mul_weightsRatio hτ' τ f'.1 f'.2, ← _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.ratioMonomial_inv]
    simp only [mul_inv, inv_inv, inv_pow]
    ring
  have hz1 : (single 0 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.weightsRatio τ τ' (-f'.2) * ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ c m)⁻¹) ^ (M + 1)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ U := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_zero_mul, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.single_zero_pow, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_normQuotient_inv, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_weightsRatio]
    exact U.mul_mem (U.mul_mem (hRU (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.tauMonomial_mem_of_columnInvariant hI _)) (hR'U (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.tauMonomial_mem_of_columnInvariant hI' _)))
      (U.pow_mem (U.mul_mem (U.pow_mem hih 2) (hRU (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.tauMonomial_mem_of_columnInvariant hI _))) _)
  have hnqT : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ cQ wQ)⁻¹ ∈ T := by
    rw [hnq]; exact T.mul_mem hGT (hST (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_chart_of_single_zero_mem hT0 hz1))
  exact ⟨cQ, wQ, hcQ0, hQ, le_antisymm hV1 (Algebra.adjoin_le (Set.union_subset (fun _ hx => hR1U1 hx)
    (Set.singleton_subset_iff.2 hiQ_U1))), hnqT, gq1⟩

end

end

end Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.OverlapSides
