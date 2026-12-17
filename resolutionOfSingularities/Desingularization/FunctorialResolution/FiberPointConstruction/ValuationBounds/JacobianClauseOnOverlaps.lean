import Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.PairRings
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.FiberPointConstruction.ChartOverlaps
import Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.ReesDegrees
import Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.NormalizedIdealsAtPoints
import Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.RefinedCharts
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterionIntegralClosure
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.SmoothPairIndependence.SecondCenterNorms
namespace Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.JacobianClauseOnOverlaps
universe u

section

noncomputable section

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.jacobianClause_of_overlap_of_setup (hO : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChartOverlapsNormal.{u}) (k : Type u) [Field k] [PerfectField k] {A K : Type u} [CommRing A]
    [Algebra k A] [CommRing K] [Algebra A K] [Algebra.FiniteType k A] [IsReduced A] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K}
    {𝔈 : Submodule A K} {𝔞 IS : Ideal A} (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (hC : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsRegularChain 𝔞 𝔈 IS C)
    (hJI : _root_.Desingularization.FunctorialResolution.GeneratorIdealsIntegrallyClosed (fun i : (Σ i, Fin (C.centerCount i)) => C.secondChartAlgebra i.1 i.2) (fun i => Set.range (C.jetGenerator i.1 i.2)))
    {B KB : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B] [CommRing KB] [Algebra B KB]
    (P : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.SmoothPair k A K Q 𝔞 IS B KB) (𝔈B : Submodule B KB) (hRB : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum P.baseData 𝔈B (IS.map P.firstMap))
    (i : Fin C.chartCount) (l : Fin (C.centerCount i)) (i' : Fin C.chartCount) (l' : Fin (C.centerCount i'))
    (hnn : Submodule.span (Algebra.adjoin B ((P.firstFractionMap '' (C.chartAlgebra i : Set K)) ∪ P.secondFractionMap '' (C.chartAlgebra i' : Set K)))
          (P.firstFractionMap '' Set.range (C.centerGenerator i)) =
        Submodule.span (Algebra.adjoin B ((P.firstFractionMap '' (C.chartAlgebra i : Set K)) ∪ P.secondFractionMap '' (C.chartAlgebra i' : Set K)))
          (P.secondFractionMap '' Set.range (C.centerGenerator i')))
    {u : K} {g : A} (hu : u ∈ 𝔈) (huu : IsUnit u) (hg : g ∈ IS) (hgu : IsUnit (algebraMap A K g))
    (hpt : (∀ z : KB, IsIntegral (Algebra.adjoin B ((P.firstFractionMap '' (C.secondChartAlgebra i l : Set K)) ∪ P.secondFractionMap '' (C.secondChartAlgebra i' l' : Set K))) z →
          z ∈ Algebra.adjoin B ((P.firstFractionMap '' (C.secondChartAlgebra i l : Set K)) ∪ P.secondFractionMap '' (C.secondChartAlgebra i' l' : Set K))) →
      ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ η : Algebra.adjoin B ((P.firstFractionMap '' (C.secondChartAlgebra i l : Set K)) ∪ P.secondFractionMap '' (C.secondChartAlgebra i' l' : Set K)) →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ,
        (∀ c : k, η (algebraMap B _ (algebraMap k B c)) = algebraMap k (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) c) →
        (∀ z : Algebra.adjoin B ((P.firstFractionMap '' (C.secondChartAlgebra i l : Set K)) ∪ P.secondFractionMap '' (C.secondChartAlgebra i' l' : Set K)),
          (z : KB) = P.firstFractionMap (algebraMap A K g * (u * (u * algebraMap A K g) * Ring.inverse (C.chartGenerator i))) → η z ≠ 0) →
        sSup ((fun z => _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η z)) '' {z | (z : KB) ∈ P.firstFractionMap '' Set.range (C.jetGenerator i l)}) =
          sSup ((fun z => _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η z)) '' {z | (z : KB) ∈ P.secondFractionMap '' Set.range (C.jetGenerator i' l')})) :
    Submodule.span (Algebra.adjoin B ((P.firstFractionMap '' (C.secondChartAlgebra i l : Set K)) ∪ P.secondFractionMap '' (C.secondChartAlgebra i' l' : Set K)))
        (P.firstFractionMap '' Set.range (C.jetGenerator i l)) =
      Submodule.span (Algebra.adjoin B ((P.firstFractionMap '' (C.secondChartAlgebra i l : Set K)) ∪ P.secondFractionMap '' (C.secondChartAlgebra i' l' : Set K)))
        (P.secondFractionMap '' Set.range (C.jetGenerator i' l')) := by
  set Dv := Algebra.adjoin B ((P.firstFractionMap '' (C.secondChartAlgebra i l : Set K)) ∪ P.secondFractionMap '' (C.secondChartAlgebra i' l' : Set K)) with hDv
  have hO' := hO k A K Q 𝔈 𝔞 IS hR C hC hJI B KB P 𝔈B hRB i l i' l' hnn
  simp only [← hDv] at hO'
  obtain ⟨hDic, hNoeth, hFT, hIC, hicla, hiclb⟩ := hO'
  let _ : Algebra k Dv := ((algebraMap B Dv).comp (algebraMap k B)).toAlgebra
  obtain ⟨hspan, hcu, -, hJG, -, -, ⟨e, he⟩, -, -⟩ := hC.1
  have hX₁ : ∀ f ∈ C.secondChartAlgebra i l, P.firstFractionMap f ∈ Dv := fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩)
  have hX₂ : ∀ f ∈ C.secondChartAlgebra i' l', P.secondFractionMap f ∈ Dv := fun f hf => Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)
  have hG₁ : Set.range (C.jetGenerator i l) ⊆ C.secondChartAlgebra i l := by rintro _ ⟨m, rfl⟩; exact (hJG i l m).1
  have hG₂ : Set.range (C.jetGenerator i' l') ⊆ C.secondChartAlgebra i' l' := by rintro _ ⟨m, rfl⟩; exact (hJG i' l' m).1
  have hφ₁ : ∀ x : A, P.firstFractionMap (algebraMap A K x) = algebraMap B KB (P.firstMap x) := fun x => RingHom.congr_fun P.isBaseChange_first.1 x
  have hφ₂ : ∀ x : A, P.secondFractionMap (algebraMap A K x) = algebraMap B KB (P.secondMap x) := fun x => RingHom.congr_fun P.isBaseChange_second.1 x
  set aa : Ideal Dv := Ideal.span {z : Dv | (z : KB) ∈ P.firstFractionMap '' Set.range (C.jetGenerator i l)} with haa
  set bb : Ideal Dv := Ideal.span {z : Dv | (z : KB) ∈ P.secondFractionMap '' Set.range (C.jetGenerator i' l')} with hbb
  set w : K := u * (u * algebraMap A K g) * Ring.inverse (C.chartGenerator i) with hw
  have hwX : w ∈ C.chartAlgebra i :=
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.ratio_mem_chart C hspan i (Submodule.mul_mem_mul hu (Submodule.mul_mem_mul hu ⟨g, hg, rfl⟩))
  have hwD : P.firstFractionMap w ∈ Dv := hX₁ _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.mem_refinedChart_of_mem_chart C i l hwX)
  have hTX : algebraMap A K g * w ∈ C.chartAlgebra i := (C.chartAlgebra i).mul_mem ((C.chartAlgebra i).algebraMap_mem g) hwX
  set T : Dv := ⟨P.firstFractionMap (algebraMap A K g * w), hX₁ _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.mem_refinedChart_of_mem_chart C i l hTX)⟩ with hTdef
  have hTsplit : T = algebraMap B Dv (P.firstMap g) * ⟨_, hwD⟩ :=
    Subtype.ext (show P.firstFractionMap (algebraMap A K g * w) = algebraMap B KB (P.firstMap g) * P.firstFractionMap w by rw [map_mul, hφ₁])
  have hTu : IsUnit (T : KB) :=
    (hgu.mul ((huu.mul (huu.mul hgu)).mul (hcu i).ringInverse)).map P.firstFractionMap
  have hTnzd : T ∈ nonZeroDivisors Dv := by
    have key : ∀ x : Dv, x * T = 0 → x = 0 := by
      intro x hx
      apply Subtype.ext
      have : (x : KB) * (T : KB) = 0 := by
        rw [← Subalgebra.coe_mul, hx]; rfl
      simpa using (hTu.mul_left_eq_zero).1 this
    exact mem_nonZeroDivisors_iff.2 ⟨fun x hx => key x (by rw [mul_comm]; exact hx), key⟩
  have hTKe : (algebraMap A K g * w) ^ e ∈ Submodule.span (C.secondChartAlgebra i l) (Set.range (C.jetGenerator i l)) := by
    have h1 := he i l (g ^ e) (Ideal.pow_mem_pow hg e)
    have hwe : w ^ e ∈ C.secondChartAlgebra i l := (C.secondChartAlgebra i l).pow_mem (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.mem_refinedChart_of_mem_chart C i l hwX) e
    have h2 := Submodule.smul_mem _ (⟨_, hwe⟩ : C.secondChartAlgebra i l) h1
    rw [Subalgebra.smul_def] at h2
    rw [mul_pow, ← map_pow, mul_comm]; exact h2
  have hTa : T ^ e ∈ aa := by
    obtain ⟨z, hz, hz'⟩ := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.exists_mem_ideal_of_mem_span (C.secondChartAlgebra i l) _ P.firstFractionMap Dv hX₁ hG₁ hTKe
    have : z = T ^ e := by
      apply Subtype.ext
      rw [hz', map_pow]; rfl
    rw [← this]; exact hz
  have hmap₂ : ∀ a ∈ IS ^ e, algebraMap B Dv (P.secondMap a) ∈ bb := by
    intro a ha
    obtain ⟨z, hz, hz'⟩ := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.exists_mem_ideal_of_mem_span (C.secondChartAlgebra i' l') _ P.secondFractionMap Dv hX₂ hG₂ (he i' l' a ha)
    have : z = algebraMap B Dv (P.secondMap a) := Subtype.ext (hz'.trans (hφ₂ a))
    rw [← this]; exact hz
  have hTb : T ^ e ∈ bb := by
    have h1 : P.firstMap g ∈ IS.map P.secondMap := by rw [← P.map_center_eq]; exact Ideal.mem_map_of_mem _ hg
    have h2 : P.firstMap g ^ e ∈ (IS ^ e).map P.secondMap := by rw [Ideal.map_pow]; exact Ideal.pow_mem_pow h1 e
    have h3 : (IS ^ e).map P.secondMap ≤ bb.comap (algebraMap B Dv) := by
      rw [Ideal.map_le_iff_le_comap]; exact hmap₂
    have h4 := h3 h2
    rw [Ideal.mem_comap, map_pow] at h4
    rw [hTsplit, mul_pow]
    exact Ideal.mul_mem_right _ _ h4
  have hnrm : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ y : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnArc k κ Dv T, _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y aa = _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y bb := by
    intro κ _ _ hκ y
    rw [haa, hbb, _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.norm_ideal_span_eq_sSup, _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.norm_ideal_span_eq_sSup]
    refine hpt hDic κ hκ (y.toAlgHom : Dv →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (fun c => y.toAlgHom.commutes c) ?_
    intro z hz
    have : z = T := Subtype.ext hz
    rw [this]
    exact y.parameter_ne_zero
  have hab : aa = bb := _root_.Desingularization.FunctorialResolution.FormalTubes.ideal_eq_of_forall_norm_eq k Dv T aa bb hNoeth hIC hFT hTnzd ⟨e, hTa⟩ ⟨e, hTb⟩ hicla hiclb hnrm
  refine _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.span_eq_of_ideal_span_eq Dv ?_ ?_ hab
  · rintro _ ⟨g, hg, rfl⟩; exact hX₁ g (hG₁ hg)
  · rintro _ ⟨g, hg, rfl⟩; exact hX₂ g (hG₂ hg)

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.JacobianClauseOnOverlaps
