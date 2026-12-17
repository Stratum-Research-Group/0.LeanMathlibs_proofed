import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.RegularityTransfer.RegularityTransfer
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.RelativeIntegralClosure
namespace Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.ChartEquivalences
universe u

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv (f : K) (hf : IsUnit f) : K ≃ₐ[A] Localization.Away f :=
  (IsLocalization.atUnit K (Localization.Away f) f hf).restrictScalars A

theorem _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv_apply (f : K) (hf : IsUnit f) (x : K) :
    _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv (A := A) f hf x = algebraMap K (Localization.Away f) x :=
  (IsLocalization.atUnit K (Localization.Away f) f hf).commutes x

theorem _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.invSelf_eq_algebraMap_ringInverse (f : K) (hf : IsUnit f) :
    IsLocalization.Away.invSelf (S := Localization.Away f) f = algebraMap K _ (Ring.inverse f) := by
  have h1 : IsLocalization.Away.invSelf (S := Localization.Away f) f * algebraMap K _ f = 1 := by
    rw [mul_comm]; exact IsLocalization.Away.mul_invSelf f
  have h2 : algebraMap K (Localization.Away f) f * algebraMap K _ (Ring.inverse f) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel _ hf, map_one]
  exact left_inv_eq_right_inv h1 h2

theorem _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.ratio_mem_adjoin (G : Set K) (f : K) {g : K} (hg : g ∈ Submodule.span A G) :
    g * Ring.inverse f ∈ Algebra.adjoin A (Set.range (algebraMap A K) ∪ (fun n => n * Ring.inverse f) '' G) := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
  | zero => rw [zero_mul]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Subalgebra.add_mem _ hx hy
  | smul a x _ hx =>
    rw [Algebra.smul_def, mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) hx

theorem _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.mem_normalizedChart_iff (G : Set K) (f : K) (hf : IsUnit f) (x : Localization.Away f) :
    x ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (Submodule.span A G) f ↔
      (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv (A := A) f hf).symm x ∈ _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (Set.range (algebraMap A K)) G f := by
  have hinv := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.invSelf_eq_algebraMap_ringInverse f hf
  constructor
  · intro hx
    have hx' : IsIntegral (Algebra.adjoin A {x | ∃ g ∈ Submodule.span A G,
        x = algebraMap K (Localization.Away f) g * IsLocalization.Away.invSelf f}) x := by
      simpa [_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway, mem_integralClosure_iff] using hx
    have h2 := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.RegularityTransfer.isIntegral_map_subalgebra (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv (A := A) f hf).symm.toAlgHom _ hx'
    have h3 := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.isIntegral_of_subset (F := Algebra.adjoin A (Set.range (algebraMap A K) ∪
      (fun n => n * Ring.inverse f) '' G)) ?_ h2
    · simpa [_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra, mem_integralClosure_iff] using h3
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.1 hy
      refine (Algebra.adjoin_le (S := Subalgebra.comap (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv (A := A) f hf).symm.toAlgHom
        (Algebra.adjoin A (Set.range (algebraMap A K) ∪ (fun n => n * Ring.inverse f) '' G))) ?_) hz
      rintro w ⟨g, hg, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_comap]
      change (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv (A := A) f hf).symm _ ∈ _
      rw [hinv, ← map_mul, ← _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv_apply (A := A) f hf, AlgEquiv.symm_apply_apply]
      exact _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.ratio_mem_adjoin G f hg
  · intro hx
    have hx' : IsIntegral (Algebra.adjoin A (Set.range (algebraMap A K) ∪
        (fun n => n * Ring.inverse f) '' G)) ((_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv (A := A) f hf).symm x) := by
      simpa [_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra, mem_integralClosure_iff] using hx
    have h2 := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.RegularityTransfer.isIntegral_map_subalgebra (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv (A := A) f hf).toAlgHom _ hx'
    have h3 := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.isIntegral_of_subset (F := Algebra.adjoin A {x | ∃ g ∈ Submodule.span A G,
        x = algebraMap K (Localization.Away f) g * IsLocalization.Away.invSelf f}) ?_ h2
    · have h4 : (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv (A := A) f hf).toAlgHom ((_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv (A := A) f hf).symm x) = x :=
        (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv (A := A) f hf).apply_symm_apply x
      rw [h4] at h3
      simpa [_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway, mem_integralClosure_iff] using h3
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.1 hy
      refine (Algebra.adjoin_le (S := Subalgebra.comap (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv (A := A) f hf).toAlgHom
        (Algebra.adjoin A {x | ∃ g ∈ Submodule.span A G,
          x = algebraMap K (Localization.Away f) g * IsLocalization.Away.invSelf f})) ?_) hz
      rintro w (⟨a, rfl⟩ | ⟨g, hg, rfl⟩) <;> rw [SetLike.mem_coe, Subalgebra.mem_comap]
      · change _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv (A := A) f hf (algebraMap A K a) ∈ _
        rw [AlgEquiv.commutes]
        exact Subalgebra.algebraMap_mem _ a
      · change _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv (A := A) f hf (g * Ring.inverse f) ∈ _
        refine Algebra.subset_adjoin ⟨g, Submodule.subset_span hg, ?_⟩
        rw [_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv_apply, map_mul, hinv]

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.integralClosureEquivNormalizedChart (G : Set K) (f : K) (hf : IsUnit f) :
    _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (Set.range (algebraMap A K)) G f ≃+* _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (Submodule.span A G) f where
  toFun y := ⟨_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv (A := A) f hf (y : K), (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.mem_normalizedChart_iff G f hf _).2 (by simp)⟩
  invFun z := ⟨(_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv (A := A) f hf).symm z, (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.mem_normalizedChart_iff G f hf _).1 z.2⟩
  left_inv y := Subtype.ext ((_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv (A := A) f hf).symm_apply_apply (y : K))
  right_inv z := Subtype.ext ((_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv (A := A) f hf).apply_symm_apply z)
  map_mul' a b := Subtype.ext (map_mul (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv (A := A) f hf) (a : K) b)
  map_add' a b := Subtype.ext (map_add (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv (A := A) f hf) (a : K) b)

theorem _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.integralClosureEquivNormalizedChart_symm_algebraMap (G : Set K) (f : K) (hf : IsUnit f) (a : A) :
    (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.integralClosureEquivNormalizedChart G f hf).symm (algebraMap A (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (Submodule.span A G) f) a) =
      algebraMap A (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (Set.range (algebraMap A K)) G f) a :=
  Subtype.ext ((_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.awayEquiv (A := A) f hf).symm.commutes a)

theorem _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.isRegularLocalRing_of_normalizedChart (IS : Ideal A) (G : Set K) (f : K) (hf : IsUnit f)
    (hreg : ∀ (𝔓 : Ideal (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (Submodule.span A G) f)) [𝔓.IsPrime],
      ¬ IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (Submodule.span A G) f)) ≤ 𝔓 →
        IsRegularLocalRing (Localization.AtPrime 𝔓))
    (q : Ideal (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (Set.range (algebraMap A K)) G f)) [q.IsPrime]
    (hq : ¬ IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (Set.range (algebraMap A K)) G f)) ≤ q) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  rw [Ideal.map_le_iff_le_comap] at hq
  obtain ⟨s₀, hs₀, hs₀q⟩ := SetLike.not_le_iff_exists.1 hq
  rw [Ideal.mem_comap] at hs₀q
  have hP : ¬ IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (Submodule.span A G) f)) ≤
      q.comap (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.integralClosureEquivNormalizedChart G f hf).symm := by
    intro h
    have h' := h (Ideal.mem_map_of_mem _ hs₀)
    rw [Ideal.mem_comap, _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.integralClosureEquivNormalizedChart_symm_algebraMap] at h'
    exact hs₀q h'
  exact _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.RegularityTransfer.isRegularLocalRing_of_ringEquiv (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.integralClosureEquivNormalizedChart G f hf).symm q _ rfl (hreg _ hP)

end

end Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.ChartEquivalences
