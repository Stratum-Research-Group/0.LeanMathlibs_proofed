import Desingularization.FunctorialResolution.GradedLaurentCharts.BaseChangeProperties
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CombinationSpan
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion.OverlapSetting
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealFlatBaseChange
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeMap
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.ofCoeff_mapRange_eq_coefficientMap (φ : K →+* K') (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :
    AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero f.coeff) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ f := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.ofCoeff_mapRange_eq φ f

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_single (φ : K →+* K') (n : Fin r → ℤ) (c : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single n (φ c) := by
  simp [mapRingHom_single]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_monomialInverse (φ : K →+* K') (c : K) (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ c) n := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_single, map_inv₀]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange {φ : K →+* K'} {B : Set K'} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R := Algebra.subset_adjoin (Or.inl ⟨x, hx, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.ofCoeff_mapRange_eq_coefficientMap φ x⟩)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.single_mem_baseChange_of_mem {φ : K →+* K'} {B : Set K'} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {b : K'} (hb : b ∈ B) :
    (single 0 b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R := Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.baseChange_mono {φ : K →+* K'} {B : Set K'} {R S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (h : R ≤ S) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B S :=
  Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono h))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_combinationSpan_of_mem_baseChange {φ : K →+* K'} {B : Set K'} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r}
    (hz : z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) : z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.combinationSpan φ B R := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.mem_combinationSpan φ B R z hz

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.constants_mem_weightZeroSubalgebra {B : Set K'} (D : Fin r) {c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r} (hc : c ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B)) : c ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K' r D := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_iff]
  intro n hn
  have := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra_degree_zero B c hc hn
  rw [Set.mem_singleton_iff] at this
  rw [this]; rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_weightZeroSubalgebra (φ : K →+* K') (D : Fin r) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K' r D := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_iff] at hx ⊢
  intro n hn
  refine hx n ?_
  rw [Finsupp.mem_support_iff] at hn ⊢
  intro h0; apply hn
  simp [coeff_mapRingHom, h0]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.directionProjection_coefficientMap (φ : K →+* K') (D : Fin r) (c : ℤ) (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ f) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c f) := by
  rw [← coeff_inj]
  ext n
  simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coeff_directionProjection, coeff_mapRingHom]
  split_ifs <;> simp

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_span_constants_of_mem_span_baseChange {φ : K →+* K'} {B : Set K'} {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    (hS : ∀ x ∈ X, ∀ s ∈ S, x * s ∈ S) {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r}
    (hz : z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ '' S)) :
    z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ '' S) := by
  induction hz using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul β y hyX hy =>
    clear hyX
    rw [Subalgebra.smul_def, smul_eq_mul]
    have hβ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_combinationSpan_of_mem_baseChange β.2
    generalize (β : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = b at hβ ⊢
    induction hβ using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, rfl⟩ := hw
      induction hy using Submodule.span_induction with
      | mem y' hy' =>
        obtain ⟨s, hs, rfl⟩ := hy'
        rw [← map_mul]
        exact Submodule.subset_span ⟨_, hS _ x.2 s hs, rfl⟩
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
      | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_span_zeroPart_of_mem_span {φ : K →+* K'} {B : Set K'} {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (D : Fin r) {S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    (hS : ∀ x ∈ X, ∀ s ∈ S, x * s ∈ S) (hSp : ∀ s ∈ S, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D 0 s ∈ S) {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r}
    (hz : z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ '' S)) (hzW : z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K' r D) :
    z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ '' {s | s ∈ S ∧ s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D}) := by
  have h1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_span_constants_of_mem_span_baseChange hS hz
  have key : ∀ w ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ '' S), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D 0 w ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ '' {s | s ∈ S ∧ s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D}) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s, hs, rfl⟩ := hy
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.directionProjection_coefficientMap]
      exact Submodule.subset_span ⟨_, ⟨hSp s hs, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero_mem_weightZero D 0 s rfl⟩, rfl⟩
    | zero => rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha =>
      have hcW : (c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K' r D := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.constants_mem_weightZeroSubalgebra D c.2
      have hcZ : (c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) := ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra_le φ B X c.2, hcW⟩
      rw [Subalgebra.smul_def, smul_eq_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero_mul_weightZero D hcW]
      have := Submodule.smul_mem _ (⟨c, hcZ⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X)) ha
      rwa [Subalgebra.smul_def, smul_eq_mul] at this
  have := key z h1
  rwa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero_of_weightZero D hzW] at this

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.exists_mem_idealOfSet_of_mem_span {Y U : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hYU : Y ≤ U) {T : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hTU : T ⊆ U)
    {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hz : z ∈ Submodule.span Y T) : ∃ h : z ∈ U, (⟨z, h⟩ : U) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U T := by
  induction hz using Submodule.span_induction with
  | mem y hy => exact ⟨hTU hy, Ideal.subset_span hy⟩
  | zero =>
    refine ⟨U.zero_mem, ?_⟩
    have e : (⟨0, U.zero_mem⟩ : U) = 0 := rfl
    rw [e]; exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U T).zero_mem
  | add a b _ _ ha hb =>
    refine ha.elim fun h1 m1 => hb.elim fun h2 m2 => ⟨U.add_mem h1 h2, ?_⟩
    have e : (⟨a + b, U.add_mem h1 h2⟩ : U) = ⟨a, h1⟩ + ⟨b, h2⟩ := rfl
    rw [e]; exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U T).add_mem m1 m2
  | smul s a _ ha =>
    refine ha.elim fun h1 m1 => ?_
    have e : s • a = (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * a := by rw [Subalgebra.smul_def, smul_eq_mul]
    have hm : s • a ∈ U := e ▸ U.mul_mem (hYU s.2) h1
    refine ⟨hm, ?_⟩
    have e2 : (⟨s • a, hm⟩ : U) = ⟨s, hYU s.2⟩ * ⟨a, h1⟩ := Subtype.ext (by simp [e])
    rw [e2]; exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U T).mul_mem_left _ m1

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.idealOfSet_le_of_mem {U : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {T T' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    (h : ∀ y (hy : y ∈ U), y ∈ T → (⟨y, hy⟩ : U) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U T') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U T ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U T' :=
  Ideal.span_le.2 fun y hy => h y.1 y.2 hy

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeMap
