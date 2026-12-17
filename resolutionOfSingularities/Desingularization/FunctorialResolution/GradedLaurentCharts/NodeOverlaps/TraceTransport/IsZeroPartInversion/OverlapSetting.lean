import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.EvenPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildSaturation
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapDegreeZeroSide
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapRatios
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.RootFactorization
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion.OverlapSetting
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.mem_span_of_le_of_mem_span {X V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hXV : X ≤ V) {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hx : x ∈ Submodule.span X {w | w ∈ G ∧ w ∈ X}) : x ∈ Submodule.span V {w | w ∈ G ∧ w ∈ V} := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨hy.1, hXV hy.2⟩
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul s a _ ha =>
    have := Submodule.smul_mem (Submodule.span V {w | w ∈ G ∧ w ∈ V}) (⟨s, hXV s.2⟩ : V) ha
    rw [Subalgebra.smul_def] at this ⊢
    exact this

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.exists_mem_idealOfSet_of_mem_span (X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hx : x ∈ Submodule.span X {w | w ∈ G ∧ w ∈ X}) : ∃ h : x ∈ X, (⟨x, h⟩ : X) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet X G := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨hy.2, Ideal.subset_span hy.1⟩
  | zero =>
    refine ⟨X.zero_mem, ?_⟩
    have e : (⟨0, X.zero_mem⟩ : X) = 0 := Subtype.ext (by simp)
    rw [e]; exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet X G).zero_mem
  | add a b _ _ ha hb =>
    refine ha.elim fun h1 m1 => hb.elim fun h2 m2 => ⟨X.add_mem h1 h2, ?_⟩
    have e : (⟨a + b, X.add_mem h1 h2⟩ : X) = ⟨a, h1⟩ + ⟨b, h2⟩ := Subtype.ext (by simp)
    rw [e]; exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet X G).add_mem m1 m2
  | smul s a _ ha =>
    refine ha.elim fun h1 m1 => ?_
    have e : s • a = (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * a := by rw [Subalgebra.smul_def, smul_eq_mul]
    refine ⟨e ▸ X.mul_mem s.2 h1, ?_⟩
    have e2 : (⟨s • a, e ▸ X.mul_mem s.2 h1⟩ : X) = s * ⟨a, h1⟩ := Subtype.ext (by simp [e])
    rw [e2]; exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet X G).mul_mem_left s m1

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.exists_pow_mul_mem_span_of_mem_span_monomialInverted {Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Q : K} (hQ : Q ≠ 0) (hQY : (single 0 Q : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Y)
    {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hG : G ⊆ Y) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hx : x ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted Y Q 0) {w | w ∈ G ∧ w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted Y Q 0}) :
    ∃ M0 : ℕ, ∀ M, M0 ≤ M → x * single 0 Q ^ M ∈ Submodule.span Y {w | w ∈ G ∧ w ∈ Y} := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    refine ⟨0, fun M _ => ?_⟩
    have := Submodule.smul_mem (Submodule.span Y {w | w ∈ G ∧ w ∈ Y}) (⟨_, Y.pow_mem hQY M⟩ : Y)
      (Submodule.subset_span (⟨hy.1, hG hy.1⟩ : y ∈ {w | w ∈ G ∧ w ∈ Y}))
    rw [Subalgebra.smul_def, smul_eq_mul] at this
    rw [mul_comm]; exact this
  | zero => exact ⟨0, fun M _ => by rw [zero_mul]; exact Submodule.zero_mem _⟩
  | add a b _ _ ha hb =>
    refine ha.elim fun M1 h1 => hb.elim fun M2 h2 => ⟨max M1 M2, fun M hM => ?_⟩
    rw [add_mul]
    exact Submodule.add_mem _ (h1 M (le_of_max_le_left hM)) (h2 M (le_of_max_le_right hM))
  | smul s a _ ha =>
    refine ha.elim fun M1 h1 => (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.exists_mul_pow_mem hQ hQY s.2).elim fun N hN => ⟨N + M1, fun M hM => ?_⟩
    have e : (s • a) * single 0 Q ^ M = ((s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single 0 Q ^ N) * (a * single 0 Q ^ (M - N)) := by
      rw [Subalgebra.smul_def, smul_eq_mul, mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [e]
    have := Submodule.smul_mem (Submodule.span Y {w | w ∈ G ∧ w ∈ Y}) (⟨_, hN N le_rfl⟩ : Y) (h1 (M - N) (by omega))
    rw [Subalgebra.smul_def, smul_eq_mul] at this
    exact this

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.mem_idealOfSet_of_pow_mul_mem {U : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Q : K} (hQ : Q ≠ 0) (hiQ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse Q 0 ∈ U) {S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hy : y ∈ U) (M : ℕ) (hz : y * single 0 Q ^ M ∈ S) (hzU : y * single 0 Q ^ M ∈ U) :
    (⟨y, hy⟩ : U) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U S := by
  have e : (⟨y, hy⟩ : U) = ⟨_, hzU⟩ * ⟨_, hiQ⟩ ^ M := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow]
    rw [mul_assoc, ← mul_pow, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse Q 0 hQ, one_pow, mul_one]
  rw [e]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span hz)

structure _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion (D : Fin r) (X' U V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Q : K) : Prop where
  ne_zero : Q ≠ 0
  single_mem_zeroPart : (single 0 Q : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X'
  ambient_eq : V = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted X' Q 0
  zeroPart_eq : U = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X') Q 0

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion.monomialInverse_mem {D : Fin r} {X' U V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Q : K} (hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion D X' U V Q) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse Q 0 ∈ U := hS.zeroPart_eq ▸ Algebra.subset_adjoin (Or.inr rfl)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion.zeroPart_le {D : Fin r} {X' U V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Q : K} (hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion D X' U V Q) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X' ≤ U := hS.zeroPart_eq ▸ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion.single_mem {D : Fin r} {X' U V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Q : K} (hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion D X' U V Q) :
    (single 0 Q : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ X' := ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D X' _).1 hS.single_mem_zeroPart).1

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion.exists_pow_mul_mem_zeroPart {D : Fin r} {X' U V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Q : K} (hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion D X' U V Q)
    {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hyV : y ∈ V) (hyW : y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D) :
    ∃ M0 : ℕ, ∀ M, M0 ≤ M → y * single 0 Q ^ M ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X' := by
  have h := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.exists_mul_pow_mem hS.ne_zero hS.single_mem (hS.ambient_eq ▸ hyV)
  refine h.elim fun M0 hM0 => ⟨M0, fun M hM => (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D X' _).2 ⟨hM0 M hM, ?_⟩⟩
  exact Subalgebra.mul_mem _ hyW (Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.constants_le_weightZero D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _)) _)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion.mem_idealOfSet_contraction_of_mem_span {D : Fin r} {X' U V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Q : K} (hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion D X' U V Q)
    {G' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hG' : G' ⊆ X') {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hyU : y ∈ U) (hyV : y ∈ V) (hyW : y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D)
    (hy : y ∈ Submodule.span V {w | w ∈ G' ∧ w ∈ V}) : (⟨y, hyU⟩ : U) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X' G') := by
  have h1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.exists_pow_mul_mem_span_of_mem_span_monomialInverted hS.ne_zero hS.single_mem hG' (hS.ambient_eq ▸ hy)
  refine h1.elim fun M1 hM1 => (hS.exists_pow_mul_mem_zeroPart hyV hyW).elim fun M2 hM2 => ?_
  have hz := hM1 (max M1 M2) (le_max_left _ _)
  have hz0 := hM2 (max M1 M2) (le_max_right _ _)
  have hb := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.exists_mem_idealOfSet_of_mem_span X' hz
  refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.mem_idealOfSet_of_pow_mul_mem hS.ne_zero hS.monomialInverse_mem hyU (max M1 M2) ⟨hz0, hb.choose, hb.choose_spec⟩ (hS.zeroPart_le hz0)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion.mem_idealOfSet_contraction_strictTransformSet {D : Fin r} {X X' U V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Q : K} (hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion D X' U V Q)
    (hXV : X ≤ V) {a a' : K} {μ μ' : Fin r → ℤ} (hf : single μ a ∈ X) (hf' : single μ' a' ∈ X')
    (ha : a ≠ 0) (hff : single μ' a' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a μ ∈ V) {G G' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    (hGG : ∀ w ∈ G, w ∈ V → w ∈ Submodule.span V {w | w ∈ G' ∧ w ∈ V}) (hG' : G' ⊆ X')
    {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hyU : y ∈ U) (hy : y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G)) :
    (⟨y, hyU⟩ : U) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X' a' μ' G')) := by
  have hy0 := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D X y).1 hy.1
  have hyV : y ∈ V := hXV hy0.1
  have h1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.exists_pow_mul_mem_span_of_strictTransformSet hf G _ hy.2.choose_spec
  refine h1.elim fun n hn => ?_
  have h2 : y * single μ a ^ n ∈ Submodule.span V {w | w ∈ G' ∧ w ∈ V} :=
    Submodule.span_le.2 (by intro w hw; exact hGG w hw.1 hw.2) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.mem_span_of_le_of_mem_span hXV hn)
  have h3 : y * single μ' a' ^ n ∈ Submodule.span V {w | w ∈ G' ∧ w ∈ V} := by
    have e : y * single μ' a' ^ n = (single μ' a' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a μ) ^ n * (y * single μ a ^ n) := by
      have En : (single μ a * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a μ) ^ n = 1 := by rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse a μ ha, one_pow]
      linear_combination (-(y * single μ' a' ^ n)) * En
    rw [e]
    have := Submodule.smul_mem (Submodule.span V {w | w ∈ G' ∧ w ∈ V}) (⟨_, V.pow_mem hff n⟩ : V) h2
    rw [Subalgebra.smul_def, smul_eq_mul] at this
    exact this
  have h4 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.exists_pow_mul_mem_span_of_mem_span_monomialInverted hS.ne_zero hS.single_mem hG' (hS.ambient_eq ▸ h3)
  refine h4.elim fun M1 hM1 => (hS.exists_pow_mul_mem_zeroPart hyV hy0.2).elim fun M2 hM2 => ?_
  set M := max M1 M2
  have hz := hM1 M (le_max_left _ _)
  have hz0 := hM2 M (le_max_right _ _)
  have hz1 := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D X' _).1 hz0
  have hst : y * single 0 Q ^ M ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X' a' μ' G' := by
    refine ⟨hz1.1, n, _, hz, ?_⟩
    ring
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.mem_idealOfSet_of_pow_mul_mem hS.ne_zero hS.monomialInverse_mem hyU M ⟨hz0, hz1.1, Ideal.subset_span hst⟩ (hS.zeroPart_le hz0)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion.mem_idealOfSet_contraction_singleton {D : Fin r} {X X' U V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Q : K} (hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion D X' U V Q)
    (hXV : X ≤ V) {a a' : K} {μ μ' : Fin r → ℤ} (hf' : single μ' a' ∈ X')
    (ha' : a' ≠ 0) (hff : single μ a * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a' μ' ∈ V)
    {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hyU : y ∈ U) (hy : y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X {single μ a}) :
    (⟨y, hyU⟩ : U) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X' {single μ' a'}) := by
  have hy0 := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D X y).1 hy.1
  have h1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.idealOfSet_le_span hXV _ _ hy.2.choose_spec
  have h2 : y ∈ Submodule.span V {w | w ∈ ({single μ' a'} : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∧ w ∈ V} := by
    refine Submodule.span_le.2 (fun w hw => ?_) h1
    have hw1 : w = single μ a := hw.1
    have e : w = (single μ a * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a' μ') * single μ' a' := by
      rw [hw1, mul_assoc, mul_comm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a' μ'), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse a' μ' ha', mul_one]
    rw [e]
    have := Submodule.smul_mem (Submodule.span V {w | w ∈ ({single μ' a'} : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∧ w ∈ V})
      (⟨_, hff⟩ : V) (Submodule.subset_span ⟨rfl, (hS.ambient_eq ▸ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted hf' : single μ' a' ∈ V)⟩)
    rw [Subalgebra.smul_def, smul_eq_mul] at this
    exact this
  exact hS.mem_idealOfSet_contraction_of_mem_span (Set.singleton_subset_iff.2 hf') hyU (hXV hy0.1) hy0.2 h2

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion.OverlapSetting
