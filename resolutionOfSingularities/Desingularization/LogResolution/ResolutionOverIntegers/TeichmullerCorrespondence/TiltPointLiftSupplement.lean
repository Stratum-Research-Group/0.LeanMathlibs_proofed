import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartLiftConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointLiftSupplement
section
open NNReal
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsChartFormOfTiltPoint.inj {R : Type*} [CommRing R] : Function.Injective (algebraMap R (FractionRing R)) :=
  IsLocalization.injective _ le_rfl

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.nontrivial_of_perfectCompleteValuation (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : Nontrivial O := by
  have _ := V
  exact CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).one_lt.ne'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.fractionFieldNorm_algebraMap (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (c : O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm V (algebraMap O (FractionRing O) c) = V.v c := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.nontrivial_of_perfectCompleteValuation V
  have hs := IsLocalization.sec_spec (nonZeroDivisors O) (algebraMap O (FractionRing O) c)
  rw [← map_mul] at hs
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsChartFormOfTiltPoint.inj hs
  have hd : V.v ((IsLocalization.sec (nonZeroDivisors O) (algebraMap O (FractionRing O) c)).2 : O) ≠ 0 :=
    fun h0 => nonZeroDivisors.coe_ne_zero _ (V.eq_zero _ h0)
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm
  rw [← h, map_mul, mul_div_cancel_right₀ _ hd]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.exists_algebraMap_eq_of_fractionFieldNorm_le_one (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (z : FractionRing O) (hz : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm V z ≤ 1) :
    ∃ c : O, algebraMap O (FractionRing O) c = z := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.nontrivial_of_perfectCompleteValuation V
  have hs := IsLocalization.sec_spec (nonZeroDivisors O) z
  have hd : V.v ((IsLocalization.sec (nonZeroDivisors O) z).2 : O) ≠ 0 :=
    fun h0 => nonZeroDivisors.coe_ne_zero _ (V.eq_zero _ h0)
  have hle : V.v (IsLocalization.sec (nonZeroDivisors O) z).1 ≤
      V.v ((IsLocalization.sec (nonZeroDivisors O) z).2 : O) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm at hz
    rwa [div_le_one₀ (pos_iff_ne_zero.2 hd)] at hz
  obtain ⟨c, hc⟩ := V.dvd_of_le _ _ hle
  refine ⟨c, ?_⟩
  have hu : IsUnit (algebraMap O (FractionRing O) ((IsLocalization.sec (nonZeroDivisors O) z).2 : O)) :=
    IsLocalization.map_units _ _
  apply hu.mul_right_cancel
  rw [hs, hc, map_mul]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.eq_zero_of_forall_pow_dvd (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ϖ : O} (h0 : ϖ ≠ 0) (h1 : V.v ϖ < 1) (d : O) (hd : ∀ m, ϖ ^ m ∣ d) : d = 0 := by
  have := V.complete ϖ h0 h1
  exact IsHausdorff.haus' (I := Ideal.span {ϖ}) d fun m => by
    rw [SModEq.zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.mem_span_singleton_pow_smul_top_iff_pow_dvd]; exact hd m

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.exists_limit_of_pow_dvd_sub (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ϖ : O} (h0 : ϖ ≠ 0) (h1 : V.v ϖ < 1) (f : ℕ → O)
    (hf : ∀ m n, m ≤ n → ϖ ^ m ∣ f m - f n) : ∃ L : O, ∀ n, ϖ ^ n ∣ f n - L := by
  have := V.complete ϖ h0 h1
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {ϖ}) f fun {m n} hmn => by
    rw [SModEq.sub_mem, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.mem_span_singleton_pow_smul_top_iff_pow_dvd]; exact hf m n hmn
  exact ⟨L, fun n => by have := hL n; rwa [SModEq.sub_mem, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.mem_span_singleton_pow_smul_top_iff_pow_dvd] at this⟩

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.uniformizerMonomial : D.S := ∏ i, D.C.coord i ^ D.C.α i

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.reduceModP : D.S →+* D.S ⧸ Ideal.span {(p : D.S)} := Ideal.Quotient.mk _

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.Approximates (s : D.S) (m : ℕ) (x : D.Rb) : Prop :=
  ∃ y : D.S, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.reduceModP D s - D.ιb x = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.reduceModP D (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.uniformizerMonomial D ^ m * y)

variable {D}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.exists_approximates (s : D.S) (m : ℕ) : ∃ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.Approximates D s m x := by
  obtain ⟨x, y, h⟩ := (D.modπb m).1 s
  exact ⟨x, y, h⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approximates_mono {s : D.S} {m n : ℕ} {x : D.Rb} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.Approximates D s n x) (hmn : m ≤ n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.Approximates D s m x := by
  obtain ⟨y, hy⟩ := h
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.uniformizerMonomial D ^ (n - m) * y, ?_⟩
  rw [hy, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hmn]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.exists_sub_eq_tiltUniformizer_pow_mul {s : D.S} {m : ℕ} {x x' : D.Rb} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.Approximates D s m x) (h' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.Approximates D s m x') :
    ∃ z : D.Rb, x - x' = D.πRb ^ m * z := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨y', hy'⟩ := h'
  refine (D.modπb m).2 (x - x') ⟨y' - y, ?_⟩
  have e1 : D.ιb (x - x') = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.reduceModP D (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.uniformizerMonomial D ^ m * (y' - y)) := by
    rw [map_sub]; simp only [map_mul, map_sub] at hy hy' ⊢; linear_combination hy' - hy
  exact e1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approximates_of_reduceModP_eq {s : D.S} {x : D.Rb} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.reduceModP D s = D.ιb x) (m : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.Approximates D s m x :=
  ⟨0, by rw [h, sub_self, mul_zero, map_zero]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approximates_add {s s' : D.S} {m : ℕ} {x x' : D.Rb} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.Approximates D s m x) (h' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.Approximates D s' m x') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.Approximates D (s + s') m (x + x') := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨y', hy'⟩ := h'
  refine ⟨y + y', ?_⟩
  simp only [map_mul, map_add] at hy hy' ⊢; linear_combination hy + hy'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approximates_mul {s s' : D.S} {m : ℕ} {x x' : D.Rb} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.Approximates D s m x) (h' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.Approximates D s' m x') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.Approximates D (s * s') m (x * x') := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨y', hy'⟩ := h'
  refine ⟨y * s' + s * y' - _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.uniformizerMonomial D ^ m * y * y', ?_⟩
  simp only [map_mul, map_add, map_sub] at hy hy' ⊢
  linear_combination (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.reduceModP D s' - _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.reduceModP D (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.uniformizerMonomial D ^ m) * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.reduceModP D y') * hy + D.ιb x * hy'

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb)
  (hR : ∀ x : D.Rb, (x : Kb) ∈ τP.R) (hv : ∀ x : D.Rb, τP.seminorm (x : Kb) ≤ 1)
include hR hv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.exists_algebraMap_eq_eval (x : D.Rb) : ∃ c : O, algebraMap O (FractionRing O) c = τP.η ⟨x, hR x⟩ := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.exists_algebraMap_eq_of_fractionFieldNorm_le_one V
  have h := hv x
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm, dif_pos (hR x)] at h
  exact_mod_cast h

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEval (x : D.Rb) : O := Classical.choose (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.exists_algebraMap_eq_eval V D τP hR hv x)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.algebraMap_tiltChartEval (x : D.Rb) : algebraMap O (FractionRing O) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEval V D τP hR hv x) = τP.η ⟨x, hR x⟩ :=
  Classical.choose_spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.exists_algebraMap_eq_eval V D τP hR hv x)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom : D.Rb →+* O where
  toFun := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEval V D τP hR hv
  map_one' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsChartFormOfTiltPoint.inj (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.algebraMap_tiltChartEval, map_one, ← τP.η.map_one]; rfl)
  map_mul' x y := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsChartFormOfTiltPoint.inj (by rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.algebraMap_tiltChartEval, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.algebraMap_tiltChartEval, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.algebraMap_tiltChartEval, ← map_mul]; rfl)
  map_zero' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsChartFormOfTiltPoint.inj (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.algebraMap_tiltChartEval, map_zero, ← τP.η.map_zero]; rfl)
  map_add' x y := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsChartFormOfTiltPoint.inj (by rw [map_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.algebraMap_tiltChartEval, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.algebraMap_tiltChartEval, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.algebraMap_tiltChartEval, ← map_add]; rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.algebraMap_tiltChartEvalHom (x : D.Rb) : algebraMap O (FractionRing O) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv x) = τP.η ⟨x, hR x⟩ :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.algebraMap_tiltChartEval V D τP hR hv x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.seminorm_eq_v_tiltChartEvalHom (x : D.Rb) : τP.seminorm (x : Kb) = (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv x) : ℝ) := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm, dif_pos (hR x)]
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.algebraMap_tiltChartEvalHom V D τP hR hv x, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.fractionFieldNorm_algebraMap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.pow_dvd_tiltChartEvalHom_sub_of_approximates {s : D.S} {m : ℕ} {x x' : D.Rb} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.Approximates D s m x) (h' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.Approximates D s m x') :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv D.πRb) ^ m ∣ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv x - _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv x' := by
  obtain ⟨z, hz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.exists_sub_eq_tiltUniformizer_pow_mul h h'
  rw [← map_sub, hz, map_mul, map_pow]
  exact dvd_mul_right _ _

variable (h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv D.πRb ≠ 0) (h1 : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv D.πRb) < 1)
include h0 h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.exists_pow_dvd_sub_tiltChartEvalHom (s : D.S) : ∃ L : O, ∀ m x, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.Approximates D s m x →
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv D.πRb) ^ m ∣ L - _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv x := by
  choose xs hxs using fun m => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.exists_approximates s m
  obtain ⟨L, hL⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.exists_limit_of_pow_dvd_sub V h0 h1 (fun m => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv (xs m)) fun m n hmn =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.pow_dvd_tiltChartEvalHom_sub_of_approximates V D τP hR hv (hxs m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approximates_mono (hxs n) hmn)
  refine ⟨L, fun m x hx => ?_⟩
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.pow_dvd_tiltChartEvalHom_sub_of_approximates V D τP hR hv (hxs m) hx
  have h3 := hL m
  have e3 : L - _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv x =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv (xs m) - _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv x) - (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv (xs m) - L) := by ring
  rw [e3]
  exact dvd_sub h2 h3

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimit (s : D.S) : O := Classical.choose (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.exists_pow_dvd_sub_tiltChartEvalHom V D τP hR hv h0 h1 s)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.pow_dvd_approxLimit_sub_of_approximates (s : D.S) {m : ℕ} {x : D.Rb} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.Approximates D s m x) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv D.πRb) ^ m ∣ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimit V D τP hR hv h0 h1 s - _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv x :=
  Classical.choose_spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.exists_pow_dvd_sub_tiltChartEvalHom V D τP hR hv h0 h1 s) m x hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimit_eq_of_forall_approximates (s : D.S) (L : O)
    (hL : ∀ m, ∃ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.Approximates D s m x ∧ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv D.πRb) ^ m ∣ L - _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv x) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimit V D τP hR hv h0 h1 s = L := by
  rw [← sub_eq_zero]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.eq_zero_of_forall_pow_dvd V h0 h1 _ fun m => ?_
  obtain ⟨x, hx, hd⟩ := hL m
  have e3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimit V D τP hR hv h0 h1 s - L =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimit V D τP hR hv h0 h1 s - _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv x) - (L - _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv x) := by ring
  rw [e3]
  exact dvd_sub (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.pow_dvd_approxLimit_sub_of_approximates V D τP hR hv h0 h1 s hx) hd

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimit_eq_tiltChartEvalHom_of_reduceModP_eq {s : D.S} {x : D.Rb} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.reduceModP D s = D.ιb x) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimit V D τP hR hv h0 h1 s = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv x :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimit_eq_of_forall_approximates V D τP hR hv h0 h1 s _ fun m => ⟨x, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approximates_of_reduceModP_eq h m, by rw [sub_self]; exact dvd_zero _⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimitHom : D.S →+* O where
  toFun := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimit V D τP hR hv h0 h1
  map_one' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimit_eq_tiltChartEvalHom_of_reduceModP_eq V D τP hR hv h0 h1 (x := 1) (by rw [map_one, map_one]) |>.trans (map_one _)
  map_zero' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimit_eq_tiltChartEvalHom_of_reduceModP_eq V D τP hR hv h0 h1 (x := 0) (by rw [map_zero, map_zero]) |>.trans (map_zero _)
  map_add' s s' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimit_eq_of_forall_approximates V D τP hR hv h0 h1 _ _ fun m => by
    obtain ⟨x, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.exists_approximates s m
    obtain ⟨x', hx'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.exists_approximates s' m
    refine ⟨x + x', _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approximates_add hx hx', ?_⟩
    have e3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimit V D τP hR hv h0 h1 s + _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimit V D τP hR hv h0 h1 s' - _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv (x + x') =
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimit V D τP hR hv h0 h1 s - _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv x) + (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimit V D τP hR hv h0 h1 s' - _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv x') := by
      rw [map_add]; ring
    rw [e3]
    exact dvd_add (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.pow_dvd_approxLimit_sub_of_approximates V D τP hR hv h0 h1 s hx) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.pow_dvd_approxLimit_sub_of_approximates V D τP hR hv h0 h1 s' hx')
  map_mul' s s' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimit_eq_of_forall_approximates V D τP hR hv h0 h1 _ _ fun m => by
    obtain ⟨x, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.exists_approximates s m
    obtain ⟨x', hx'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.exists_approximates s' m
    refine ⟨x * x', _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approximates_mul hx hx', ?_⟩
    have e3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimit V D τP hR hv h0 h1 s * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimit V D τP hR hv h0 h1 s' - _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv (x * x') =
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimit V D τP hR hv h0 h1 s - _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv x) * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimit V D τP hR hv h0 h1 s' +
          _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv x * (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimit V D τP hR hv h0 h1 s' - _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv x') := by
      rw [map_mul]; ring
    rw [e3]
    exact dvd_add (dvd_mul_of_dvd_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.pow_dvd_approxLimit_sub_of_approximates V D τP hR hv h0 h1 s hx) _)
      (dvd_mul_of_dvd_right (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.pow_dvd_approxLimit_sub_of_approximates V D τP hR hv h0 h1 s' hx') _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimitHom_eq_tiltChartEvalHom_of_reduceModP_eq {s : D.S} {x : D.Rb} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.reduceModP D s = D.ιb x) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimitHom V D τP hR hv h0 h1 s = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv x :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimit_eq_tiltChartEvalHom_of_reduceModP_eq V D τP hR hv h0 h1 h

end

end

section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltPoint_lifts (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb]
    [Field Kb] [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsChartFormOfTiltPoint V Λ K kb Kb := by
  intro _red D τP _hcompat hR hv hpos hlt hkb
  have hvπ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.seminorm_eq_v_tiltChartEvalHom V D τP hR hv D.πRb
  rw [hvπ] at hpos hlt
  have h1 : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv D.πRb) < 1 := by exact_mod_cast hlt
  have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv D.πRb ≠ 0 := by
    intro h
    rw [h, map_zero] at hpos
    exact lt_irrefl _ hpos
  have hof : ∀ (x : D.Rb) (s : D.S), Ideal.Quotient.mk _ s = D.ιb x →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimitHom V D τP hR hv h0 h1 s = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv x := fun x s h => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimitHom_eq_tiltChartEvalHom_of_reduceModP_eq V D τP hR hv h0 h1 h
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimitHom V D τP hR hv h0 h1, hR, ?_, ?_, ?_⟩
  · intro a s hs
    rw [← D.ιkb] at hs
    rw [hof _ s hs]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsChartFormOfTiltPoint.inj
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.algebraMap_tiltChartEvalHom, hkb a]
  · have hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimitHom V D τP hR hv h0 h1) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.tiltChartEvalHom V D τP hR hv D.πRb := by
      have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimitHom V D τP hR hv h0 h1) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.approxLimitHom V D τP hR hv h0 h1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.uniformizerMonomial D) := by
        simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.uniformizerMonomial, map_prod, map_pow]
      rw [e1]
      exact hof _ _ D.hπb.symm
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint, hx]
    exact ⟨h0, h1⟩
  · intro x s hs
    rw [hof x s hs, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.algebraMap_tiltChartEvalHom]

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointLiftSupplement
