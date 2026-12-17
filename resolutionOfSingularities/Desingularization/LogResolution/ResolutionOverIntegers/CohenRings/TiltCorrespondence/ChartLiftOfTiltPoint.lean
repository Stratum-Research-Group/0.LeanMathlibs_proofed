import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.inj {R : Type*} [CommRing R] : Function.Injective (algebraMap R (FractionRing R)) :=
  IsLocalization.injective _ le_rfl

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.nontrivial (V : PerfectCompleteValuation p O) : Nontrivial O := by
  have _ := V
  exact CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).one_lt.ne'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.norm_algebraMap (V : PerfectCompleteValuation p O) (c : O) : fractionNorm V (algebraMap O (FractionRing O) c) = V.v c := by
  have := nontrivial V
  have hs := IsLocalization.sec_spec (nonZeroDivisors O) (algebraMap O (FractionRing O) c)
  rw [← map_mul] at hs
  have h := inj hs
  have hd : V.v ((IsLocalization.sec (nonZeroDivisors O) (algebraMap O (FractionRing O) c)).2 : O) ≠ 0 :=
    fun h0 => nonZeroDivisors.coe_ne_zero _ (V.eq_zero _ h0)
  unfold fractionNorm
  rw [← h, map_mul, mul_div_cancel_right₀ _ hd]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.exists_algebraMap_eq_of_norm_le_one (V : PerfectCompleteValuation p O) (z : FractionRing O) (hz : fractionNorm V z ≤ 1) :
    ∃ c : O, algebraMap O (FractionRing O) c = z := by
  have := nontrivial V
  have hs := IsLocalization.sec_spec (nonZeroDivisors O) z
  have hd : V.v ((IsLocalization.sec (nonZeroDivisors O) z).2 : O) ≠ 0 :=
    fun h0 => nonZeroDivisors.coe_ne_zero _ (V.eq_zero _ h0)
  have hle : V.v (IsLocalization.sec (nonZeroDivisors O) z).1 ≤
      V.v ((IsLocalization.sec (nonZeroDivisors O) z).2 : O) := by
    unfold fractionNorm at hz
    rwa [div_le_one₀ (pos_iff_ne_zero.2 hd)] at hz
  obtain ⟨c, hc⟩ := V.dvd_of_le _ _ hle
  refine ⟨c, ?_⟩
  have hu : IsUnit (algebraMap O (FractionRing O) ((IsLocalization.sec (nonZeroDivisors O) z).2 : O)) :=
    IsLocalization.map_units _ _
  apply hu.mul_right_cancel
  rw [hs, hc, map_mul]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.eq_zero_of_forall_pow_dvd (V : PerfectCompleteValuation p O) {ϖ : O} (h0 : ϖ ≠ 0) (h1 : V.v ϖ < 1) (d : O) (hd : ∀ m, ϖ ^ m ∣ d) : d = 0 := by
  have := V.complete ϖ h0 h1
  exact IsHausdorff.haus' (I := Ideal.span {ϖ}) d fun m => by
    rw [SModEq.zero, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.mem_span_singleton_pow_smul_top_iff_pow_dvd]; exact hd m

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.exists_limit_pow_dvd_sub_of_cauchy (V : PerfectCompleteValuation p O) {ϖ : O} (h0 : ϖ ≠ 0) (h1 : V.v ϖ < 1) (f : ℕ → O)
    (hf : ∀ m n, m ≤ n → ϖ ^ m ∣ f m - f n) : ∃ L : O, ∀ n, ϖ ^ n ∣ f n - L := by
  have := V.complete ϖ h0 h1
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {ϖ}) f fun {m n} hmn => by
    rw [SModEq.sub_mem, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.mem_span_singleton_pow_smul_top_iff_pow_dvd]; exact hf m n hmn
  exact ⟨L, fun n => by have := hL n; rwa [SModEq.sub_mem, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.mem_span_singleton_pow_smul_top_iff_pow_dvd] at this⟩

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart (p := p) Λ K kb Kb)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.boundaryMonomial : D.S := D.C.monomial

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.mkModP : D.S →+* D.S ⧸ Ideal.span {(p : D.S)} := Ideal.Quotient.mk _

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.ApproximatesModPAndPow (s : D.S) (m : ℕ) (x : D.Rb) : Prop :=
  ∃ y : D.S, mkModP D s - D.ιb x = mkModP D (boundaryMonomial D ^ m * y)

variable {D}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.exists_approx (s : D.S) (m : ℕ) : ∃ x, ApproximatesModPAndPow D s m x := by
  obtain ⟨x, y, h⟩ := (D.modπb m).1 s
  exact ⟨x, y, h⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.approx_mono {s : D.S} {m n : ℕ} {x : D.Rb} (h : ApproximatesModPAndPow D s n x) (hmn : m ≤ n) : ApproximatesModPAndPow D s m x := by
  obtain ⟨y, hy⟩ := h
  refine ⟨boundaryMonomial D ^ (n - m) * y, ?_⟩
  rw [hy, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hmn]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.exists_sub_eq_pow_mul_of_approx {s : D.S} {m : ℕ} {x x' : D.Rb} (h : ApproximatesModPAndPow D s m x) (h' : ApproximatesModPAndPow D s m x') :
    ∃ z : D.Rb, x - x' = D.πRb ^ m * z := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨y', hy'⟩ := h'
  refine (D.modπb m).2 (x - x') ⟨y' - y, ?_⟩
  have e1 : D.ιb (x - x') = mkModP D (boundaryMonomial D ^ m * (y' - y)) := by
    rw [map_sub]; simp only [map_mul, map_sub] at hy hy' ⊢; linear_combination hy' - hy
  exact e1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.approx_of_eq {s : D.S} {x : D.Rb} (h : mkModP D s = D.ιb x) (m : ℕ) : ApproximatesModPAndPow D s m x :=
  ⟨0, by rw [h, sub_self, mul_zero, map_zero]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.approx_add {s s' : D.S} {m : ℕ} {x x' : D.Rb} (h : ApproximatesModPAndPow D s m x) (h' : ApproximatesModPAndPow D s' m x') :
    ApproximatesModPAndPow D (s + s') m (x + x') := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨y', hy'⟩ := h'
  refine ⟨y + y', ?_⟩
  simp only [map_mul, map_add] at hy hy' ⊢; linear_combination hy + hy'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.approx_mul {s s' : D.S} {m : ℕ} {x x' : D.Rb} (h : ApproximatesModPAndPow D s m x) (h' : ApproximatesModPAndPow D s' m x') :
    ApproximatesModPAndPow D (s * s') m (x * x') := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨y', hy'⟩ := h'
  refine ⟨y * s' + s * y' - boundaryMonomial D ^ m * y * y', ?_⟩
  simp only [map_mul, map_add, map_sub] at hy hy' ⊢
  linear_combination (mkModP D s' - mkModP D (boundaryMonomial D ^ m) * mkModP D y') * hy + D.ιb x * hy'

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart (p := p) Λ K kb Kb) (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V kb Kb)
  (hR : ∀ x : D.Rb, (x : Kb) ∈ τP.R) (hv : ∀ x : D.Rb, τP.seminorm (x : Kb) ≤ 1)
include hR hv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.exists_algebraMap_eq_untiltHom (x : D.Rb) : ∃ c : O, algebraMap O (FractionRing O) c = τP.η ⟨x, hR x⟩ := by
  apply exists_algebraMap_eq_of_norm_le_one V
  have h := hv x
  simp only [TiltPoint.seminorm, dif_pos (hR x)] at h
  exact_mod_cast h

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.integralEtaFun (x : D.Rb) : O := Classical.choose (exists_algebraMap_eq_untiltHom V D τP hR hv x)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.algebraMap_integralChoice_eq (x : D.Rb) : algebraMap O (FractionRing O) (integralEtaFun V D τP hR hv x) = τP.η ⟨x, hR x⟩ :=
  Classical.choose_spec (exists_algebraMap_eq_untiltHom V D τP hR hv x)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.integralEtaHom : D.Rb →+* O where
  toFun := integralEtaFun V D τP hR hv
  map_one' := inj (by rw [algebraMap_integralChoice_eq, map_one, ← τP.η.map_one]; rfl)
  map_mul' x y := inj (by rw [map_mul, algebraMap_integralChoice_eq, algebraMap_integralChoice_eq, algebraMap_integralChoice_eq, ← map_mul]; rfl)
  map_zero' := inj (by rw [algebraMap_integralChoice_eq, map_zero, ← τP.η.map_zero]; rfl)
  map_add' x y := inj (by rw [map_add, algebraMap_integralChoice_eq, algebraMap_integralChoice_eq, algebraMap_integralChoice_eq, ← map_add]; rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.algebraMap_integralValue_eq (x : D.Rb) : algebraMap O (FractionRing O) (integralEtaHom V D τP hR hv x) = τP.η ⟨x, hR x⟩ :=
  algebraMap_integralChoice_eq V D τP hR hv x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.seminorm_coe_eq_valuation (x : D.Rb) : τP.seminorm (x : Kb) = (V.v (integralEtaHom V D τP hR hv x) : ℝ) := by
  simp only [TiltPoint.seminorm, dif_pos (hR x)]
  rw [← algebraMap_integralValue_eq V D τP hR hv x, norm_algebraMap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.pow_dvd_sub_of_approx {s : D.S} {m : ℕ} {x x' : D.Rb} (h : ApproximatesModPAndPow D s m x) (h' : ApproximatesModPAndPow D s m x') :
    integralEtaHom V D τP hR hv D.πRb ^ m ∣ integralEtaHom V D τP hR hv x - integralEtaHom V D τP hR hv x' := by
  obtain ⟨z, hz⟩ := exists_sub_eq_pow_mul_of_approx h h'
  rw [← map_sub, hz, map_mul, map_pow]
  exact dvd_mul_right _ _

variable (h0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.integralEtaHom V D τP hR hv D.πRb ≠ 0) (h1 : V.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.integralEtaHom V D τP hR hv D.πRb) < 1)
include h0 h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.exists_pow_dvd_sub_of_approx (s : D.S) : ∃ L : O, ∀ m x, ApproximatesModPAndPow D s m x →
    integralEtaHom V D τP hR hv D.πRb ^ m ∣ L - integralEtaHom V D τP hR hv x := by
  choose xs hxs using fun m => exists_approx s m
  obtain ⟨L, hL⟩ := exists_limit_pow_dvd_sub_of_cauchy V h0 h1 (fun m => integralEtaHom V D τP hR hv (xs m)) fun m n hmn =>
    pow_dvd_sub_of_approx V D τP hR hv (hxs m) (approx_mono (hxs n) hmn)
  refine ⟨L, fun m x hx => ?_⟩
  have h2 := pow_dvd_sub_of_approx V D τP hR hv (hxs m) hx
  have h3 := hL m
  have e3 : L - integralEtaHom V D τP hR hv x =
      (integralEtaHom V D τP hR hv (xs m) - integralEtaHom V D τP hR hv x) - (integralEtaHom V D τP hR hv (xs m) - L) := by ring
  rw [e3]
  exact dvd_sub h2 h3

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.limitFun (s : D.S) : O := Classical.choose (exists_pow_dvd_sub_of_approx V D τP hR hv h0 h1 s)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.pow_dvd_liftValue_sub (s : D.S) {m : ℕ} {x : D.Rb} (hx : ApproximatesModPAndPow D s m x) :
    integralEtaHom V D τP hR hv D.πRb ^ m ∣ limitFun V D τP hR hv h0 h1 s - integralEtaHom V D τP hR hv x :=
  Classical.choose_spec (exists_pow_dvd_sub_of_approx V D τP hR hv h0 h1 s) m x hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.liftValue_eq_of_approx (s : D.S) (L : O)
    (hL : ∀ m, ∃ x, ApproximatesModPAndPow D s m x ∧ integralEtaHom V D τP hR hv D.πRb ^ m ∣ L - integralEtaHom V D τP hR hv x) :
    limitFun V D τP hR hv h0 h1 s = L := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_pow_dvd V h0 h1 _ fun m => ?_
  obtain ⟨x, hx, hd⟩ := hL m
  have e3 : limitFun V D τP hR hv h0 h1 s - L =
      (limitFun V D τP hR hv h0 h1 s - integralEtaHom V D τP hR hv x) - (L - integralEtaHom V D τP hR hv x) := by ring
  rw [e3]
  exact dvd_sub (pow_dvd_liftValue_sub V D τP hR hv h0 h1 s hx) hd

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.liftValue_of_mkp_eq {s : D.S} {x : D.Rb} (h : mkModP D s = D.ιb x) :
    limitFun V D τP hR hv h0 h1 s = integralEtaHom V D τP hR hv x :=
  liftValue_eq_of_approx V D τP hR hv h0 h1 s _ fun m => ⟨x, approx_of_eq h m, by rw [sub_self]; exact dvd_zero _⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.limitHom : D.S →+* O where
  toFun := limitFun V D τP hR hv h0 h1
  map_one' := liftValue_of_mkp_eq V D τP hR hv h0 h1 (x := 1) (by rw [map_one, map_one]) |>.trans (map_one _)
  map_zero' := liftValue_of_mkp_eq V D τP hR hv h0 h1 (x := 0) (by rw [map_zero, map_zero]) |>.trans (map_zero _)
  map_add' s s' := liftValue_eq_of_approx V D τP hR hv h0 h1 _ _ fun m => by
    obtain ⟨x, hx⟩ := exists_approx s m
    obtain ⟨x', hx'⟩ := exists_approx s' m
    refine ⟨x + x', approx_add hx hx', ?_⟩
    have e3 : limitFun V D τP hR hv h0 h1 s + limitFun V D τP hR hv h0 h1 s' - integralEtaHom V D τP hR hv (x + x') =
        (limitFun V D τP hR hv h0 h1 s - integralEtaHom V D τP hR hv x) + (limitFun V D τP hR hv h0 h1 s' - integralEtaHom V D τP hR hv x') := by
      rw [map_add]; ring
    rw [e3]
    exact dvd_add (pow_dvd_liftValue_sub V D τP hR hv h0 h1 s hx) (pow_dvd_liftValue_sub V D τP hR hv h0 h1 s' hx')
  map_mul' s s' := liftValue_eq_of_approx V D τP hR hv h0 h1 _ _ fun m => by
    obtain ⟨x, hx⟩ := exists_approx s m
    obtain ⟨x', hx'⟩ := exists_approx s' m
    refine ⟨x * x', approx_mul hx hx', ?_⟩
    have e3 : limitFun V D τP hR hv h0 h1 s * limitFun V D τP hR hv h0 h1 s' - integralEtaHom V D τP hR hv (x * x') =
        (limitFun V D τP hR hv h0 h1 s - integralEtaHom V D τP hR hv x) * limitFun V D τP hR hv h0 h1 s' +
          integralEtaHom V D τP hR hv x * (limitFun V D τP hR hv h0 h1 s' - integralEtaHom V D τP hR hv x') := by
      rw [map_mul]; ring
    rw [e3]
    exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_liftValue_sub V D τP hR hv h0 h1 s hx) _)
      (dvd_mul_of_dvd_right (pow_dvd_liftValue_sub V D τP hR hv h0 h1 s' hx') _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.liftHom_of_mkp_eq {s : D.S} {x : D.Rb} (h : mkModP D s = D.ιb x) :
    limitHom V D τP hR hv h0 h1 s = integralEtaHom V D τP hR hv x :=
  liftValue_of_mkp_eq V D τP hR hv h0 h1 h

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsChartFormOfTiltPoint (V : PerfectCompleteValuation p O) (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb]
    [Field Kb] [Algebra kb Kb] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint V Λ K kb Kb := by
  intro _red D τP _hcompat hR hv hpos hlt
  have hvπ := seminorm_coe_eq_valuation V D τP hR hv D.πRb
  rw [hvπ] at hpos hlt
  have h1 : V.v (integralEtaHom V D τP hR hv D.πRb) < 1 := by exact_mod_cast hlt
  have h0 : integralEtaHom V D τP hR hv D.πRb ≠ 0 := by
    intro h
    rw [h, map_zero] at hpos
    exact lt_irrefl _ hpos
  have hof : ∀ (x : D.Rb) (s : D.S), Ideal.Quotient.mk _ s = D.ιb x →
      limitHom V D τP hR hv h0 h1 s = integralEtaHom V D τP hR hv x := fun x s h => liftHom_of_mkp_eq V D τP hR hv h0 h1 h
  refine ⟨limitHom V D τP hR hv h0 h1, hR, ?_, ?_⟩
  · have hx : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt D.C (limitHom V D τP hR hv h0 h1) = integralEtaHom V D τP hR hv D.πRb := by
      have e1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt D.C (limitHom V D τP hR hv h0 h1) = limitHom V D τP hR hv h0 h1 (boundaryMonomial D) := by
        simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt, boundaryMonomial, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_prod, map_pow]
      rw [e1]
      exact hof _ _ D.hπb.symm
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint, hx]
    exact ⟨h0, h1⟩
  · intro x s hs
    rw [hof x s hs, algebraMap_integralValue_eq]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
