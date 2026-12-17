import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.CompletedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfUntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ChartAdicCompletion
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.AdicCompleteQuotientLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable {p : ℕ} [Fact p.Prime]

theorem exists_quotient_lift_of_isAdicComplete {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {π : IdealSheaf Λ K} {U : PointSpace Λ K}
    (c : ZariskiChart p π U) {B : Type u} [CommRing B] (π' : B) [IsAdicComplete (Ideal.span {π'}) B]
    (g : c.A →+* B) (hπ : g (∏ i, c.xA i ^ c.C.α i) = π') :
    ∃ ψ : (c.S ⧸ Ideal.span {c.C.definingEquation p}) →+* B, ∀ x : c.A, ψ (c.fch.ι x) = g x := by
  classical
  let xq : c.S ⧸ Ideal.span {c.C.definingEquation p} := Ideal.Quotient.mk _ c.C.monomial
  let f : ∀ n : ℕ, c.A →+* (c.S ⧸ Ideal.span {c.C.definingEquation p}) ⧸ Ideal.span {xq ^ n} :=
    fun n => (Ideal.Quotient.mk _).comp c.fch.ι
  have hf : ∀ n, Function.Surjective (f n) := by
    intro n z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, y, hxy⟩ := (c.fch.modπ n).1 s
    refine ⟨x, ?_⟩
    show Ideal.Quotient.mk _ (c.fch.ι x) = _
    rw [Ideal.Quotient.eq, ← neg_sub, hxy, map_mul, map_pow]
    exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  let g' : ∀ n : ℕ, c.A →+* B ⧸ (Ideal.span {π'}) ^ n := fun n => (Ideal.Quotient.mk _).comp g
  have hker : ∀ n, RingHom.ker (f n) ≤ RingHom.ker (g' n) := by
    intro n x hx
    rw [RingHom.mem_ker] at hx ⊢
    have hx' := Ideal.Quotient.eq_zero_iff_mem.1 hx
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hx'
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hz := (c.fch.modπ n).2 x ⟨y, by
      show c.fch.ι x = _
      rw [← ha, map_mul, map_pow, mul_comm]⟩
    rw [Ideal.span_singleton_pow] at hz
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hz
    show Ideal.Quotient.mk _ (g x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hz, map_mul, map_pow, hπ, Ideal.span_singleton_pow]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  let ψn : ∀ n : ℕ, (c.S ⧸ Ideal.span {c.C.definingEquation p}) →+* B ⧸ (Ideal.span {π'}) ^ n :=
    fun n => ((f n).liftOfSurjective (hf n) ⟨g' n, hker n⟩).comp (Ideal.Quotient.mk _)
  have hψq : ∀ n (q : c.S ⧸ Ideal.span {c.C.definingEquation p}) (x : c.A),
      Ideal.Quotient.mk (Ideal.span {xq ^ n}) (c.fch.ι x) = Ideal.Quotient.mk _ q → ψn n q = g' n x := by
    intro n q x h
    show (f n).liftOfSurjective (hf n) ⟨g' n, hker n⟩ (Ideal.Quotient.mk _ q) = g' n x
    rw [← h]
    exact RingHom.liftOfSurjective_comp_apply (f n) (hf n) ⟨g' n, hker n⟩ x
  have hmono : ∀ {m n : ℕ} (_ : m ≤ n) (q : c.S ⧸ Ideal.span {c.C.definingEquation p}) (x : c.A),
      Ideal.Quotient.mk (Ideal.span {xq ^ n}) (c.fch.ι x) = Ideal.Quotient.mk _ q →
      Ideal.Quotient.mk (Ideal.span {xq ^ m}) (c.fch.ι x) = Ideal.Quotient.mk _ q := by
    intro m n hle q x h
    rw [Ideal.Quotient.eq] at h ⊢
    exact Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ hle) h
  have hcompat : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorPow (Ideal.span {π'}) hle).comp (ψn n) = ψn m := by
    intro m n hle
    refine RingHom.ext fun q => ?_
    obtain ⟨x, hx⟩ := hf n (Ideal.Quotient.mk _ q)
    rw [RingHom.comp_apply, hψq n q x hx, hψq m q x (hmono hle q x hx)]
    rfl
  refine ⟨IsAdicComplete.liftRingHom (Ideal.span {π'}) ψn hcompat, fun x => ?_⟩
  rw [← sub_eq_zero]
  apply IsHausdorff.haus' (I := Ideal.span {π'})
  intro k
  rw [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq,
    IsAdicComplete.mk_liftRingHom, hψq k (c.fch.ι x) x rfl]
  rfl

variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem isAdicComplete_span_of_norm_lt_one (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (z : UntiltRing V ξ)
    (h1 : untiltRingNorm V ξ z < 1) : IsAdicComplete (Ideal.span {z}) (UntiltRing V ξ) := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  by_cases h0 : z = 0
  · subst h0
    rw [Ideal.span_singleton_eq_bot.2 rfl]
    infer_instance
  · have hpos : 0 < untiltRingNorm V ξ z :=
      pos_iff_ne_zero.2 (fun h => h0 ((UntiltFieldNorm.untiltRingNorm_eq_zero_iff V ξ hN hξ z).1 h))
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartLiftOfUntiltPoint.isAdicComplete_span_of_untiltRingNorm_lt_one V hN hξ z hpos h1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.AdicCompleteQuotientLift

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

theorem chartExtension : ChartPointExtendsAlongChartMap.{u} := by
  intro Λ K _ _ _ p _ π U c O _ _ _ V _ _ ξ hξ g hg
  have := AdicCompleteQuotientLift.isAdicComplete_span_of_norm_lt_one V hξ _ hg
  obtain ⟨ψ, hψ⟩ := AdicCompleteQuotientLift.exists_quotient_lift_of_isAdicComplete c _ g rfl
  exact ⟨ψ.comp (Ideal.Quotient.mk _), fun a s hs => by rw [RingHom.comp_apply, hs, hψ]⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

theorem pointChartExtension (k : Type u) [CommRing k] : PointExtendsToCompletedChart k := by
  intro K K' _ _ _ _ _ _ p _ O _ _ _ V m t π U c P hA hlt
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hξ := P.dist
  let ι₀ : c.A →+* P.R :=
    ((algebraMap K K').comp c.A.val.toRingHom).codRestrict P.R (fun a => (hA a a.2).1)
  let f₀ : c.A →+* UntiltField V P.ξ := P.η.comp ι₀
  have hf₀ : ∀ x : c.A, f₀ x = P.η ⟨algebraMap K K' (x : K), (hA x x.2).1⟩ := fun x => rfl
  have hnC : ∀ x : c.A, P.seminorm (algebraMap K K' (x : K)) = (untiltFieldNorm V P.ξ (f₀ x) : ℝ) := by
    intro x
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint.seminorm, dif_pos (hA x x.2).1, hf₀]
  have hrange : ∀ x, f₀ x ∈ (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)).range := by
    intro x
    have h1 := (hA x x.2).2
    rw [hnC] at h1
    obtain ⟨y, hy⟩ := (UntiltFieldNorm.untiltFieldNorm_le_one_iff V P.ξ hN hξ (f₀ x)).1 (by exact_mod_cast h1)
    exact ⟨y, hy⟩
  have hinj : Function.Injective (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)) := IsFractionRing.injective _ _
  obtain ⟨η', hη'⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrecompleteLifting.exists_ringHom_comp_eq_of_forall_mem_range _ hinj f₀ hrange
  have h1 : untiltRingNorm V P.ξ (η' (∏ i, c.xA i ^ c.C.α i)) < 1 := by
    have := hlt
    rw [hnC, ← hη', UntiltFieldNorm.untiltFieldNorm_algebraMap V P.ξ hN hξ] at this
    exact_mod_cast this
  have := AdicCompleteQuotientLift.isAdicComplete_span_of_norm_lt_one V hξ _ h1
  obtain ⟨ψ, hψ⟩ := AdicCompleteQuotientLift.exists_quotient_lift_of_isAdicComplete c _ η' rfl
  refine ⟨ψ.comp (Ideal.Quotient.mk _), ?_, fun a s hs => ⟨(hA a a.2).1, ?_⟩⟩
  · show ψ (Ideal.Quotient.mk _ (c.C.definingEquation p)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
  · show algebraMap _ _ (ψ (Ideal.Quotient.mk _ s)) = _
    rw [hs, hψ, hη']
    rfl

theorem chartLocalizationInjective (k : Type u) [CommRing k] : EqZeroOfUnitMulEqZeroInCompletion k := by
  intro hk K _ _ p _ O _ _ _ V π U c j τ hL a t ht hat
  classical
  by_contra ha
  have : Algebra.FiniteType k c.A := (Subalgebra.fg_iff_finiteType _).1 c.chart.1
  have : IsNoetherianRing c.A := Algebra.FiniteType.isNoetherianRing k c.A
  obtain ⟨e, he⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.exists_ringEquiv_adicCompletion_of_chartOfAffine c.C c.fch
  have hreg : IsSMulRegular (AdicCompletion (Ideal.span {∏ i, c.xA i ^ c.C.α i}) c.A) a :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha)
  have ht0 : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) t = 0 := by
    apply e.injective
    rw [map_zero]
    apply hreg
    show a • e (Ideal.Quotient.mk _ t) = a • 0
    rw [smul_zero, Algebra.smul_def, ← he, ← map_mul, mul_comm, hat, map_zero]
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 ht0)
  have hxα : V.v (WittVector.constantCoeff (j c.C.monomial)) < 1 := by
    refine lt_of_le_of_lt ?_ hL.2.2
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_prod, map_pow]
    refine Finset.prod_le_prod₀ (fun i _ => zero_le) (fun i _ => ?_)
    by_cases hi : i ∈ c.C.xs
    · obtain ⟨w, -, hjw⟩ := hL.1 i hi
      rw [hjw, map_mul, map_mul]
      have hτ : WittVector.constantCoeff (WittVector.teichmuller p (τ i)) = τ i :=
        WittVector.teichmuller_coeff_zero p (τ i)
      rw [hτ]
      exact pow_le_pow_left₀ (zero_le) (mul_le_of_le_one_right (zero_le) (V.le_one _)) _
    · rw [c.C.α_zero i hi, pow_zero, pow_zero]
  have hFF : V.v (WittVector.constantCoeff (j (c.C.definingEquation p))) < 1 := by
    have hp0 : WittVector.constantCoeff ((p : WittVector p O)) = 0 := by
      rw [map_natCast]; exact CharP.cast_eq_zero O p
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation, map_sub, map_natCast, map_sub, map_mul, map_mul, hp0, zero_sub, Valuation.map_neg, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (zero_le) (V.le_one _)) hxα
  apply ht
  rw [← hr, map_mul, map_mul, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (zero_le) (V.le_one _)) hFF

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
