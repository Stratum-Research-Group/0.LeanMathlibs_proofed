import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.NaturalPolydiscHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.WeightZeroCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CompletionIdealRefinement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.TaylorLift
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedNaturalPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalPolydiscChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedChartCovers
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions 

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe u

namespace NaturalPolydiscAlgebra
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions  

section
variable {p : ℕ} [Fact p.Prime] {n nB l : ℕ} {S SB : Type u} [CommRing S] [CommRing SB]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion.NaturalPolydiscAlgebra.definingEquation_isSMulRegular (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (hd : IsDomain (S ⧸ Ideal.span {(p : S)})) :
    IsSMulRegular S (C.definingEquation p) := by
  have hp := C.fpair.1
  have hc := C.fpair.2.1
  have hpr : (Ideal.span {(p : S)}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 hd
  have hcc : IsAdicComplete C.completionIdeal S := C.complete
  have hj : C.completionIdeal ≤ (⊥ : Ideal S).jacobson := IsAdicComplete.le_jacobson_bot C.completionIdeal
  have kill : ∀ a : S, a ∉ Ideal.span {(p : S)} → ∀ x, a * x = 0 → x = 0 := by
    intro a ha x hx
    have hn : ∀ m : ℕ, ∀ x, a * x = 0 → x ∈ Ideal.span {(p : S)} ^ m := by
      intro m
      induction m with
      | zero => intro x _; simp
      | succ m ih =>
        intro x hx
        obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1
          ((hpr.mem_or_mem (hx ▸ Ideal.zero_mem _)).resolve_left ha)
        have : a * y = 0 := hp (by simp only [smul_eq_mul]; rw [mul_zero, ← hx]; ring)
        rw [pow_succ]
        exact Ideal.mul_mem_mul (ih y this) (Ideal.mem_span_singleton_self _)
    exact hc.haus' x fun m => by
      rw [SModEq.zero]; simpa using hn m x hx
  have hreg : ∀ x, C.definingEquation p * x = 0 → x = 0 := by
    by_cases h : C.definingEquation p ∈ Ideal.span {(p : S)}
    · have hxg : C.monomial * C.g ∈ Ideal.span {(p : S)} := by
        have := Ideal.sub_mem _ (Ideal.mem_span_singleton_self (p : S)) h
        rwa [StrictLogChart.definingEquation, sub_sub_cancel] at this
      have hx : C.monomial ∉ Ideal.span {(p : S)} := by
        intro hx
        obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.1 hx
        have hti : Ideal.Quotient.mk (Ideal.span {(p : S)}) (C.coord i) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (hpr.mem_of_pow_mem _ hi)
        have h1p : 1 < p := (Fact.out : p.Prime).one_lt
        let β : Fin n → Fin p := fun j => if j = i then ⟨1, h1p⟩ else ⟨0, by omega⟩
        have hm : NilpotentLifting.monomial (fun j => Ideal.Quotient.mk (Ideal.span {(p : S)})
            (C.τ (MvPolynomial.X j))) β = 0 := by
          unfold NilpotentLifting.monomial
          exact Finset.prod_eq_zero (Finset.mem_univ i)
            (by simp only [β, if_true]; rw [pow_one]; exact hti)
        obtain ⟨c, -, hu⟩ := C.fpair.2.2 0
        have e1 := hu 0 (by simp [(show p ≠ 0 by omega)])
        have e2 := hu (Pi.single β 1) (by
          refine (Finset.sum_eq_zero fun γ _ => ?_).symm
          by_cases hγ : γ = β
          · rw [hγ, hm, mul_zero]
          · rw [Pi.single_eq_of_ne hγ, zero_pow (by omega), zero_mul])
        have := congrFun (e2.trans e1.symm) β
        simp at this
      obtain ⟨g', hg'⟩ := Ideal.mem_span_singleton'.1 ((hpr.mem_or_mem hxg).resolve_left hx)
      have hu : IsUnit (1 - C.monomial * g') := by
        have := Ideal.mem_jacobson_bot.1 (hj (Ideal.subset_span (by simp) : C.monomial ∈ C.completionIdeal)) (-g')
        rwa [mul_neg, neg_add_eq_sub] at this
      intro x hx0
      have e : (p : S) * ((1 - C.monomial * g') * x) = 0 := by rw [← hx0, StrictLogChart.definingEquation, ← hg']; ring
      exact (hu.mul_right_eq_zero).1 (hp (by simp only [smul_eq_mul]; rw [e, mul_zero]))
    · exact kill _ h
  intro x y hxy
  exact sub_eq_zero.1 (hreg _ (by rw [mul_sub, sub_eq_zero]; exact hxy))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion.NaturalPolydiscAlgebra.exists_naturalPolydiscAlgebra_gradedModPowers (hS : ExistsGradedAdicCompletionAdjoin.{u} p) (hU : WeightZeroOfMulEqWeightZero.{u}) (hG : WeightZeroOfCongrModHomogeneous.{u} p) (hF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion.MapEquationSubMemSpanMonomial.{u})
    {Ch : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} (B : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.BaseLogLift p CB l Ch) (N : ℕ) (hN : 1 ≤ N)
    (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) Ch l) (hΦ0 : ∀ sB, B.L.Φ sB ∈ 𝒢.𝒜 0) (hreg : IsSMulRegular S (Ch.definingEquation p)) :
    ∃ (S₁ : Type u) (_ : CommRing S₁) (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁)
      (𝒢₁ : GradedModPowers S₁ (Ideal.span {(p : S₁), G.ι₁ Ch.monomial}) l),
      (∀ l' s, s ∈ 𝒢.𝒜 l' → G.ι₁ s ∈ 𝒢₁.𝒜 l') ∧ (∀ i, G.bv i ∈ 𝒢₁.𝒜 0) ∧ (∀ sB, G.ψ sB ∈ 𝒢₁.𝒜 0) ∧
        G.FFn ∈ 𝒢₁.𝒜 0 := by
  obtain ⟨S₁, _, ι₁, bv, hfp, hno, hcp, hc3, hc3i, 𝒢₁, hι, hb⟩ := hS S Ch nB l 𝒢
  have := Ch.noeth
  set T := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.baseMonomialPow p B N with hT
  have hT0 : ι₁ T ∈ 𝒢₁.𝒜 0 := hι 0 _ (hΦ0 _)
  have hTx : ι₁ T ∈ Ideal.span {(p : S₁), ι₁ Ch.monomial} := by
    have e : T = (Ch.monomial * B.L.wπ) ^ N := by
      rw [hT, StrictLogChart.monomial, ← B.L.hπ, ← map_pow, ← Finset.prod_pow]
      exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm])
    rw [e, map_pow, map_mul]
    exact Ideal.pow_mem_of_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))) _ hN
  have hle : Ideal.span (Set.range fun i => ι₁ T * bv i) ≤ Ideal.span {(p : S₁), ι₁ Ch.monomial} := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact Ideal.mul_mem_right _ _ hTx
  have hpm : ∃ M : ℕ, (p : S₁) ^ M ∈ Ideal.span {(p : S₁), ι₁ Ch.monomial} :=
    ⟨1, by rw [pow_one]; exact Ideal.subset_span (by simp)⟩
  have hFE : FormalEtaleTarget p (Ideal.span {(p : S₁), ι₁ Ch.monomial})
      (Ideal.span (Set.range fun i => ι₁ T * bv i)) :=
    ⟨IsNoetherian.noetherian _, hcp, hpm, hle, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.isAdicClosed_of_isNoetherianRing _ hcp _⟩
  obtain ⟨ψ, hψq, hψ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.formalEtaleLiftExists p SB nB CB.coord CB.fpair S₁ _ _ hFE
    ((Ideal.Quotient.mk _).comp (ι₁.comp B.L.Φ))
    (fun i => ι₁ (B.L.Φ (CB.coord i)) + ι₁ (B.L.Φ (CB.logFactor i)) * ι₁ T * bv i) (fun i => by
      rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq, add_sub_cancel_left, mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
  have hψΦ : ∀ sB, ψ sB - ι₁ (B.L.Φ sB) ∈ Ideal.span (Set.range fun i => ι₁ T * bv i) :=
    fun sB => Ideal.Quotient.eq.1 (RingHom.congr_fun hψq sB)
  have hψ0 : ∀ sB, ψ sB ∈ 𝒢₁.𝒜 0 :=
    hG SB CB.coord CB.fpair S₁ _ hpm 𝒢₁ _ (fun _ => 0) (fun i => GradingModPowers.mul_mem_homogeneous_zero 𝒢₁ hT0 (hb i)) hle ψ
      (ι₁.comp B.L.Φ) (fun s => hι 0 _ (hΦ0 s)) (fun i => by
        rw [hψ]
        exact add_mem (hι 0 _ (hΦ0 _)) (GradingModPowers.mul_mem_homogeneous_zero 𝒢₁ (GradingModPowers.mul_mem_homogeneous_zero 𝒢₁ (hι 0 _ (hΦ0 _)) hT0) (hb i))) hψΦ
  let 𝒢₀ : GradedModPowers S Ch.completionIdeal l := ⟨𝒢.𝒜, 𝒢.graded, 𝒢.closed⟩
  have hw0 : B.L.v ∈ 𝒢.𝒜 0 := hU S _ 𝒢₀ _ _ _ (hΦ0 _) 𝒢.equation_mem_zero hreg B.L.map_equation_eq_unit_mul
  obtain ⟨w', hww'⟩ := B.L.v_unit.exists_right_inv
  have hw'0 : w' ∈ 𝒢.𝒜 0 := hU S _ 𝒢₀ 1 B.L.v w' (GradingModPowers.one_mem_homogeneous_zero 𝒢₀) hw0
    (B.L.v_unit.isSMulRegular S) (by rw [mul_comm, hww'])
  have hΔ := hF p nB SB S₁ CB ψ (ι₁.comp B.L.Φ) (ι₁ T) bv hψ hψΦ
  have hΔ' : ψ (CB.definingEquation p) - ι₁ (B.L.Φ (CB.definingEquation p)) ∈
      Ideal.span (Set.range fun i => ι₁ (∏ k, Ch.coord k ^ Ch.α k) * ι₁ T * bv i) := by
    refine (Ideal.span_le.mpr ?_) hΔ
    rintro _ ⟨i, rfl⟩
    have e : (ι₁.comp B.L.Φ) (∏ k, CB.coord k ^ CB.α k) * ι₁ T * bv i =
        ι₁ B.L.wπ * (ι₁ (∏ k, Ch.coord k ^ Ch.α k) * ι₁ T * bv i) := by
      rw [RingHom.comp_apply, B.L.hπ, map_mul]; ring
    simp only [SetLike.mem_coe]
    rw [e]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hFF : ψ (CB.definingEquation p) =
      ι₁ B.L.v * (ι₁ (Ch.definingEquation p) + ι₁ w' * (ψ (CB.definingEquation p) - ι₁ (B.L.Φ (CB.definingEquation p)))) := by
    have e1 : ι₁ B.L.v * ι₁ (Ch.definingEquation p) = ι₁ (B.L.Φ (CB.definingEquation p)) := by rw [← map_mul, ← B.L.map_equation_eq_unit_mul]
    have e2 : ι₁ B.L.v * ι₁ w' = 1 := by rw [← map_mul, hww', map_one]
    linear_combination (-1 : S₁) * e1 - (ψ (CB.definingEquation p) - ι₁ (B.L.Φ (CB.definingEquation p))) * e2
  have hFFmod : ι₁ (Ch.definingEquation p) + ι₁ w' * (ψ (CB.definingEquation p) - ι₁ (B.L.Φ (CB.definingEquation p))) - ι₁ (Ch.definingEquation p) ∈
      Ideal.span (Set.range fun i => ι₁ (∏ k, Ch.coord k ^ Ch.α k) * ι₁ T * bv i) := by
    rw [add_sub_cancel_left]
    exact Ideal.mul_mem_left _ _ hΔ'
  exact ⟨S₁, inferInstance,
    { ι₁ := ι₁, bv := bv, fpair := hfp, noeth := hno, complete := hcp, c3 := hc3, c3inj := hc3i,
      ψ := ψ, hψ := hψ, hψΦ := hψΦ,
      FFn := ι₁ (Ch.definingEquation p) + ι₁ w' * (ψ (CB.definingEquation p) - ι₁ (B.L.Φ (CB.definingEquation p))),
      exists_isUnit_baseMap_eq_mul := ⟨ι₁ B.L.v, B.L.v_unit.map ι₁, hFF⟩, hFFmod := hFFmod }, 𝒢₁, hι, hb, hψ0,
    add_mem (hι 0 _ 𝒢.equation_mem_zero) (GradingModPowers.mul_mem_homogeneous_zero 𝒢₁ (hι 0 _ hw'0) (sub_mem (hψ0 _) (hι 0 _ (hΦ0 _))))⟩

end
end NaturalPolydiscAlgebra

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion.existsGradedNaturalPolydiscAlgebra_of_assumptions (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hS : ExistsGradedAdicCompletionAdjoin.{u} p) (hU : WeightZeroOfMulEqWeightZero.{u}) (hG : WeightZeroOfCongrModHomogeneous.{u} p) (hF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion.MapEquationSubMemSpanMonomial.{u}) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ExistsGradedNaturalPrelift Λ p κ red s t φ := by
  intro _ K K' _ _ _ _ _ _ _ _ F₀ N l X' V R D hN
  exact NaturalPolydiscAlgebra.exists_naturalPolydiscAlgebra_gradedModPowers hS hU hG hF D.B N hN D.𝒢 D.hΦ0 (NaturalPolydiscAlgebra.definingEquation_isSMulRegular D.c.C D.dom)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion
