import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.StandardSemistableRingMap
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.EtaleChartCenter.ChartSemistableRing
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.EtaleSemistableChart
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableChartLocalUniformization Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.Examples

def AlgebraicIndependentCoords (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K : IntermediateField k Ω) (S : MonomialChart w K), AlgebraicIndependent k (Sum.elim S.x (Sum.elim S.y S.W))

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

set_option maxHeartbeats 3200000 in
theorem injOn_of_algebraicIndependent (S : MonomialChart w K) (hI : AlgebraicIndependent k (Sum.elim S.x (Sum.elim S.y S.W))) :
    IsInjectiveAt S := by
  have hx0 : ∀ i, S.x i ≠ 0 := S.valIndep.1
  have hprod : ∏ i, S.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx0 i
  let πO : valuationRing k w := ⟨S.π, S.pi_lt.le⟩
  have hπO : πO ≠ 0 := fun h => S.pi_ne (congrArg Subtype.val h)
  let φT := exampleHom (w.comap (algebraMap k Ω)) πO S.x hprod
  let fT : ChartSemistableRing S →ₐ[valuationRing k w] Ω :=
    { MvPolynomial.eval₂Hom φT.toRingHom (Sum.elim S.y S.W) with
      commutes' := fun c => by
        show MvPolynomial.eval₂Hom _ _ (MvPolynomial.C (algebraMap (valuationRing k w) _ c)) = _
        rw [MvPolynomial.eval₂Hom_C]
        exact φT.commutes c }
  have hfx : ∀ i : Fin (S.r + 1),
      fT ((MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X i)) : ChartSemistableRing S)) =
        exampleVariables (w.comap (algebraMap k Ω)) πO S.x i := by
    intro i
    show MvPolynomial.eval₂Hom _ _ (MvPolynomial.C _) = _
    rw [MvPolynomial.eval₂Hom_C]
    show φT (Ideal.Quotient.mk _ (MvPolynomial.X i)) = _
    rw [standardSemistableRingMap_mk]
    show MvPolynomial.aeval _ (MvPolynomial.X i) = _
    rw [MvPolynomial.aeval_X]
  have hx0e : S.x0 = algebraMap k Ω S.π / ∏ i, S.x i := eq_div_of_mul_eq hprod S.prod_eq
  have h0 : fT ((MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin (S.r + 1)))) : ChartSemistableRing S)) = S.x0 := by
    rw [hfx, hx0e]; rfl
  have hxs : ∀ i : Fin S.r,
      fT ((MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X i.succ)) : ChartSemistableRing S)) = S.x i := fun i => by
    rw [hfx]; simp [exampleVariables]
  have hy : ∀ j : Fin S.c, fT ((MvPolynomial.X (Sum.inl j) : ChartSemistableRing S)) = S.y j := fun j => by
    show MvPolynomial.eval₂Hom _ _ (MvPolynomial.X _) = _
    rw [MvPolynomial.eval₂Hom_X']; rfl
  have hW : ∀ l : Fin S.s, fT ((MvPolynomial.X (Sum.inr l) : ChartSemistableRing S)) = S.W l := fun l => by
    show MvPolynomial.eval₂Hom _ _ (MvPolynomial.X _) = _
    rw [MvPolynomial.eval₂Hom_X']; rfl
  refine ⟨fT, ?_, h0, hxs, hy, hW⟩
  let σ := Fin S.r ⊕ (Fin S.c ⊕ Fin S.s)
  let tt : σ → Ω := Sum.elim S.x (Sum.elim S.y S.W)
  let ι : MvPolynomial σ (valuationRing k w) →+* Ω := (MvPolynomial.aeval tt).toRingHom
  have hι : Function.Injective ι := (hI.restrictScalars (R := valuationRing k w) Subtype.val_injective)
  let gens : σ → ChartSemistableRing S :=
    Sum.elim (fun i : Fin S.r => (MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X i.succ)) : ChartSemistableRing S))
      (Sum.elim (fun j : Fin S.c => (MvPolynomial.X (Sum.inl j) : ChartSemistableRing S))
        (fun l : Fin S.s => (MvPolynomial.X (Sum.inr l) : ChartSemistableRing S)))
  let Ψ : Polynomial (MvPolynomial σ (valuationRing k w)) →+* ChartSemistableRing S :=
    Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom (algebraMap (valuationRing k w) (ChartSemistableRing S)) gens)
      (MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin (S.r + 1)))) : ChartSemistableRing S)
  have hA : fT.toRingHom.comp (MvPolynomial.eval₂Hom (algebraMap (valuationRing k w) (ChartSemistableRing S)) gens) = ι := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, ι]
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, fT.commutes]
        simp
      · rintro (i | j | l)
        · rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
          show fT (gens (Sum.inl i)) = MvPolynomial.aeval tt (MvPolynomial.X (Sum.inl i))
          rw [MvPolynomial.aeval_X]; exact hxs i
        · rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
          show fT (gens (Sum.inr (Sum.inl j))) = MvPolynomial.aeval tt (MvPolynomial.X (Sum.inr (Sum.inl j)))
          rw [MvPolynomial.aeval_X]; exact hy j
        · rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
          show fT (gens (Sum.inr (Sum.inr l))) = MvPolynomial.aeval tt (MvPolynomial.X (Sum.inr (Sum.inr l)))
          rw [MvPolynomial.aeval_X]; exact hW l
  have hcomp : fT.toRingHom.comp Ψ = Polynomial.eval₂RingHom ι S.x0 := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, Ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact RingHom.congr_fun hA a
    · simp only [RingHom.comp_apply, Ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h0]
  have hsurj : ∀ t : ChartSemistableRing S, t ∈ Ψ.range := by
    intro t
    have hxr : ∀ i : Fin (S.r + 1),
        (MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X i)) : ChartSemistableRing S) ∈ Ψ.range := by
      intro i
      refine Fin.cases ⟨Polynomial.X, by simp [Ψ]⟩ (fun j => ⟨Polynomial.C (MvPolynomial.X (Sum.inl j)), by
        simp [Ψ, gens]⟩) i
    induction t using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
      induction P using MvPolynomial.induction_on with
      | C c => exact ⟨Polynomial.C (MvPolynomial.C c), by simp [Ψ]; rfl⟩
      | add p q hp hq => rw [RingHom.map_add, RingHom.map_add]; exact Ψ.range.add_mem hp hq
      | mul_X p i hp => rw [map_mul, map_mul]; exact Ψ.range.mul_mem hp (hxr i)
    | add p q hp hq => exact Ψ.range.add_mem hp hq
    | mul_X p i hp =>
      refine Ψ.range.mul_mem hp ?_
      rcases i with j | l
      · exact ⟨Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inl j))), by simp [Ψ, gens]⟩
      · exact ⟨Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inr l))), by simp [Ψ, gens]⟩
  set m : MvPolynomial σ (valuationRing k w) := ∏ i : Fin S.r, MvPolynomial.X (Sum.inl i)
  have hmono : m = MvPolynomial.monomial (∑ i : Fin S.r, Finsupp.single (Sum.inl i : σ) 1) (1 : valuationRing k w) :=
    (MvPolynomial.monomial_sum_one _ _).symm
  have hm : m ≠ 0 := by rw [hmono]; exact (MvPolynomial.monomial_eq_zero).not.2 one_ne_zero
  have hrel : Ψ (Polynomial.C m * Polynomial.X - Polynomial.C (MvPolynomial.C πO)) = 0 := by
    have e1 : Ψ (Polynomial.C m) =
        ∏ i : Fin S.r, (MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X i.succ)) : ChartSemistableRing S) := by
      simp [Ψ, m, gens]
    have e2 : Ψ (Polynomial.C (MvPolynomial.C πO)) = MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.C πO)) := by
      simp [Ψ]; rfl
    have e0 : Ψ Polynomial.X =
        (MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin (S.r + 1)))) : ChartSemistableRing S) :=
      Polynomial.eval₂_X _ _
    rw [map_sub, map_mul, e1, e2, e0, sub_eq_zero]
    have e3 : ((∏ i : Fin S.r, (MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X i.succ)) : ChartSemistableRing S)) *
          (MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin (S.r + 1)))) : ChartSemistableRing S) : ChartSemistableRing S) =
        ∏ i : Fin (S.r + 1), (MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X i)) : ChartSemistableRing S) := by
      rw [mul_comm]
      exact (Fin.prod_univ_succ
        (fun i : Fin (S.r + 1) => (MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X i)) : ChartSemistableRing S))).symm
    rw [e3]
    simp only [← map_prod]
    congr 1
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span rfl
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨F, rfl⟩ := hsurj t
  have hF : F.eval₂ ι (ι (MvPolynomial.C πO) / ι m) = 0 := by
    have h1 : ι (MvPolynomial.C πO) / ι m = S.x0 := by
      rw [hx0e]
      congr 1
      · simp [ι]; rfl
      · simp [ι, m, tt]
    rw [h1, ← Polynomial.coe_eval₂RingHom, ← hcomp]
    exact ht
  obtain ⟨Q, rfl⟩ := dvd_of_linear ι hι m (MvPolynomial.C πO) hm
    (fun a h => by rw [hmono] at h ⊢; exact isRegular_of_isMonomial _ πO hπO a h) F.natDegree F le_rfl hF
  rw [map_mul, hrel, zero_mul]

theorem chart_injective_of_algebraicIndependent {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (h : AlgebraicIndependentCoords k Ω w) : IsInjectiveOnChart k Ω w := fun K S => injOn_of_algebraicIndependent S (h K S)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.EtaleSemistableChart
