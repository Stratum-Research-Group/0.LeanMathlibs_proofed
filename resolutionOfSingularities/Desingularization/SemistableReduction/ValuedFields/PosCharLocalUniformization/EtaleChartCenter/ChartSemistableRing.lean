import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.EtaleSemistableChart
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.EtaleSemistableChart
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableChartLocalUniformization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

abbrev ChartSemistableRing (S : MonomialChart w K) : Type u := Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing (valuationRing k w) S.r S.c S.s ⟨S.π, S.pi_lt.le⟩

def coordImages (S : MonomialChart w K) (f : ChartSemistableRing S →ₐ[valuationRing k w] Ω) : Prop :=
  f (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing.semistableVar _ _ _ _ _ 0) = S.x0 ∧ (∀ i : Fin S.r, f (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing.semistableVar _ _ _ _ _ i.succ) = S.x i) ∧
    (∀ j, f (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing.smallVar _ _ _ _ _ j) = S.y j) ∧ (∀ l, f (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing.residueVar _ _ _ _ _ l) = S.W l)

theorem range_le {S : MonomialChart w K} {f : ChartSemistableRing S →ₐ[valuationRing k w] Ω} (hf : coordImages S f) (t : ChartSemistableRing S) : f t ∈ baseAlgebra S := by
  obtain ⟨h0, hx, hy, hW⟩ := hf
  have hx' : ∀ i : Fin (S.r + 1), f (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing.semistableVar _ _ _ _ _ i) ∈ baseAlgebra S := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [h0]; exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl rfl)))
    · rw [hx j]; exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  induction t using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction P using MvPolynomial.induction_on with
    | C c =>
      have : (MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.C c)) : ChartSemistableRing S) =
          algebraMap (valuationRing k w) (ChartSemistableRing S) c := rfl
      rw [this, f.commutes]; exact Subalgebra.algebraMap_mem _ c
    | add p q hp hq => simp only [RingHom.map_add, map_add f]; exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul]
      exact Subalgebra.mul_mem _ hp (hx' i)
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine Subalgebra.mul_mem _ hp ?_
    rcases i with j | l
    · show f (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing.smallVar _ _ _ _ _ j) ∈ _
      rw [hy j]; exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
    · show f (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing.residueVar _ _ _ _ _ l) ∈ _
      rw [hW l]; exact Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)

theorem le_range {S : MonomialChart w K} {f : ChartSemistableRing S →ₐ[valuationRing k w] Ω} (hf : coordImages S f) :
    ∀ b ∈ baseAlgebra S, ∃ t, f t = b := by
  obtain ⟨h0, hx, hy, hW⟩ := hf
  intro b hb
  have : baseAlgebra S ≤ f.range := by
    refine Algebra.adjoin_le ?_
    rintro _ (((rfl | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨l, rfl⟩)
    · exact ⟨_, h0⟩
    · exact ⟨_, hx i⟩
    · exact ⟨_, hy j⟩
    · exact ⟨_, hW l⟩
  exact this hb

theorem mem_lifts_of_mem {S : MonomialChart w K} {f : ChartSemistableRing S →ₐ[valuationRing k w] Ω} (hf : coordImages S f) (F : Polynomial Ω)
    (hF : ∀ i, F.coeff i ∈ baseAlgebra S) : F ∈ lifts f.toRingHom :=
  (lifts_iff_coeff_lifts F).2 fun n => le_range hf _ (hF n)

theorem lift_minpoly {S : MonomialChart w K} {f : ChartSemistableRing S →ₐ[valuationRing k w] Ω} (hf : coordImages S f) (hinj : Function.Injective f)
    {θ : Ω} {G : Polynomial Ω} (hG : IsMinimalStandardForm S θ G) :
    ∃ GT : Polynomial (ChartSemistableRing S), GT.map f.toRingHom = G ∧ GT.Monic ∧
      ∀ FT : Polynomial (ChartSemistableRing S), (FT.map f.toRingHom).eval θ = 0 → GT ∣ FT := by
  obtain ⟨⟨hGm, hGc, -, -, -⟩, hker⟩ := hG
  obtain ⟨GT, hGT, -, hGTm⟩ := lifts_and_natDegree_eq_and_monic (mem_lifts_of_mem hf G hGc) hGm
  refine ⟨GT, hGT, hGTm, fun FT hFT => ?_⟩
  obtain ⟨Q, hQc, hQ⟩ := hker (FT.map f.toRingHom) (fun i => by
    rw [coeff_map]; exact range_le hf _) hFT
  obtain ⟨QT, hQTLift⟩ := mem_lifts_of_mem hf Q hQc
  have hQT' : QT.map f.toRingHom = Q := hQTLift
  refine ⟨QT, Polynomial.map_injective _ hinj ?_⟩
  rw [hQ, Polynomial.map_mul, hGT, hQT']

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.EtaleSemistableChart
