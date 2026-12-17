import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.EvalToSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

universe u

namespace FractionNormProducts

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
variable {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] {N : ℕ}

theorem exists_extension_fractionNorm_sub_le (ib : Kb →ₐ[kb] K) (β : Fin N → K) (hind : AlgebraicIndependent ib.fieldRange β)
    (hgen : IntermediateField.adjoin kb (Set.range ib ∪ Set.range β) = ⊤) (Ab : Subalgebra kb Kb) (h : K)
    (R' : Subalgebra kb K) (hA : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart Ab)
    (hh : h ∈ Algebra.adjoin kb ((ib '' (Ab : Set Kb)) ∪ Set.range β)) (h0 : h ≠ 0)
    (hR' : R' ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (productChart ib β Ab h))
    (z : TiltPoint Vp kb K) (τ : TiltPoint Vp kb Kb) (hres : TiltPointRestriction.IsRestriction ib z τ) (hRz : R' ≤ z.R)
    (hzv : ∀ f ∈ R', z.seminorm f ≤ 1 ∧ (z.seminorm f < 1 ↔ ¬ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R' f))
    (φ : R'.comap ib →+* FractionRing O) (hφR : R'.comap ib ≤ τ.R) (c : NNReal) (hc1 : c < 1)
    (hφcl : ∀ f, fractionNorm Vp (φ f - τ.η (Subalgebra.inclusion hφR f)) ≤ c) :
    ∃ ψ : R' →+* FractionRing O,
      (∀ f : R', fractionNorm Vp (ψ f - z.η (Subalgebra.inclusion hRz f)) ≤ c) ∧ ψ.comp (comapInclusion ib R') = φ := by
  classical
  have : IsDomain O := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation Vp
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties kb
  have hsp := WeightedProductChart.mem_spec_adjoinVars_comap ib β hind hgen hA hh h0 hR'
  obtain ⟨-, hle, hfrac⟩ := hB.spec_iff.1 hsp
  set e := evalToSubalgebra ib β R' hle with he
  have hβR : ∀ i, β i ∈ R' := fun i => hle (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
  set zR : R' →+* FractionRing O := z.η.comp (Subalgebra.inclusion hRz).toRingHom with hzR
  set ψ₁ : MvPolynomial (Fin N) (R'.comap ib) →+* FractionRing O :=
    MvPolynomial.eval₂Hom φ (fun i => zR ⟨β i, hβR i⟩) with hψ₁
  have hz1 : ∀ f : R', fractionNorm Vp (zR f) ≤ 1 := fun f => by
    have := (hzv f f.2).1
    rw [TiltPointSeminorm.seminorm_eq_fractionNorm_residueMap (hRz f.2)] at this
    exact_mod_cast this
  have hzU : ∀ f : R', Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R' (f : K) → fractionNorm Vp (zR f) = 1 := fun f hf => by
    have h1 := hzv f f.2
    rw [TiltPointSeminorm.seminorm_eq_fractionNorm_residueMap (hRz f.2)] at h1
    have h2 : ¬ ((fractionNorm Vp (z.η ⟨f, hRz f.2⟩) : ℝ) < 1) := fun hlt => h1.2.1 hlt hf
    have h3 : (fractionNorm Vp (zR f) : ℝ) = 1 := le_antisymm h1.1 (not_lt.1 h2)
    exact_mod_cast h3
  have hcl : ∀ Q, fractionNorm Vp (ψ₁ Q - zR (e Q)) ≤ c := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a =>
      rw [hψ₁, MvPolynomial.eval₂Hom_C, he, evalSubalgebra_C]
      have e1 : zR (comapInclusion ib R' a) = τ.η (Subalgebra.inclusion hφR a) := (hres.2 _ _ _).symm
      rw [e1]
      exact hφcl a
    | add P Q hP hQ =>
      rw [map_add, map_add, map_add, add_sub_add_comm]
      exact (NormFunctionTransfer.fractionNorm_add_le_max Vp _ _).trans (max_le hP hQ)
    | mul_X P i hP =>
      have eX : zR (e (MvPolynomial.X i)) = zR ⟨β i, hβR i⟩ := by
        congr 1; exact Subtype.ext (evalSubalgebra_X ib β R' hle i)
      rw [map_mul, map_mul, map_mul, eX, hψ₁, MvPolynomial.eval₂Hom_X', ← hψ₁, ← sub_mul,
        NormFunctionTransfer.fractionNorm_mul]
      exact (mul_le_of_le_one_right bot_le (hz1 _)).trans hP
  have hU : ∀ S : (IsUnit.submonoid R').comap e, IsUnit (ψ₁ S) := fun S => by
    have hS : IsUnit (e S) := S.2
    have h1 := hzU _ ((isUnit_iff_isUnitIn _).1 hS)
    have h2 : fractionNorm Vp (ψ₁ S - zR (e S)) < fractionNorm Vp (zR (e S)) := by rw [h1]; exact (hcl S).trans_lt hc1
    have h3 := fractionNorm_eq_of_sub_lt h2
    rw [h1] at h3
    refine isUnit_iff_ne_zero (a := ψ₁ S).2 fun h0' => ?_
    rw [h0', (NormFunctionTransfer.fractionNorm_eq_zero_iff Vp 0).2 rfl] at h3
    exact zero_ne_one h3
  have hsurj : ∀ x : R', ∃ a s, IsUnit (e s) ∧ x * e s = e a := fun x => by
    obtain ⟨a, ha, b, hb, hbU, hx⟩ := hfrac x x.2
    obtain ⟨P, rfl⟩ := (WeightedProductChart.mem_adjoinVars ib β _ _).1 ha
    obtain ⟨S, rfl⟩ := (WeightedProductChart.mem_adjoinVars ib β _ _).1 hb
    refine ⟨P, S, (isUnit_iff_isUnitIn _).2 hbU, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, coe_evalSubalgebra, coe_evalSubalgebra, hx]
    exact div_mul_cancel₀ _ hbU.2.1
  have hinj : Function.Injective e := fun P Q hPQ =>
    WeightedProductChart.evalOfSubalgebraCoeffs_injective ib β hind _ (congrArg (fun y : R' => (y : K)) hPQ)
  let _ := e.toAlgebra
  have hL := isLocalization_of_forall_mul_eq R' e hinj hsurj
  set ψ := IsLocalization.lift (M := (IsUnit.submonoid R').comap e) (S := R') hU with hψ
  have hψe : ∀ Q, ψ (e Q) = ψ₁ Q := fun Q => IsLocalization.lift_eq hU Q
  refine ⟨ψ, fun f => ?_, ?_⟩
  · obtain ⟨P, S, hS, hfS⟩ := hsurj f
    have h1 : ψ f * ψ₁ S = ψ₁ P := by rw [← hψe, ← hψe, ← map_mul, hfS]
    have h2 : zR f * zR (e S) = zR (e P) := by rw [← map_mul, hfS]
    have hu' := hzU _ ((isUnit_iff_isUnitIn _).1 hS)
    have hu : fractionNorm Vp (ψ₁ S) = 1 := by
      rw [← hu']; exact fractionNorm_eq_of_sub_lt (by rw [hu']; exact (hcl S).trans_lt hc1)
    exact fractionNorm_sub_le_of_mul_eq h1 h2 hu hu' (hcl P) (by rw [fractionNorm_sub_comm, ← fractionNorm_sub_comm]; exact hcl S) (hz1 _)
  · ext r
    rw [RingHom.comp_apply, ← evalSubalgebra_C ib β R' hle, ← he, hψe, hψ₁, MvPolynomial.eval₂Hom_C]

end FractionNormProducts

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
