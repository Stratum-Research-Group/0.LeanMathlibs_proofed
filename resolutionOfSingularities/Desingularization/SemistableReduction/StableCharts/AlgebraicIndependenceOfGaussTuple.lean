import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.StableCharts.EvaluationExtension
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement
namespace TowerExtensions
namespace UnitBallLifting
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {N : ℕ} {a : Fin N → Ω} {B : Subalgebra k Ω}

theorem apply_eq_algHom_of_coe_eq (φ : B →ₐ[k] Ω) (P : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)) →ₐ[k] Ω)
    (hP : ∀ (f : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) pg ph, ‖evalAt B a ph‖ = 1 →
      (f : Ω) = evalAt B a pg / evalAt B a ph → P f = evalMapped φ a pg / evalMapped φ a ph)
    (f : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) (b : B) (hf : (f : Ω) = b) : P f = φ b := by
  rw [hP f (C b) 1 (by rw [map_one, norm_one]) (by rw [map_one, div_one, evalAt_C]; exact hf), map_one, div_one,
    evalMapped_C]

theorem apply_eq_tuple_of_coe_eq (φ : B →ₐ[k] Ω) (P : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)) →ₐ[k] Ω)
    (hP : ∀ (f : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) pg ph, ‖evalAt B a ph‖ = 1 →
      (f : Ω) = evalAt B a pg / evalAt B a ph → P f = evalMapped φ a pg / evalMapped φ a ph)
    (f : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) (i : Fin N) (hf : (f : Ω) = a i) : P f = a i := by
  rw [hP f (X i) 1 (by rw [map_one, norm_one]) (by rw [map_one, div_one, evalAt_X]; exact hf), map_one, div_one,
    evalMapped_X]

theorem algebraicIndependent_of_isGaussTuple {L : IntermediateField k Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1) : AlgebraicIndependent L a := by
  rw [AlgebraicIndependent, injective_iff_map_eq_zero]
  intro q hq
  ext d
  have h := hG.2 q d
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h
  have e : eval₂ (L.val : L →+* Ω) a q = 0 := hq
  rw [e, map_zero] at h
  have h0 : ((q.coeff d : L) : Ω) = 0 := (map_eq_zero _).1 (le_antisymm h bot_le)
  simpa using h0

theorem coeff_eq_mul_of_evalAt_eq_mul {L : IntermediateField k Ω} (hBL : ∀ f ∈ B, f ∈ L) (hG : IsGaussTuple (normValuation Ω) L.val a 1) {z : Ω}
    (hz : IsAlgebraic L z) {pg ph : MvPolynomial (Fin N) B} (h : evalAt B a pg = z * evalAt B a ph) (d : Fin N →₀ ℕ) :
    ((pg.coeff d : B) : Ω) = z * ((ph.coeff d : B) : Ω) := by
  let F : IntermediateField L Ω := IntermediateField.adjoin L {z}
  haveI : Algebra.IsAlgebraic L F := IntermediateField.isAlgebraic_adjoin_simple hz.isIntegral
  have hind : AlgebraicIndependent F a := (algebraicIndependent_of_isGaussTuple hG).extendScalars F
  let zF : F := ⟨z, IntermediateField.mem_adjoin_simple_self L z⟩
  let ιF : B →+* F :=
    { toFun := fun b => algebraMap L F ⟨b, hBL b b.2⟩
      map_one' := by rw [← map_one (algebraMap L F)]; rfl
      map_mul' := fun x y => by rw [← map_mul]; rfl
      map_zero' := by rw [← map_zero (algebraMap L F)]; rfl
      map_add' := fun x y => by rw [← map_add]; rfl }
  have hcomp : (algebraMap F Ω).comp ιF = (B.val : B →+* Ω) := RingHom.ext fun _ => rfl
  have hev : ∀ p : MvPolynomial (Fin N) B, aeval a (p.map ιF) = evalAt B a p := fun p => by
    rw [aeval_def, eval₂_map, hcomp, evalAt_eq_eval₂]
  have hq : aeval a (pg.map ιF - C zF * ph.map ιF) = 0 := by
    rw [map_sub, map_mul, aeval_C, hev, hev, h]; exact sub_eq_zero.2 rfl
  have h0 := hind (show aeval a (pg.map ιF - C zF * ph.map ιF) = aeval a 0 by rw [hq, map_zero])
  have hd := congrArg (fun q => ((q.coeff d : F) : Ω)) h0
  simp only [AddMonoidAlgebra.coeff_sub_apply, coeff_C_mul, coeff_map, MvPolynomial.coeff_zero_apply] at hd
  rw [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, ZeroMemClass.coe_zero, sub_eq_zero] at hd
  exact hd

theorem apply_eq_of_isAlgebraic {L : IntermediateField k Ω} (hBL : ∀ f ∈ B, f ∈ L) (hG : IsGaussTuple (normValuation Ω) L.val a 1)
    (φ : B →ₐ[k] Ω) (hφ : ∀ f : B, ‖φ f - f‖ < 1)
    (P : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)) →ₐ[k] Ω)
    (hP : ∀ (f : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) pg ph, ‖evalAt B a ph‖ = 1 →
      (f : Ω) = evalAt B a pg / evalAt B a ph → P f = evalMapped φ a pg / evalMapped φ a ph)
    (M : Subalgebra k Ω) (hBleM : B ≤ M) (φM : M →ₐ[k] Ω) (hM : ∀ f : B, φM (Subalgebra.inclusion hBleM f) = φ f)
    (f : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) (z : M) (hz : IsAlgebraic L (z : Ω))
    (hfz : (f : Ω) = z) : P f = φM z := by
  obtain ⟨pg, ph, hh, hf⟩ := exists_eq_evalAt_div_evalAt f.2
  rw [hP f pg ph hh hf]
  have ha1 := norm_eq_one_of_isGaussTuple hG
  have h0 : evalAt B a ph ≠ 0 := fun h => by rw [h, norm_zero] at hh; exact zero_ne_one hh
  have q0 : evalMapped φ a ph ≠ 0 := fun h => by
    have := norm_evalMapped_eq_one ha1 φ hφ hh; rw [h, norm_zero] at this; exact zero_ne_one this
  have hzg : evalAt B a pg = (z : Ω) * evalAt B a ph := by
    rw [← hfz, hf, div_mul_cancel₀ _ h0]
  have hc := coeff_eq_mul_of_evalAt_eq_mul hBL hG hz hzg
  let ιM : B →+* M := (Subalgebra.inclusion hBleM : B →ₐ[k] M)
  have hmap : pg.map ιM = C z * ph.map ιM := by
    ext d
    rw [coeff_map, coeff_C_mul, coeff_map]
    show ((Subalgebra.inclusion hBleM (pg.coeff d) : M) : Ω) = (z : Ω) * ((Subalgebra.inclusion hBleM (ph.coeff d) : M) : Ω)
    rw [Subalgebra.coe_inclusion, Subalgebra.coe_inclusion]
    exact hc d
  have hphi : ∀ p : MvPolynomial (Fin N) B, evalMapped φ a p = eval₂ (φM : M →+* Ω) a (p.map ιM) := fun p => by
    rw [eval₂_map]
    have : (φM : M →+* Ω).comp ιM = (φ : B →+* Ω) := RingHom.ext fun b => hM b
    rw [this]; rfl
  rw [hphi pg, hmap, eval₂_mul, eval₂_C, ← hphi ph, mul_div_assoc, div_self q0, mul_one]
  rfl

theorem isAlgebraic_of_mem_localHenselization {L : IntermediateField k Ω} (hBL : ∀ f ∈ B, f ∈ L) {z : Ω} (hz : z ∈ localHenselization (normValuation Ω) B) :
    IsAlgebraic L z := by
  obtain ⟨G, θ₀, θ, hmon, hcoef, -, hroot, -, -, hzc⟩ := hz
  have hcL : ∀ i, G.coeff i ∈ L := fun i => by
    obtain ⟨g, hg, h, hh, -, e⟩ := hcoef i
    rw [e]; exact L.div_mem (hBL g hg) (hBL h hh)
  have hlift : G ∈ Polynomial.lifts (algebraMap L Ω) :=
    (Polynomial.lifts_iff_coeff_lifts G).2 fun n => ⟨⟨_, hcL n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hmon
  have hθ : IsAlgebraic L θ :=
    ⟨q, hqm.ne_zero, by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq]; exact hroot⟩
  let F : IntermediateField L Ω := IntermediateField.adjoin L {θ}
  have hsub : B ⊔ Algebra.adjoin k {θ} ≤ (F.restrictScalars k).toSubalgebra := by
    refine sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_)
    · rw [IntermediateField.mem_toSubalgebra, IntermediateField.mem_restrictScalars]
      exact F.algebraMap_mem (⟨f, hBL f hf⟩ : L)
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx, SetLike.mem_coe, IntermediateField.mem_toSubalgebra, IntermediateField.mem_restrictScalars]
      exact IntermediateField.mem_adjoin_simple_self L θ
  have hsub' : ∀ x ∈ B ⊔ Algebra.adjoin k {θ}, x ∈ F := fun x hx => by
    have := hsub hx
    rwa [IntermediateField.mem_toSubalgebra, IntermediateField.mem_restrictScalars] at this
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hzc
  have hzF : g / h ∈ F := F.div_mem (hsub' g hg) (hsub' h hh)
  have : Algebra.IsAlgebraic L F := IntermediateField.isAlgebraic_adjoin_simple hθ.isIntegral
  exact (Algebra.IsAlgebraic.isAlgebraic (R := L) (⟨g / h, hzF⟩ : F)).algHom (IsScalarTower.toAlgHom L F Ω)

end
end UnitBallLifting
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
