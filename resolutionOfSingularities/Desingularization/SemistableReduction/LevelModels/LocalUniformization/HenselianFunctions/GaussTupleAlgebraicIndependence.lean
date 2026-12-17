import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra
namespace BallDynamics
namespace BallPointCompatibility
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {N : ℕ} {a : Fin N → Ω} {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω}

theorem extension_apply_eq_of_eq_base (φ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (P : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (hP : ∀ (f : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a))) pg ph, ‖evalAlgHom B a ph‖ = 1 →
      (f : Ω) = evalAlgHom B a pg / evalAlgHom B a ph → P f = evalMovedHom φ a pg / evalMovedHom φ a ph)
    (f : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a))) (b : B) (hf : (f : Ω) = b) : P f = φ b := by
  rw [hP f (C b) 1 (by rw [map_one, norm_one]) (by rw [map_one, div_one, evalAlgHom_C]; exact hf), map_one, div_one,
    evalMovedHom_C]

theorem extension_apply_eq_of_eq_param (φ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (P : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (hP : ∀ (f : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a))) pg ph, ‖evalAlgHom B a ph‖ = 1 →
      (f : Ω) = evalAlgHom B a pg / evalAlgHom B a ph → P f = evalMovedHom φ a pg / evalMovedHom φ a ph)
    (f : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a))) (i : Fin N) (hf : (f : Ω) = a i) : P f = a i := by
  rw [hP f (X i) 1 (by rw [map_one, norm_one]) (by rw [map_one, div_one, evalAlgHom_X]; exact hf), map_one, div_one,
    evalMovedHom_X]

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

theorem coeff_eq_mul_coeff_of_evalAlgHom_eq_mul {L : IntermediateField k Ω} (hBL : ∀ f ∈ B, f ∈ L) (hG : IsGaussTuple (normValuation Ω) L.val a 1) {z : Ω}
    (hz : IsAlgebraic L z) {pg ph : MvPolynomial (Fin N) B} (h : evalAlgHom B a pg = z * evalAlgHom B a ph) (d : Fin N →₀ ℕ) :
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
  have hev : ∀ p : MvPolynomial (Fin N) B, aeval a (p.map ιF) = evalAlgHom B a p := fun p => by
    rw [aeval_def, eval₂_map, hcomp, evalAlgHom_apply]
  have hq : aeval a (pg.map ιF - C zF * ph.map ιF) = 0 := by
    rw [map_sub, map_mul, aeval_C, hev, hev, h]; exact sub_eq_zero.2 rfl
  have h0 := hind (show aeval a (pg.map ιF - C zF * ph.map ιF) = aeval a 0 by rw [hq, map_zero])
  have hd := congrArg (fun q => ((q.coeff d : F) : Ω)) h0
  simp only [AddMonoidAlgebra.coeff_sub_apply, coeff_C_mul, coeff_map, MvPolynomial.coeff_zero_apply] at hd
  rw [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, ZeroMemClass.coe_zero, sub_eq_zero] at hd
  exact hd

theorem extension_apply_eq_of_isAlgebraic {L : IntermediateField k Ω} (hBL : ∀ f ∈ B, f ∈ L) (hG : IsGaussTuple (normValuation Ω) L.val a 1)
    (φ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hφ : ∀ f : B, ‖φ f - f‖ < 1)
    (P : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (hP : ∀ (f : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a))) pg ph, ‖evalAlgHom B a ph‖ = 1 →
      (f : Ω) = evalAlgHom B a pg / evalAlgHom B a ph → P f = evalMovedHom φ a pg / evalMovedHom φ a ph)
    (M : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hBM : B ≤ M) (φM : M →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hM : ∀ f : B, φM (Subalgebra.inclusion hBM f) = φ f)
    (f : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a))) (z : M) (hz : IsAlgebraic L (z : Ω))
    (hfz : (f : Ω) = z) : P f = φM z := by
  obtain ⟨pg, ph, hh, hf⟩ := exists_eq_evalAlgHom_div_of_mem_centerSubalgebra f.2
  rw [hP f pg ph hh hf]
  have ha1 := norm_eq_one_of_isGaussTuple hG
  have h0 : evalAlgHom B a ph ≠ 0 := fun h => by rw [h, norm_zero] at hh; exact zero_ne_one hh
  have q0 : evalMovedHom φ a ph ≠ 0 := fun h => by
    have := norm_evalMovedHom_eq_one_of_norm_evalAlgHom ha1 φ hφ hh; rw [h, norm_zero] at this; exact zero_ne_one this
  have hzg : evalAlgHom B a pg = (z : Ω) * evalAlgHom B a ph := by
    rw [← hfz, hf, div_mul_cancel₀ _ h0]
  have hc := coeff_eq_mul_coeff_of_evalAlgHom_eq_mul hBL hG hz hzg
  let ιM : B →+* M := (Subalgebra.inclusion hBM : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] M)
  have hmap : pg.map ιM = C z * ph.map ιM := by
    ext d
    rw [coeff_map, coeff_C_mul, coeff_map]
    show ((Subalgebra.inclusion hBM (pg.coeff d) : M) : Ω) = (z : Ω) * ((Subalgebra.inclusion hBM (ph.coeff d) : M) : Ω)
    rw [Subalgebra.coe_inclusion, Subalgebra.coe_inclusion]
    exact hc d
  have hphi : ∀ p : MvPolynomial (Fin N) B, evalMovedHom φ a p = eval₂ (φM : M →+* Ω) a (p.map ιM) := fun p => by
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
  have hsub : B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) {θ} ≤ (F.restrictScalars k).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) := by
    refine sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_)
    · rw [Subalgebra.mem_restrictScalars, IntermediateField.mem_toSubalgebra, IntermediateField.mem_restrictScalars]
      exact F.algebraMap_mem (⟨f, hBL f hf⟩ : L)
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx, SetLike.mem_coe, Subalgebra.mem_restrictScalars, IntermediateField.mem_toSubalgebra,
        IntermediateField.mem_restrictScalars]
      exact IntermediateField.mem_adjoin_simple_self L θ
  have hsub' : ∀ x ∈ B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) {θ}, x ∈ F := fun x hx => by
    have := hsub hx
    rwa [Subalgebra.mem_restrictScalars, IntermediateField.mem_toSubalgebra, IntermediateField.mem_restrictScalars] at this
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hzc
  have hzF : g / h ∈ F := F.div_mem (hsub' g hg) (hsub' h hh)
  have : Algebra.IsAlgebraic L F := IntermediateField.isAlgebraic_adjoin_simple hθ.isIntegral
  exact (Algebra.IsAlgebraic.isAlgebraic (R := L) (⟨g / h, hzF⟩ : F)).algHom (IsScalarTower.toAlgHom L F Ω)

end
end BallPointCompatibility
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
