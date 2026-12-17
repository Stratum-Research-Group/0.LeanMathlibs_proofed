import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ModelReduction
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.TwistedNorm
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartFaceIdealPrimality
open scoped NNReal

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PolytopeSubalgebraNormality AddMonoidAlgebra

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K] {r s m : ℕ}

def levelModelEquiv (L : FunctionFieldFormOver g B K) (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField)
    (hphi : Function.Injective (monomialEval (k := L.E) e ⊤ z (Fin.elim0 : Fin 0 → L.FormField))) : levelMonoidAlgebra L.toDiscreteSubfieldOver s 0 t ≃+* logChartAlgebra L t e z :=
  (((levelMonoidAlgebra L.toDiscreteSubfieldOver s 0 t).equivMapOfInjective
    ((monomialEval (k := L.E) e ⊤ z (Fin.elim0 : Fin 0 → L.FormField)).restrictScalars L.valuation.integer) hphi).trans
      (Subalgebra.equivOfEq _ _ (map_monomialEval_levelMonoidAlgebra L t e z (Fin.elim0 : Fin 0 → L.FormField)))).toRingEquiv

theorem coe_levelModelEquiv_apply (L : FunctionFieldFormOver g B K) (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField)
    (hphi : Function.Injective (monomialEval (k := L.E) e ⊤ z (Fin.elim0 : Fin 0 → L.FormField))) (x : levelMonoidAlgebra L.toDiscreteSubfieldOver s 0 t) :
    ((levelModelEquiv L t e z hphi x : logChartAlgebra L t e z) : L.FormField) = monomialEval (k := L.E) e ⊤ z (Fin.elim0 : Fin 0 → L.FormField) x := rfl

theorem monomialEval_single_eq_monomialTerm (L : FunctionFieldFormOver g B K) (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField) (q : L.E × (Fin r → ℤ)) :
    monomialEval (k := L.E) e ⊤ z (Fin.elim0 : Fin 0 → L.FormField)
      (single ((⟨q.2, trivial⟩ : (⊤ : AddSubmonoid (Fin r → ℤ))), (0 : (Fin s ⊕ Fin 0) →₀ ℕ)) q.1) = monomialTerm e q := by
  simp [monomialEval, lift_single, monomialHom, monomial, monomialTerm, laurentMonomial, Algebra.smul_def]

theorem faceComplementIdeal_eq_map_modelFaceComplementIdeal (L : FunctionFieldFormOver g B K) (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField)
    (hphi : Function.Injective (monomialEval (k := L.E) e ⊤ z (Fin.elim0 : Fin 0 → L.FormField))) (F' : Set (L.E × (Fin r → ℤ))) :
    faceComplementIdeal L t e z F' = (modelFaceComplementIdeal L.toDiscreteSubfieldOver t s 0 F').map (levelModelEquiv L t e z hphi) := by
  rw [modelFaceComplementIdeal, Ideal.map_span, faceComplementIdeal]
  congr 1
  ext y
  constructor
  · rintro ⟨q, hq, hy⟩
    refine ⟨⟨single ((⟨q.2, trivial⟩ : (⊤ : AddSubmonoid (Fin r → ℤ))), (0 : (Fin s ⊕ Fin 0) →₀ ℕ)) q.1,
      single_mem_levelMonoidAlgebra L.toDiscreteSubfieldOver t _ _ hq.1.1⟩, ⟨q, hq, rfl⟩, ?_⟩
    refine Subtype.ext ?_
    change ((levelModelEquiv L t e z hphi _ : logChartAlgebra L t e z) : L.FormField) = _
    rw [coe_levelModelEquiv_apply, hy]
    exact monomialEval_single_eq_monomialTerm L e z q
  · rintro ⟨x, ⟨q, hq, hx⟩, rfl⟩
    refine ⟨q, hq, ?_⟩
    change ((levelModelEquiv L t e z hphi x : logChartAlgebra L t e z) : L.FormField) = _
    rw [coe_levelModelEquiv_apply]
    change monomialEval (k := L.E) e ⊤ z (Fin.elim0 : Fin 0 → L.FormField) (x : AddMonoidAlgebra L.E _) = _
    rw [hx]
    exact monomialEval_single_eq_monomialTerm L e z q
end

theorem faceQuotientIsNormalDomain : FaceQuotientIsNormalDomain.{u} := by
  intro kk _ g B K _ _ L r s m t e z hm hli F' hF
  rcases faceCutOutByPoint kk g B L.toDiscreteSubfieldOver r m t hm F' hF with hall | ⟨τ, h1, h2⟩
  · have hbot : faceComplementIdeal L t e z F' = ⊥ := by
      rw [faceComplementIdeal, Ideal.span_eq_bot]
      rintro x ⟨q, ⟨hq, hqF⟩, -⟩
      exact absurd (hall ▸ hq) hqF
    rw [hbot]
    have : IsIntegrallyClosed (logChartAlgebra L t e z) := logChartAlgebraIntegrallyClosed kk g B K L r s m t e z hm hli
    exact ⟨(RingEquiv.quotientBot (logChartAlgebra L t e z)).toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv (RingEquiv.quotientBot (logChartAlgebra L t e z)).symm⟩
  · have hphi := monomialEval_injective e _ z (Fin.elim0 : Fin 0 → L.FormField) hli
    obtain ⟨hD, hI⟩ := isDomain_and_isIntegrallyClosed_quotient_modelFaceIdeal (c := s) (d := 0) L.toDiscreteSubfieldOver t τ h1 F' h2
    let Eq := Ideal.quotientEquiv (modelFaceComplementIdeal L.toDiscreteSubfieldOver t s 0 F') (faceComplementIdeal L t e z F') (levelModelEquiv L t e z hphi) (faceComplementIdeal_eq_map_modelFaceComplementIdeal L t e z hphi F')
    exact ⟨Eq.symm.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv Eq⟩

theorem logChartFaceIdealPrime : LogChartFaceIdealPrime.{u} := logChartFaceIdealPrime_of_faceQuotientIsNormalDomain faceQuotientIsNormalDomain

end Desingularization.SemistableReduction.LevelIdeals
