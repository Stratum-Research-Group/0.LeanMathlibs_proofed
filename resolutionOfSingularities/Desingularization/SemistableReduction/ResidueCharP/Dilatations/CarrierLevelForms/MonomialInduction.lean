import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ImageSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FaceQuotientNormalDomain
open scoped NNReal

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PolytopeSubalgebraNormality AddMonoidAlgebra

theorem phi_single {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldFormOver g B K)
    {r s : ℕ} (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField) (p : (⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin s ⊕ Fin 0) →₀ ℕ)) (c : L.E) :
    monomialEval (k := L.E) e ⊤ z (Fin.elim0 : Fin 0 → L.FormField) (single p c) =
      monomialTerm e (c, (p.1 : Fin r → ℤ)) * p.2.prod fun j n => Sum.elim z (Fin.elim0 : Fin 0 → L.FormField) j ^ n := by
  simp [monomialEval, lift_single, monomialHom, monomial, monomialTerm, laurentMonomial, Algebra.smul_def, mul_assoc]

theorem monomialInduction : ResidueTermsLinearIndependent.{u} := by
  intro kk _ g K _ _ L A' r s m t e z hch ξ hξ hv hker K' _ _ ρ hρ ι q β f hqF hinj hf
  classical
  obtain ⟨-, hm, ⟨hPA, -⟩, hli⟩ := id hch
  have hAξ : A' ≤ ξ := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hξ).2.1
  have hface := MonomialResidues.isFace_unitFace (z := z) hPA hAξ
  rcases faceCutOutByPoint kk g g.E₀ L.toDiscreteSubfieldOver r m t hm _ hface with hall | ⟨τ, h1, h2⟩
  · exfalso
    have hpi : (L.subfieldUniformizer, (0 : Fin r → ℤ)) ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t := by
      refine ⟨fun s' => ?_, fun h => L.ne (congrArg Subtype.val h)⟩
      show g.vE _ ≤ 1
      have : g.vE L.ϖ ≤ 1 := L.lt.le
      simpa [DiscreteSubfieldOver.subfieldUniformizer] using this
    rw [← hall] at hpi
    have hU := hpi.2
    rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const] at hU
    exact hv.2 hU
  have hphi := monomialEval_injective e _ z (Fin.elim0 : Fin 0 → L.FormField) hli
  rw [linearIndependent_iff]
  intro l hl
  by_contra hl0
  obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.2 hl0
  choose ũ hũ using fun i => MonomialResidues.exists_residueMap_levelIntegerToInteger_eq L.toDiscreteSubfieldOver (l i)
  have hu0 : ∀ i, (((ũ i : L.E), (0 : Fin r → ℤ)) : L.E × (Fin r → ℤ)) ∈ polytopeMonoid L.toDiscreteSubfieldOver t := fun i s' => by
    show g.vE _ ≤ 1
    have hu2 : g.vE (((ũ i : L.E)) : g.Eb) ≤ 1 := (ũ i).2
    simpa using hu2
  have hqm : ∀ i, ((ũ i : L.E) * (q i).1, ((q i).2 : Fin r → ℤ)) ∈ polytopeMonoid L.toDiscreteSubfieldOver t := fun i => by
    have := MonomialResidues.mul_mem_monomials (hu0 i) (hqF i).1.1
    simpa only [zero_add] using this
  have hterm : ∀ i, monomialTerm e ((ũ i : L.E) * (q i).1, (q i).2) = algebraMap L.E L.FormField (ũ i : L.E) * monomialTerm e (q i) := fun i => by
    have := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul e (((ũ i : L.E), (0 : Fin r → ℤ)) : L.E × (Fin r → ℤ)) (q i)
    rw [zero_add, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const] at this
    exact this
  let p : ι → (⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin s ⊕ Fin 0) →₀ ℕ) := fun i => (⟨(q i).2, trivial⟩, β i)
  have hpinj : Function.Injective p := by
    intro i j h
    have h1' : (q i).2 = (q j).2 := congrArg (fun w : (⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin s ⊕ Fin 0) →₀ ℕ) => (w.1 : Fin r → ℤ)) h
    have h2' : β i = β j := congrArg Prod.snd h
    exact hinj (show ((q i).2, β i) = ((q j).2, β j) by rw [h1', h2'])
  let xm : levelMonoidAlgebra L.toDiscreteSubfieldOver s 0 t := ∑ i ∈ l.support,
    ⟨single (p i) ((ũ i : L.E) * (q i).1), single_mem_levelMonoidAlgebra L.toDiscreteSubfieldOver t (p i) _ (hqm i)⟩
  let Y : ξ := ∑ i ∈ l.support, algebraMap L.valuation.integer ξ (ũ i) * f i
  have hY : (Y : L.FormField) = (levelModelEquiv L t e z hphi xm : L.FormField) := by
    change (Y : L.FormField) = ((levelModelEquiv L t e z hphi).toRingHom xm : L.FormField)
    simp only [Y, xm, RingHom.map_finsetSum, AddSubmonoidClass.coe_finsetSum, RingEquiv.coe_toRingHom]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = (levelModelEquiv L t e z hphi (⟨single (p i) ((ũ i : L.E) * (q i).1), _⟩) : L.FormField)
    rw [coe_levelModelEquiv_apply]
    change _ = monomialEval (k := L.E) e ⊤ z (Fin.elim0 : Fin 0 → L.FormField) (single (p i) ((ũ i : L.E) * (q i).1))
    rw [phi_single, show ((p i).1 : Fin r → ℤ) = (q i).2 from rfl, hterm, mul_assoc, ← hf i]
    rfl
  have hρY : ρ Y = 0 := by
    rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [Y, RingHom.map_finsetSum, map_mul, hρ.compat, hũ, Algebra.smul_def]
  have hxmI : levelModelEquiv L t e z hphi xm ∈ faceComplementIdeal L t e z (unitFace L t e ξ) := by
    refine hker _ ?_
    rw [← hY]
    exact (hρ.ker Y).1 hρY
  rw [faceComplementIdeal_eq_map_modelFaceComplementIdeal L t e z hphi] at hxmI
  obtain ⟨x0, hx0, hx0e⟩ := (Ideal.mem_map_of_equiv _ _).1 hxmI
  have hxm0 : xm ∈ modelFaceComplementIdeal L.toDiscreteSubfieldOver t s 0 (unitFace L t e ξ) := by
    rwa [← (levelModelEquiv L t e z hphi).injective hx0e]
  have hψ : modelReduction L.toDiscreteSubfieldOver t τ s 0 h1 xm = 0 := by
    rw [← RingHom.mem_ker, ker_modelReduction L.toDiscreteSubfieldOver t τ h1 _ h2]
    exact hxm0
  have hc := congrArg (fun w => w.coeff (embedExponents ⊤ (p k))) hψ
  simp only [modelReduction_coeff, embedAlgHom_coeff_embedExponents] at hc
  have hcoef : (xm : AddMonoidAlgebra L.E ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin s ⊕ Fin 0) →₀ ℕ))).coeff (p k) = (ũ k : L.E) * (q k).1 := by
    simp only [xm, AddSubmonoidClass.coe_finsetSum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff_single]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      rw [Finsupp.single_apply, if_neg (fun h => hik (hpinj h))]
    · intro h; exact absurd hk h
  rw [hcoef] at hc
  have hlt := (residueOrZero_eq_zero_iff (h1 _ (hqm k))).1 hc
  have hq1 : twistedNorm L.toDiscreteSubfieldOver τ (q k) = 1 := (h2 _ (hqF k).1).1 (hqF k)
  have hlt' : g.vE (((ũ k : L.E)) : g.Eb) < 1 := by
    have e1 : twistedNorm L.toDiscreteSubfieldOver τ ((ũ k : L.E) * (q k).1, (q k).2) = g.vE (((ũ k : L.E)) : g.Eb) * twistedNorm L.toDiscreteSubfieldOver τ (q k) := by
      simp only [twistedNorm, Subfield.coe_mul, map_mul, mul_assoc]
    have : twistedNorm L.toDiscreteSubfieldOver τ ((ũ k : L.E) * (q k).1, (q k).2) < 1 := hlt
    rwa [e1, hq1, mul_one] at this
  have : l k = 0 := by
    rw [← hũ k]
    exact (g.ρ_ker _).2 hlt'
  exact (Finsupp.mem_support_iff.1 hk) this

end Desingularization.SemistableReduction.LevelIdeals
