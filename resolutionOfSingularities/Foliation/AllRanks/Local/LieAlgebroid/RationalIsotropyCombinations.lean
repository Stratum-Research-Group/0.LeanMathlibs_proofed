import Foliation.AllRanks.Local.LieAlgebroid.CotangentChangeOfBasis
import Foliation.AllRanks.Local.LieAlgebroid.LieAlgebroidFrame
import Foliation.AllRanks.Local.Assembly.DerivedFactsOsharp
import Foliation.AllRanks.Local.LieAndTame.NilpotentCombinationBaseChange

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

set_option linter.style.haveILetI false

open IsLocalRing Curves.Local.Derivations Curves.Local.ThickTowers Statement.RationalCharts Slicing LieAlgebroid Splitting

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

def restrictDerivationOsharp (D : UniformizationData k Ω E) (Y : Derivation k E E) (hY : ∀ z ∈ D.boundaryNormalization, Y z ∈ D.boundaryNormalization) :
    Derivation k D.boundaryNormalization D.boundaryNormalization :=
  Derivation.mk'
    { toFun := fun z => ⟨Y z, hY z z.2⟩
      map_add' := fun a b => Subtype.ext (by simp)
      map_smul' := fun c a => Subtype.ext (by simp) }
    (fun a b => Subtype.ext (by simp [Derivation.leibniz]))

theorem restrictDerivationOsharp_apply (Y : Derivation k E E) (hY : ∀ z ∈ D.boundaryNormalization, Y z ∈ D.boundaryNormalization) (z : D.boundaryNormalization) :
    ((restrictDerivationOsharp D Y hY z : D.boundaryNormalization) : E) = Y z := rfl

section TTO

variable {nb : Fin D.numBoundary → D.boundaryNormalization} (hnb : ∀ i, (nb i : E) = D.n i)
include hnb

theorem restrictDerivationOsharp_mem_logFoliationOn {Y : Derivation k E E} (hY : IsFoliationLogDerivation D Y) : restrictDerivationOsharp D Y hY.2.1 ∈ logFoliationOn D.K D.F D.boundaryNormalization nb := by
  refine Submodule.mem_inf.2 ⟨fun i => ?_, ⟨Y, hY.1, fun s => rfl⟩⟩
  obtain ⟨w, hw, he⟩ := hY.2.2 i
  refine Ideal.mem_span_singleton'.2 ⟨⟨w, hw⟩, Subtype.ext ?_⟩
  rw [restrictDerivationOsharp_apply, Subalgebra.coe_mul, hnb, he, mul_comm]

theorem exists_restrictDerivationOsharp_eq {V : Derivation k D.boundaryNormalization D.boundaryNormalization} (hV : V ∈ logFoliationOn D.K D.F D.boundaryNormalization nb) :
    ∃ (Y : Derivation k E E) (hY : IsFoliationLogDerivation D Y), restrictDerivationOsharp D Y hY.2.1 = V := by
  obtain ⟨hlog, θ, hθ, hag⟩ := Submodule.mem_inf.1 hV
  have hO : ∀ z ∈ D.boundaryNormalization, θ z ∈ D.boundaryNormalization := fun z hz => by rw [hag ⟨z, hz⟩]; exact (V ⟨z, hz⟩).2
  have hlam : IsLogDerivation D.boundaryNormalization D.n θ := by
    refine ⟨hO, fun i => ?_⟩
    have hl : (V (nb i) : D.boundaryNormalization) ∈ (Ideal.span {nb i} : Ideal D.boundaryNormalization) := hlog i
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hl
    refine ⟨w, w.2, ?_⟩
    rw [← hnb i, hag (nb i), ← hw, Subalgebra.coe_mul, mul_comm]
  refine ⟨θ, ⟨hθ, hlam⟩, ?_⟩
  refine Derivation.ext fun z => Subtype.ext ?_
  rw [restrictDerivationOsharp_apply]; exact hag z

theorem coordinates_isInMaximalIdeal_of_mem_maxIdeal_smul [CharZero k] [IsLocalRing D.boundaryNormalization] {ρ : ℕ} {X : Fin ρ → Derivation k E E}
    {al : Fin ρ → Fin D.numBoundary → ℤ} (hX : IsHomogeneousBasis D X al) {W : Derivation k D.boundaryNormalization D.boundaryNormalization}
    (hW : W ∈ (maximalIdeal D.boundaryNormalization) • logFoliationOn D.K D.F D.boundaryNormalization nb) :
    ∃ d : Fin ρ → E, (∀ j, IsInMaximalIdeal D.boundaryNormalization (d j)) ∧ ∀ w : D.boundaryNormalization, ((W w : D.boundaryNormalization) : E) = (∑ j, d j • X j) w := by
  refine Submodule.smul_induction_on hW ?_ ?_
  · intro r hr V hVT
    obtain ⟨θ, hθT, hθr⟩ := exists_restrictDerivationOsharp_eq hnb hVT
    obtain ⟨e, heO, heE⟩ := hX.spans θ hθT
    have hrm : IsInMaximalIdeal D.boundaryNormalization (r : E) := (isInMaximalIdeal_iff r.2).2 hr
    refine ⟨fun j => (r : E) * e j, fun j => isInMaximalIdeal_mul_right (heO j) hrm, fun w => ?_⟩
    rw [derivation_finset_sum_apply, Derivation.smul_apply, smul_eq_mul, Subalgebra.coe_mul, ← hθr, restrictDerivationOsharp_apply,
      heE, derivation_finset_sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Derivation.smul_apply, smul_eq_mul]; ring
  · rintro W1 W2 ⟨d1, hd1, h1⟩ ⟨d2, hd2, h2⟩
    refine ⟨d1 + d2, fun j => isInMaximalIdeal_add (hd1 j) (hd2 j), fun w => ?_⟩
    rw [Derivation.add_apply, Subalgebra.coe_add, h1, h2]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Derivation.add_apply]

end TTO

theorem derivation_finsetSum_apply {A M : Type*} [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M] [Module k M]
    {ι : Type*} (s : Finset ι) (f : ι → Derivation k A M) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := derivation_finset_sum_apply s f a

theorem rational_isotropy_eq_combination [CharZero k] {n ρ : ℕ} {ch : FrameAndBasisChoice D ρ} (hok : ch.IsAdmissible n) (hcont : ImageLiesInContinuous D)
    {bd : ResidueAlgebroidData ρ D.numBoundary ch.firstNormalRank ch.complementLength} (hbd : bd.IsOfChoice ch) [IsLocalRing D.boundaryNormalization]
    {nb : Fin D.numBoundary → D.boundaryNormalization} (hnb : ∀ i, (nb i : E) = D.n i)
    {s : ℕ} (X' : Fin s → Derivation k D.boundaryNormalization D.boundaryNormalization) (hii : IsSingularDerivationBasis (logFoliationOn D.K D.F D.boundaryNormalization nb) X')
    (θ : Fin s → Derivation k E E) (hθT : ∀ t, IsFoliationLogDerivation D (θ t)) (hθr : ∀ t, restrictDerivationOsharp D (θ t) (hθT t).2.1 = X' t)
    (cc : Fin s → Fin ρ → E) (hccO : ∀ t j, cc t j ∈ D.boundaryNormalization) (hccE : ∀ t, θ t = ∑ j, cc t j • ch.basis j)
    (h : Fin ρ → Ω) (hK : ∀ j, h j ∈ D.residueField) (hI : bd.toAlgebroid.MemIsotropy h) :
    ∃ β : Fin s → D.boundaryNormalization, ∀ j, h j = ∑ t, TerminalCase.sharpResidue D (β t) * TerminalCase.sharpResidue D (cc t j) := by
  classical
  have hV : D.IsValidWithoutGoodOrDensity n ρ := hok.isValid.1.toIsValidWithoutGoodOrDensity
  have hlift : ∀ j, ∃ z : E, z ∈ D.boundaryNormalization ∧ IsResidue D z (h j) := by
    intro j
    obtain ⟨a, b, hb, he⟩ := TerminalCase.exists_frac_of_mem_KT hV (hK j)
    exact ⟨(a : E) / (b : E), TerminalCase.frac_mem_boundaryNormalization hV a b hb, he ▸ TerminalCase.isResidue_frac hV a b hb⟩
  choose z hzO hzR using hlift
  set Z : Derivation k E E := ∑ j, z j • ch.basis j with hZ
  have hZT : IsFoliationLogDerivation D Z := Foliation.AllRanks.Local.LieAlgebroid.isFoliationLogDerivation_sum _ _ fun j _ => Foliation.AllRanks.Local.LieAlgebroid.isFoliationLogDerivation_smul (hzO j) (hok.isHomogeneousBasis.inTTxi j)
  have hFC : HasResidueCoordinates D ch.basis Z h := ⟨z, hzO, rfl, hzR⟩
  obtain ⟨-, -, -, hrest, -⟩ := lieAlgebroidFrameDecomposition k Ω E n ρ D ch hok hcont
  obtain ⟨-, -, -, -, -, -, -, hiso, -⟩ := hrest bd.anchor bd.structureConstants bd.boundaryCoefficients hbd.isResidueDerivation hbd.isStructureConstants hbd.isBoundaryCoefficients
  have hZ0 : IsInIsotropyIdeal D Z := (hiso Z h hFC).2 hI
  set V := restrictDerivationOsharp D Z hZT.2.1 with hVdef
  have hVT : V ∈ logFoliationOn D.K D.F D.boundaryNormalization nb := restrictDerivationOsharp_mem_logFoliationOn hnb hZT
  have hVii : IsSingularDerivationIn (logFoliationOn D.K D.F D.boundaryNormalization nb) V := ⟨hVT, fun w => (isInMaximalIdeal_iff (V w).2).1 (hZ0.2.1 w w.2)⟩
  obtain ⟨β, hβ⟩ := hii.2.1 V hVii
  obtain ⟨d, hd, hdE⟩ := coordinates_isInMaximalIdeal_of_mem_maxIdeal_smul hnb hok.isHomogeneousBasis hβ
  have hEq : Z - ∑ t, (β t : E) • θ t = ∑ j, d j • ch.basis j := by
    refine sub_eq_zero.1 (derivation_eq_zero_of_kills_boundaryNormalization hV (boundary_mem_boundaryNormalization_of_completion hok.isParameterCompletion) _ fun w hw => ?_)
    have h1 := hdE ⟨w, hw⟩
    rw [Derivation.sub_apply, Derivation.sub_apply, ← h1, derivation_finsetSum_apply, derivation_finsetSum_apply]
    rw [Derivation.sub_apply, derivation_finsetSum_apply]
    push_cast
    simp only [Pi.smul_apply, smul_eq_mul, MulMemClass.coe_mul]
    have e1 : ((V ⟨w, hw⟩ : D.boundaryNormalization) : E) = ∑ x, z x * ch.basis x w := by
      rw [hVdef, restrictDerivationOsharp_apply, hZ, derivation_finsetSum_apply]; simp only [Derivation.smul_apply, smul_eq_mul]
    have e2 : ∀ x, (((X' x) ⟨w, hw⟩ : D.boundaryNormalization) : E) = θ x w := fun x => by rw [← hθr x, restrictDerivationOsharp_apply]
    simp only [e1, e2]; ring
  have hcoef : ∀ j, z j - ∑ t, (β t : E) * cc t j = d j := by
    have h0 : ∑ j, (z j - ∑ t, (β t : E) * cc t j - d j) • ch.basis j = 0 := by
      have e : ∑ j, (z j - ∑ t, (β t : E) * cc t j - d j) • ch.basis j =
          (Z - ∑ t, (β t : E) • θ t) - ∑ j, d j • ch.basis j := by
        rw [hZ]
        simp only [hccE, Finset.smul_sum, smul_smul, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      rw [e, hEq, sub_self]
    intro j
    exact sub_eq_zero.1 (hok.isHomogeneousBasis.linearIndependent _ h0 j)
  refine ⟨β, fun j => ?_⟩
  have hz : z j = ∑ t, (β t : E) * cc t j + d j := by rw [← hcoef j]; ring
  have hr : IsResidue D (z j) (∑ t, TerminalCase.sharpResidue D (β t) * TerminalCase.sharpResidue D (cc t j) + 0) := by
    rw [hz]
    refine isResidue_add hV (isResidue_sum hV _ _ _ fun t _ => isResidue_mul hV (TerminalCase.sharpResidue_spec hV (β t).2)
      (TerminalCase.sharpResidue_spec hV (hccO t j))) ((isResidue_zero_iff_isInMaximalIdeal hV (hd j).1).2 (hd j))
  rw [add_zero] at hr
  exact isResidue_unique hV (hzR j) hr

end Foliation.AllRanks.Local.LieAlgebroid
