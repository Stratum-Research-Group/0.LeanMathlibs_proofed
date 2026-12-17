import Foliation.AllRanks.Global.FieldCriterion.InvariantBasicOpenShrinking
import Foliation.AllRanks.Global.FieldCriterion.FieldCriterionFromDivisorialHalf
import Foliation.AllRanks.Global.FieldCriterion.KummerChartGaloisTransitivity
import Foliation.AllRanks.Global.LocalGoodness.GoodStarEtaleDescent
import Foliation.AllRanks.Global.LocalGoodness.ValuationSubringExtension
import Foliation.AllRanks.Global.LocalGoodness.ValuationExtensionAlongEtale

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Compat.Torification LocalGoodness InvariantIdeals KummerCharts Module Pointwise

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def DivisorialSpanConditionKummerInvariant (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) : Prop :=
  Algebra.IsAlgebraic K E → ∀ (A : Subalgebra k E) (P : Set E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ),
    IsKummerDatum K A (boundaryIdeal A P) G m h e → P ⊆ A → ∀ σ : KummerGroup K G m h e,
    ∀ μ μ' : AddValuation (fractionFieldIn (kummerChart K A G m h e)) (WithTop ℤ),
      IsDivisorialCenteredOver (fractionFieldIn (kummerChart K A G m h e)) (kummerChart K A G m h e) P μ →
      IsDivisorialCenteredOver (fractionFieldIn (kummerChart K A G m h e)) (kummerChart K A G m h e) P μ' →
      (∀ x y : fractionFieldIn (kummerChart K A G m h e), (y : E) = kummerAct σ x → μ' y = μ x) →
      foliationValuationLattice K F (fractionFieldIn (kummerChart K A G m h e)) μ' ⊆
                                derivationSpan (valuationRingIn (fractionFieldIn (kummerChart K A G m h e)) μ') (foliationLogDerivationExtensions K F (kummerChart K A G m h e) P) →
      foliationValuationLattice K F (fractionFieldIn (kummerChart K A G m h e)) μ ⊆
                                derivationSpan (valuationRingIn (fractionFieldIn (kummerChart K A G m h e)) μ) (foliationLogDerivationExtensions K F (kummerChart K A G m h e) P)

theorem kummerChart_divisorialSpan_of_etale (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (hTr : DivisorialSpanConditionKummerInvariant K F) [Module.Finite K F] (A : Subalgebra k E) (P : Set E) {r' t : ℕ}
    (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) (hD : IsKummerDatum K A (boundaryIdeal A P) G m h e)
    (hPA : P ⊆ A) (C : Subalgebra k E) (hBC : kummerChart K A G m h e ≤ C) (hEt : IsEtaleInclusion hBC)
    (hgood : IsFoliationGood K F C P) (Q : Ideal C) [hQ : Q.IsPrime] :
    ∃ f : A, f ∉ (Q.comap (Subalgebra.inclusion hBC).toRingHom).comap
        (Subalgebra.inclusion (le_kummerChart K A G m h e hD.mem_functionField)).toRingHom ∧
      LatticesInValuationSpans K F (awayIn (kummerChart K A G m h e) (f : E)) P := by
  classical
  haveI := hD.isAlgClosed_base; haveI := hD.charZero_base; haveI := hD.isAlgClosed_ambient
  have hG : ∀ i, G i ∈ K := fun i => (hD.frame_mem_ne_zero i).1
  have hh : ∀ a, h a ∈ K := fun a => (hD.equation_mem_ne_zero a).1
  haveI := kummerExtension_finiteDimensional K G m h e hG hh hD.rootDegree_pos hD.equationOrder_pos
  set hle := le_kummerChart K A G m h e hD.mem_functionField
  have hfgB : (kummerChart K A G m h e).FG := kummerChart_fg K A _ G m h e hD
  have hKB : K ≤ fractionFieldIn (kummerChart K A G m h e) := fun y hy =>
    (mem_fractionFieldIn_kummerChart_iff K A _ G m h e hD y).2 (mem_kummerField_of_mem K G m h e hy)
  have hPB : P ⊆ kummerChart K A G m h e := fun y hy => hle (hPA hy)

  letI : Algebra (kummerChart K A G m h e) C := (Subalgebra.inclusion hBC).toRingHom.toAlgebra
  haveI : Algebra.Etale (kummerChart K A G m h e) C := hEt
  let U : Set (PrimeSpectrum (kummerChart K A G m h e)) :=
    Set.range (PrimeSpectrum.comap (algebraMap (kummerChart K A G m h e) C))
  have hU : IsOpen U := by
    have hom : IsOpenMap (PrimeSpectrum.comap (algebraMap (kummerChart K A G m h e) C)) :=
      PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
    simpa [U, Set.image_univ] using hom _ isOpen_univ

  letI act := kummerGroupMulSemiringAction K A G m h e hD.mem_functionField
  letI : Algebra A (kummerChart K A G m h e) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : Module.Finite A (kummerChart K A G m h e) := kummerChart_moduleFinite K A _ G m h e hD
  haveI : Algebra.IsIntegral A (kummerChart K A G m h e) := inferInstance
  haveI : SMulCommClass (KummerGroup K G m h e) A (kummerChart K A G m h e) := ⟨fun σ a x => by
    apply Subtype.ext
    change kummerAct σ ((a : E) * (x : E)) = (a : E) * kummerAct σ (x : E)
    rw [kummerAct_map_mul σ (hle a.2).2 x.2.2, kummerAct_of_mem_base σ (hD.mem_functionField a a.2)]⟩
  haveI : Algebra.IsInvariant A (kummerChart K A G m h e) (KummerGroup K G m h e) := ⟨fun b hb => by
    have hinv := kummerChart_fixedPoints_eq K A _ G m h e hD
    have hbA : (b : E) ∈ (A : Set E) := by
      rw [← hinv]
      exact ⟨b.2, fun σ => congrArg Subtype.val (hb σ)⟩
    exact ⟨⟨b, hbA⟩, Subtype.ext rfl⟩⟩

  haveI := kummerChart_isIntegrallyClosed K A G m h e
  have hinj : Function.Injective (algebraMap (kummerChart K A G m h e) C) := fun a b hab =>
    Subtype.ext (show (a : E) = (b : E) from congrArg (fun z : C => (z : E)) hab)
  have hCnorm : IsIntegrallyClosed C := Curves.GaloisCharts.isIntegrallyClosed_of_etale_of_normal hinj
  haveI := hgood.1.1
  have hproj : Module.Projective C (foliationLogDerivations K F C P) := inferInstance

  obtain ⟨f, hfp, hfU⟩ := exists_away_subset_translates (G := KummerGroup K G m h e) U hU
    (PrimeSpectrum.comap (algebraMap A (kummerChart K A G m h e))
      ⟨Q.comap (algebraMap (kummerChart K A G m h e) C), inferInstance⟩)
    ⟨Q.comap (algebraMap (kummerChart K A G m h e) C), inferInstance⟩ ⟨⟨Q, hQ⟩, rfl⟩ rfl
  refine ⟨f, hfp, ?_⟩
  have hfB : (f : E) ∈ kummerChart K A G m h e := hle f.2
  have hf0 : (f : E) ≠ 0 := by
    intro h0
    apply hfp
    rw [show f = 0 from Subtype.ext h0]
    exact zero_mem _
  rw [latticesInValuationSpans_iff_field K F (awayIn (kummerChart K A G m h e) (f : E)) P (fractionFieldIn (kummerChart K A G m h e))
    (LocalGoodness.fractionFieldIn_awayIn (kummerChart K A G m h e) hfB)]
  intro μ hμ
  have hμB : IsDivisorialCenteredOver (fractionFieldIn (kummerChart K A G m h e)) (kummerChart K A G m h e) P μ :=
    ⟨hμ.1, fun x hx => hμ.2.1 x (KummerCharts.le_awayIn _ _ hx), hμ.2.2⟩
  refine (?_ : foliationValuationLattice K F _ μ ⊆ derivationSpan (valuationRingIn _ μ) (foliationLogDerivationExtensions K F (kummerChart K A G m h e) P)).trans
    (derivationSpan_mono' (LocalGoodness.foliationLogDerivationExtensions_subset_awayIn K F (kummerChart K A G m h e) hfB hf0 hPB))

  have hk := hμ.1.1
  have hBO : kummerChart K A G m h e ≤ valuationSubalgebraOfIntermediateField (fractionFieldIn (kummerChart K A G m h e)) μ hk := fun x hx => hμB.2.1 x hx
  haveI : (valuationMaximalIdeal (fractionFieldIn (kummerChart K A G m h e)) μ hk).IsMaximal := valuationMaximalIdeal_isMaximal _ _ hk
  let p' : Ideal (kummerChart K A G m h e) :=
    (valuationMaximalIdeal (fractionFieldIn (kummerChart K A G m h e)) μ hk).comap (Subalgebra.inclusion hBO).toRingHom
  haveI : p'.IsPrime := Ideal.comap_isPrime _ _
  have hp'mem : ∀ b : kummerChart K A G m h e, b ∈ p' ↔ (b : E) ∈ valuationMaximalIdealIn (fractionFieldIn (kummerChart K A G m h e)) μ :=
    fun b => Iff.rfl
  have hfnot : algebraMap A (kummerChart K A G m h e) f ∉ p' := by
    rw [hp'mem]
    rintro ⟨hfK, hpos⟩
    obtain ⟨hiK, hinv⟩ := hμ.2.1 _ (KummerCharts.inv_mem_awayIn (kummerChart K A G m h e) (f : E))
    have hone : (⟨(f : E), hfK⟩ : fractionFieldIn (kummerChart K A G m h e)) * ⟨(f : E)⁻¹, hiK⟩ = 1 :=
      Subtype.ext (mul_inv_cancel₀ hf0)
    have hsum : μ ⟨(f : E), hfK⟩ + μ ⟨(f : E)⁻¹, hiK⟩ = 0 := by
      rw [← AddValuation.map_mul, hone, AddValuation.map_one]
    have := lt_of_lt_of_le hpos (le_add_of_nonneg_right hinv)
    change 0 < μ ⟨(f : E), hfK⟩ + μ ⟨(f : E)⁻¹, hiK⟩ at this
    rw [hsum] at this
    exact lt_irrefl _ this
  obtain ⟨σ, P'', ⟨Q'', hQ''⟩, hP''⟩ := hfU ⟨p', inferInstance⟩ hfnot
  obtain ⟨-, hμ'ex⟩ := kummerGroupActsOnLogDerivationsAndCentredValuations K F A P G m h e hD hPA σ
  obtain ⟨μ', hμ'c, hμ'v⟩ := hμ'ex μ hμB
  apply hTr hK A P G m h e hD hPA σ μ μ' hμB hμ'c hμ'v
  apply valuativeCondition_of_etaleCover_of_extendsAlongEtale divisorialValuationExtendsAlongEtale K hK F (kummerChart K A G m h e) C P hfgB hKB hPB hCnorm ⟨hBC, hEt⟩
    hproj hgood.2 μ' hμ'c
  refine ⟨Q''.asIdeal, Q''.2, fun a ha => ?_⟩
  have h1 : (∃ haC : a ∈ C, (⟨a, haC⟩ : C) ∈ Q''.asIdeal) ↔
      (⟨a, ha⟩ : kummerChart K A G m h e) ∈ P''.asIdeal := by
    rw [← hQ'']
    constructor
    · rintro ⟨_, hq⟩; exact hq
    · intro hq; exact ⟨hBC ha, hq⟩
  rw [h1, hP'', Ideal.mem_pointwise_smul_iff_inv_smul_mem, hp'mem]
  have hxK : ((σ⁻¹ • (⟨a, ha⟩ : kummerChart K A G m h e) : kummerChart K A G m h e) : E) ∈
      fractionFieldIn (kummerChart K A G m h e) := mem_fractionFieldIn_of_mem _ (σ⁻¹ • (⟨a, ha⟩ : kummerChart K A G m h e)).2
  have haK : a ∈ fractionFieldIn (kummerChart K A G m h e) := mem_fractionFieldIn_of_mem _ ha
  have hval : μ' ⟨a, haK⟩ = μ ⟨_, hxK⟩ := hμ'v ⟨_, hxK⟩ ⟨a, haK⟩ (by
    have := congrArg (fun z : kummerChart K A G m h e => (z : E))
      (smul_inv_smul σ (⟨a, ha⟩ : kummerChart K A G m h e))
    exact this.symm)
  constructor
  · rintro ⟨_, h2⟩; exact ⟨haK, by rw [hval]; exact h2⟩
  · rintro ⟨_, h2⟩; exact ⟨hxK, by rw [← hval]; exact h2⟩

end Foliation.AllRanks.Global.FieldCriterion
