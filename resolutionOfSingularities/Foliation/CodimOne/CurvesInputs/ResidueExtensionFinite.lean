import Foliation.CodimOne.CurvesInputs.NormalizationEssFiniteType
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.LocalizationAtEvaluationKernel
import Foliation.CodimOne.CurvesInputs.EvaluationKernelPrimeAndSurjective
import Foliation.CodimOne.CurvesInputs.HenselianRingGeneratedByOmega
import Foliation.CodimOne.CurvesInputs.MonomialsAndValuationRingAdjoinOmega
import Foliation.CodimOne.CurvesInputs.HenselianHullInStrictHenselization
import Foliation.CodimOne.CurvesInputs.NormBallHenselian
import Foliation.CodimOne.CurvesInputs.ParametersAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.EvSurjectiveOnFTa
import Foliation.CodimOne.CurvesInputs.EvAndResElementary
import Foliation.CodimOne.CurvesInputs.TowerCoordinatesAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.ChartRingIsHenselization
import Foliation.CodimOne.CurvesInputs.AMIsHenselization
import Foliation.CodimOne.CurvesInputs.PolynomialsOverValuationRingNormal
import Foliation.CodimOne.CurvesInputs.HenselianHullIsHenselization
import Foliation.CodimOne.CurvesInputs.LocalizationAtNormBallIdeal
import Foliation.CodimOne.CurvesInputs.HenselizedChartRingInAM
import Foliation.CodimOne.CurvesInputs.HenselizationStatementsAssembly
import Foliation.CodimOne.CurvesInputs.LocalizationAtKernelOfEv
import Foliation.CodimOne.CurvesInputs.HenselizationLocalIndEtale
import Foliation.CodimOne.CurvesInputs.LocalMapIntoNormalization
import Foliation.CodimOne.CurvesInputs.ParamPolyLocalizationRegular
import Foliation.CodimOne.CurvesInputs.StrictHenselizationOfEssEtale
import Foliation.CodimOne.CurvesInputs.StrictHenselizationAsNormalHenselization
import Foliation.CodimOne.CurvesInputs.NormalityAndDominatingValuation
import Foliation.CodimOne.CurvesInputs.ExpansionChoicesExist
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

open IsLocalRing Polynomial

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations StrictHenselianSetting CodimOne.CurvesInputs LocalToGlobal

theorem _root_.Foliation.CodimOne.CurvesInputs.finite_of_adjoin_integral_generators {K0 L : Type u} [Field K0] [Field L] [Algebra K0 L] {ι : Type u} [Finite ι] (β : ι → L)
    (hβ : ∀ i, IsIntegral K0 (β i)) (hgen : ∀ z : L, z ∈ IntermediateField.adjoin K0 (Set.range β)) :
    Module.Finite K0 L := by
  haveI : Finite (Set.range β) := (Set.finite_range β).to_subtype
  haveI : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range β)) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hβ i)
  have htop : IntermediateField.adjoin K0 (Set.range β) = ⊤ := eq_top_iff.2 fun z _ => hgen z
  haveI : FiniteDimensional K0 (⊤ : IntermediateField K0 L) := by rw [← htop]; infer_instance
  exact Module.Finite.equiv (IntermediateField.topEquiv (F := K0) (E := L)).toLinearEquiv

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

set_option maxHeartbeats 1600000 in
theorem _root_.Foliation.CodimOne.CurvesInputs.residueField_finite_over_paramPolyLocalization (hS : S.IsStandardRings) [IsLocalRing (paramPolyLocalization S)] [IsLocalRing S.kummerNormalization] :
    letI : Algebra (paramPolyLocalization S) S.kummerNormalization := (Subalgebra.inclusion (paramPolyLocalization_le_Osharp hS)).toRingHom.toAlgebra
    haveI : IsLocalHom (algebraMap (paramPolyLocalization S) S.kummerNormalization) := paramPolyLocalization_isLocalHom hS
    Module.Finite (ResidueField (paramPolyLocalization S)) (ResidueField S.kummerNormalization) := by
  classical
  letI : Algebra (paramPolyLocalization S) S.kummerNormalization := (Subalgebra.inclusion (paramPolyLocalization_le_Osharp hS)).toRingHom.toAlgebra
  haveI : IsLocalHom (algebraMap (paramPolyLocalization S) S.kummerNormalization) := paramPolyLocalization_isLocalHom hS
  let ev0 : paramPolyLocalization S →+* Ω := (evAlgHom_of_isStdRg hS).toRingHom.comp (Subalgebra.inclusion (paramPolyLocalization_le_Osh hS)).toRingHom
  let evs : S.kummerNormalization →+* Ω := (evAlgHom_of_isStdRg hS).toRingHom.comp (Subalgebra.inclusion hS.kummerNormalization_le).toRingHom
  haveI : IsLocalHom ev0 := ⟨fun x hx => (isUnit_paramPolyLocalization_iff hS x).2 hx.ne_zero⟩
  haveI : IsLocalHom evs := ⟨fun x hx => (CodimOne.CurvesInputs.isUnit_Osharp_iff_ev_ne_zero hS x).2 hx.ne_zero⟩
  let ι0 : ResidueField (paramPolyLocalization S) →+* Ω := ResidueField.lift ev0
  let ιs : ResidueField S.kummerNormalization →+* Ω := ResidueField.lift evs
  have hι0 : ∀ x : paramPolyLocalization S, ι0 (residue (paramPolyLocalization S) x) = S.residueEval x := fun x => ResidueField.lift_residue_apply ev0 x
  have hιs : ∀ x : S.kummerNormalization, ιs (residue S.kummerNormalization x) = S.residueEval x := fun x => ResidueField.lift_residue_apply evs x
  have hcompat : ∀ z, ιs (algebraMap (ResidueField (paramPolyLocalization S)) (ResidueField S.kummerNormalization) z) = ι0 z := by
    intro z
    obtain ⟨x, rfl⟩ := residue_surjective z
    rw [ResidueField.algebraMap_residue, hιs, hι0]; rfl
  have hιsinj : Function.Injective ιs := ιs.injective

  have hL0R : ∀ x ∈ IntermediateField.adjoin k (S.residueMap '' (S.liftField : Set E)), ∃ w, ι0 w = x := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      have hfC : f ∈ paramPolyLocalization S := adjoin_liftField_n_le_paramPolyLocalization hS (Algebra.subset_adjoin (Or.inl hf))
      exact ⟨residue (paramPolyLocalization S) ⟨f, hfC⟩, by rw [hι0]; exact ev_eq_res_of_mem_liftField_of_isStdRg hS hf⟩
    | algebraMap c =>
      exact ⟨residue (paramPolyLocalization S) (algebraMap k (paramPolyLocalization S) c), by rw [hι0]; exact hS.residueEval_algebraMap c⟩
    | add x y _ _ hx hy =>
      obtain ⟨w1, h1⟩ := hx; obtain ⟨w2, h2⟩ := hy
      exact ⟨w1 + w2, by rw [_root_.map_add, h1, h2]⟩
    | inv x _ hx =>
      obtain ⟨w, h⟩ := hx
      exact ⟨w⁻¹, by rw [map_inv₀, h]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨w1, h1⟩ := hx; obtain ⟨w2, h2⟩ := hy
      exact ⟨w1 * w2, by rw [_root_.map_mul, h1, h2]⟩

  have hlift : ∀ a ∈ S.residueField, ∃ z : ResidueField S.kummerNormalization, ιs z = a := by
    intro a ha
    obtain ⟨h, hh, hra⟩ := hS.residueMap_surj a ha
    have hh' : h ∈ S.kummerNormalization := o_le_oSharp_of_isStdRg hS hh
    refine ⟨residue S.kummerNormalization ⟨h, hh'⟩, ?_⟩
    rw [hιs]; show S.residueEval h = a; rw [hS.residueEval_eq_residueMap h hh, hra]

  have halg : ∀ z : ResidueField S.kummerNormalization, ιs z ∈ S.residueField → IsIntegral (ResidueField (paramPolyLocalization S)) z := by
    intro z hz
    obtain ⟨p, hp0, hp⟩ := isAlgebraic_residueField_over_res_liftField_of_isStdRg hS _ hz
    set p' := p.map (algebraMap (IntermediateField.adjoin k (S.residueMap '' (S.liftField : Set E))) Ω) with hp'
    have hlifts : p' ∈ lifts ι0 := by
      refine (lifts_iff_coeff_lifts _).2 fun n => ?_
      rw [hp', coeff_map]
      exact hL0R _ (p.coeff n).2
    obtain ⟨q, hq⟩ := hlifts
    have hq' : q.map ι0 = p' := hq
    have hq0 : q ≠ 0 := by
      rintro rfl
      have h0 : p' = 0 := by rw [← hq', Polynomial.map_zero]
      exact hp0 (Polynomial.map_injective _ (algebraMap (IntermediateField.adjoin k (S.residueMap '' (S.liftField : Set E))) Ω).injective
        (by rw [Polynomial.map_zero]; exact h0))
    have hzq : aeval z q = 0 := by
      apply hιsinj
      rw [_root_.map_zero, aeval_def, hom_eval₂]
      have e1 : ιs.comp (algebraMap (ResidueField (paramPolyLocalization S)) (ResidueField S.kummerNormalization)) = ι0 := RingHom.ext hcompat
      rw [e1, ← eval_map, hq', hp', eval_map_algebraMap]
      exact hp
    have hA : IsAlgebraic (ResidueField (paramPolyLocalization S)) z := ⟨q, hq0, hzq⟩
    exact hA.isIntegral

  obtain ⟨t, ht⟩ := hS.frame_standard.1.2.2.fg
  have htK : ∀ a ∈ t, a ∈ S.residueField := fun a ha => by rw [← ht]; exact IntermediateField.subset_adjoin k _ ha
  choose β hβ using fun a : t => hlift a (htK a a.2)
  refine finite_of_adjoin_integral_generators β (fun a => halg _ (by rw [hβ a]; exact htK a a.2)) fun z => ?_
  set F := IntermediateField.adjoin (ResidueField (paramPolyLocalization S)) (Set.range β) with hF
  have hKF : ∀ x ∈ S.residueField, ∃ w ∈ F, ιs w = x := by
    intro x hx
    rw [← ht] at hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact ⟨β ⟨x, hx⟩, IntermediateField.subset_adjoin _ _ ⟨⟨x, hx⟩, rfl⟩, hβ ⟨x, hx⟩⟩
    | algebraMap c =>
      refine ⟨algebraMap (ResidueField (paramPolyLocalization S)) (ResidueField S.kummerNormalization) (residue (paramPolyLocalization S) (algebraMap k (paramPolyLocalization S) c)),
        F.algebraMap_mem _, ?_⟩
      rw [hcompat, hι0]; exact hS.residueEval_algebraMap c
    | add x y _ _ hx hy =>
      obtain ⟨w1, hw1, h1⟩ := hx; obtain ⟨w2, hw2, h2⟩ := hy
      exact ⟨w1 + w2, add_mem hw1 hw2, by rw [_root_.map_add, h1, h2]⟩
    | inv x _ hx =>
      obtain ⟨w, hw, h⟩ := hx
      exact ⟨w⁻¹, inv_mem hw, by rw [map_inv₀, h]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨w1, hw1, h1⟩ := hx; obtain ⟨w2, hw2, h2⟩ := hy
      exact ⟨w1 * w2, mul_mem hw1 hw2, by rw [_root_.map_mul, h1, h2]⟩
  have hzK : ιs z ∈ S.residueField := by
    obtain ⟨x, rfl⟩ := residue_surjective z
    rw [hιs]; exact hS.residueEval_mem_residueField x x.2
  obtain ⟨w, hwF, hw⟩ := hKF _ hzK
  rw [← hιsinj hw]; exact hwF

end Foliation.Curves.LocalToGlobal
