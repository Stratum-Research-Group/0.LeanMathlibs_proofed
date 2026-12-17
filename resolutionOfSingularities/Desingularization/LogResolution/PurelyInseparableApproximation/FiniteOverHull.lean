import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.PurelyInseparableApproximation.FrameReductionAlgebraic
import Desingularization.LogResolution.AdditivePolynomials.SeriesEvaluation
open MvPowerSeries
open scoped Cardinal

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries

theorem finiteOverHullOfLarge {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFiniteUnipotent : FiniteOfUnipotentAction.{u}) (hNu : FlagInvariantUnderIso.{u} k p) (hRF : RestrictionIsometricRingHom.{u} k p) (hUE : FiberSystems.IsometryExtends.{u})
    (hBig : FiberSystems.ExistsBigIsometricExtension.{u} k) : FiniteOverHullOfLarge k p := by
  intro K P _ _ _ _ _ η n n' j m T hO M h A hOrthonormalFlag hL
  have hR : ResIsMultiplicativeIsometric T := hRF K P η n n' j m T
  obtain ⟨Q, iN, iU, iA, i, hQ, hiso, hcard⟩ := hBig P (fun c hc => T.big.triv c hc) (#P)
  let E : BigIsometricExtension k P := ⟨Q, hQ, i, hiso⟩
  haveI : CompleteSpace E.Q := Desingularization.LogResolution.AnalyticFrames.GaussPointExtension.completeSpace_of_sphericallyComplete hQ.sph
  haveI hinfR : Infinite (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.infinite_residueField_of_isLargeValuedField T.big
  haveI : Infinite (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) := Infinite.of_surjective _ IsLocalRing.residue_surjective
  haveI : Infinite P := Infinite.of_injective (fun x : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P => (x : P)) Subtype.val_injective
  have hinf : Cardinal.aleph0 ≤ #P := Cardinal.aleph0_le_mk P
  have hRP : #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) ≤ #P :=
    (Cardinal.mk_le_of_surjective IsLocalRing.residue_surjective).trans (Cardinal.mk_subtype_le _)
  set ι := residueFieldMap (E.i : P →+* E.Q) E.iso
  set hfam : Fin M → (⊤ : IntermediateField k K) := fun a => ⟨h a, trivial⟩
  set B := A.map E.i
  have ht := exists_isGenericOver ι (hRP.trans_lt hcard) m
  have hXs : ∀ l, (X l : MvPowerSeries (Fin m) E.Q) ∈
      Submodule.span E.Q (Set.range fun a => expansionMapQ T E (hfam a)) := by
    intro l
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun P).1 (hL.1 l)
    have : (X l : MvPowerSeries (Fin m) E.Q) = ∑ a, E.i (c a) • expansionMapQ T E (hfam a) := by
      have h1 := congrArg (map (E.i : P →+* E.Q)) hc
      rw [map_X] at h1
      rw [← h1, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]; rfl
    rw [this]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hxr : ∀ a, frameSeries (ex := expansionMapQ T E) hfam B a ∈ integralRestrictedSeries (Fin m) E.Q := fun a => by
    rw [frameSeries_expansionMapQ_eq_map]; exact map_mem_integralRestrictedSeries _ E.iso (hullRestriction_mem_integralRestrictedSeries h A hR hOrthonormalFlag a)
  have hfinQ := moduleFinite_residueMvPolynomial (isRestricted_expansionMapQ T E) hfam B hFiniteUnipotent ι hQ.sph hQ.onto hXs hxr ht
    (fun w hw => exists_isometry_data_of_isGenericOver h A hUE hNu hR hO hOrthonormalFlag hcard hinf w hw) (isAlgebraic_frameReductionAdjoin h A hR hOrthonormalFlag hL)
  set xb : Fin M → MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := fun a => reduction (T.hullRestriction h A a)
  have hxb : ∀ a, reduction (frameSeries (ex := expansionMapQ T E) hfam B a) = MvPolynomial.map ι (xb a) := fun a => by
    rw [frameSeries_expansionMapQ_eq_map]; exact reduction_map _ E.iso (isRestricted_hullRestriction h A a)
  have hA0 : frameReductionAdjoin (ex := expansionMapQ T E) hfam B =
      Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (Set.range fun a => MvPolynomial.map ι (xb a)) := by
    unfold frameReductionAdjoin; congr 2; funext a; exact hxb a
  letI : Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) := ι.toAlgebra
  obtain ⟨ρ, hρ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q))
    (LinearMap.ker_eq_bot.2 ι.injective)
  have hone : ∀ b, ρ (ι b) = b := fun b => by
    have := LinearMap.congr_fun hρ b; exact this
  have hmul : ∀ a b, ρ (a * ι b) = ρ a * b := fun a b => by
    have : a * ι b = b • a := by rw [Algebra.smul_def, mul_comm]; rfl
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have hint : ∀ l, IsIntegral (Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (Set.range xb))
      (MvPolynomial.X l : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) := by
    intro l
    refine isIntegral_adjoin_of_isIntegral_map ι ρ (map_add ρ) hmul hone xb _ ?_
    rw [MvPolynomial.map_X, ← hA0]
    exact Algebra.IsIntegral.isIntegral _
  obtain ⟨s, bb, hrep⟩ := exists_finite_generators_of_isIntegral xb hint
  have hbl : ∀ i, ∃ b'' : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P), MvPolynomial.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) b'' = bb i :=
    fun i => exists_map_residue_eq (bb i)
  choose b'' hb'' using hbl
  refine ⟨s, fun i => MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype (b'' i), fun i I => isIntegralCoeffs_map_subtype (b'' i) I,
    fun G hG => ?_⟩
  obtain ⟨G'', rfl⟩ := exists_map_subtype_eq_of_isIntegralCoeffs hG
  obtain ⟨q, hq⟩ := hrep (MvPolynomial.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) G'')
  have hql : ∀ i, ∃ q'' : MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P), MvPolynomial.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) q'' = q i :=
    fun i => exists_map_residue_eq (q i)
  choose q'' hq'' using hql
  refine ⟨fun i => MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype (q'' i), fun i I => isIntegralCoeffs_map_subtype (q'' i) I, ?_⟩
  have hxrI : ∀ a, T.hullRestriction h A a ∈ integralRestrictedSeries (Fin m) P := hullRestriction_mem_integralRestrictedSeries h A hR hOrthonormalFlag
  have hterm : ∀ i, MvPolynomial.aeval (T.hullRestriction h A) (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype (q'' i)) *
      ((MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype (b'' i) : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P) ∈
        integralRestrictedSeries (Fin m) P :=
    fun i => (integralRestrictedSeries _ P).mul_mem (aeval_mem_integralRestrictedSeries_and_reduction_eq _ hxrI (q'' i)).1 (coe_mem_integralRestrictedSeries (isIntegralCoeffs_map_subtype _))
  have hGI := coe_mem_integralRestrictedSeries (σ := Fin m) (isIntegralCoeffs_map_subtype G'')
  have hsumI := (integralRestrictedSeries (Fin m) P).sum_mem (t := Finset.univ) fun i _ => hterm i
  apply (reduction_eq_zero_iff ((integralRestrictedSeries _ P).sub_mem hGI hsumI)).1
  rw [reduction_sub hGI hsumI, reduction_sum _ _ fun i _ => hterm i, reduction_coe_map_subtype, hq, sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reduction_mul (aeval_mem_integralRestrictedSeries_and_reduction_eq _ hxrI (q'' i)).1 (coe_mem_integralRestrictedSeries (isIntegralCoeffs_map_subtype _)), (aeval_mem_integralRestrictedSeries_and_reduction_eq _ hxrI (q'' i)).2,
    reduction_coe_map_subtype, hq'', hb'']

end Desingularization.LogResolution.DeckTransformations
