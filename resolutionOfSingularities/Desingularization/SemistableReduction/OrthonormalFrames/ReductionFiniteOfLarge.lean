import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.OrthonormalFrames.AlgebraicFrameReductions
import Desingularization.SemistableReduction.LevelSubgroups.RestrictedPowerSeries
open MvPowerSeries
open scoped Cardinal

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation Desingularization.SemistableReduction.AffinoidFrames.RestrictedSubrings

theorem reductionFiniteOfLarge {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFiniteUnipotent : FiniteOfUnipotentAction.{u}) (hNu : FlagInvariantOfIso.{u} k p) (hRF : RestrictionIsometric.{u} k p) (hUE : UniversalPolydiscs.IsometryExtends.{u})
    (hBig : UniversalPolydiscs.ExistsBigExtension.{u} k) : ReductionFiniteOfLarge k p := by
  intro K P _ _ _ _ _ η n n' j m T hfin hO M h A hOrthonormalFlag hL
  have hR : ExpansionProperties T := hRF K P η n n' j m T hfin
  obtain ⟨Q, iN, iU, iA, i, hQ, hiso, hcard⟩ := hBig P (fun c hc => T.big.triv c hc) (#P)
  let E : BigIsometricExtension k P := ⟨Q, hQ, i, hiso⟩
  haveI : CompleteSpace E.Q := Desingularization.SemistableReduction.AnalyticFrames.GaussPointCardinality.completeSpace_of_sphericallyComplete hQ.sph
  haveI hinfR : Infinite (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.infinite_residueField_of_isLargeValuedField T.big
  haveI : Infinite (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) := Infinite.of_surjective _ IsLocalRing.residue_surjective
  haveI : Infinite P := Infinite.of_injective (fun x : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P => (x : P)) Subtype.val_injective
  have hinf : Cardinal.aleph0 ≤ #P := Cardinal.aleph0_le_mk P
  have hRP : #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) ≤ #P :=
    (Cardinal.mk_le_of_surjective IsLocalRing.residue_surjective).trans (Cardinal.mk_subtype_le _)
  set ι := residueFieldMap (E.i : P →+* E.Q) E.iso
  set hfam : Fin M → (⊤ : IntermediateField k K) := fun a => ⟨h a, trivial⟩
  set B := A.map E.i
  have ht := exists_isGenericPoint ι (hRP.trans_lt hcard) m
  have hXs : ∀ l, (X l : MvPowerSeries (Fin m) E.Q) ∈
      Submodule.span E.Q (Set.range fun a => mapExpansion T E (hfam a)) := by
    intro l
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun P).1 (hL.1 l)
    have : (X l : MvPowerSeries (Fin m) E.Q) = ∑ a, E.i (c a) • mapExpansion T E (hfam a) := by
      have h1 := congrArg (map (E.i : P →+* E.Q)) hc
      rw [map_X] at h1
      rw [← h1, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]; rfl
    rw [this]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hxr : ∀ a, frameElement (ex := mapExpansion T E) hfam B a ∈ integralRestrictedSubring (Fin m) E.Q := fun a => by
    rw [frameElement_mapExpansion_eq_map]; exact map_mem_integralRestrictedSubring _ E.iso (restrictCoord_mem_integralRestrictedSubring h A hR hOrthonormalFlag a)
  have hfinQ := finite_residuePolynomialRing_of_isAlgebraic (isRestricted_mapExpansion T E) hfam B hFiniteUnipotent ι hQ.sph hQ.onto hXs hxr ht
    (fun w hw => exists_isometry_of_isGenericPoint h A hUE hNu hR hO hOrthonormalFlag hcard hinf w hw) (isAlgebraic_adjoinFrameReductions h A hR hOrthonormalFlag hL)
  set xb : Fin M → MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := fun a => reduction (T.restrictCoord h A a)
  have hxb : ∀ a, reduction (frameElement (ex := mapExpansion T E) hfam B a) = MvPolynomial.map ι (xb a) := fun a => by
    rw [frameElement_mapExpansion_eq_map]; exact reduction_map _ E.iso (isRestricted_restrictCoord h A a)
  have hA0 : adjoinFrameReductions (ex := mapExpansion T E) hfam B =
      Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (Set.range fun a => MvPolynomial.map ι (xb a)) := by
    unfold adjoinFrameReductions; congr 2; funext a; exact hxb a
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
    refine isIntegral_of_isIntegral_map_adjoin ι ρ (map_add ρ) hmul hone xb _ ?_
    rw [MvPolynomial.map_X, ← hA0]
    exact Algebra.IsIntegral.isIntegral _
  obtain ⟨s, bb, hrep⟩ := exists_finite_generators_of_isIntegral_X xb hint
  have hbl : ∀ i, ∃ b'' : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P), MvPolynomial.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) b'' = bb i :=
    fun i => exists_map_residue_eq (bb i)
  choose b'' hb'' using hbl
  refine ⟨s, fun i => MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype (b'' i), fun i I => hasIntegralCoeffs_map_subtype (b'' i) I,
    fun G hG => ?_⟩
  obtain ⟨G'', rfl⟩ := exists_map_subtype_eq_of_hasIntegralCoeffs hG
  obtain ⟨q, hq⟩ := hrep (MvPolynomial.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) G'')
  have hql : ∀ i, ∃ q'' : MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P), MvPolynomial.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) q'' = q i :=
    fun i => exists_map_residue_eq (q i)
  choose q'' hq'' using hql
  refine ⟨fun i => MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype (q'' i), fun i I => hasIntegralCoeffs_map_subtype (q'' i) I, ?_⟩
  have hxrI : ∀ a, T.restrictCoord h A a ∈ integralRestrictedSubring (Fin m) P := restrictCoord_mem_integralRestrictedSubring h A hR hOrthonormalFlag
  have hterm : ∀ i, MvPolynomial.aeval (T.restrictCoord h A) (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype (q'' i)) *
      ((MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype (b'' i) : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P) ∈
        integralRestrictedSubring (Fin m) P :=
    fun i => (integralRestrictedSubring _ P).mul_mem (reduction_aeval_map _ hxrI (q'' i)).1 (coe_mem_integralRestrictedSubring (hasIntegralCoeffs_map_subtype _))
  have hGI := coe_mem_integralRestrictedSubring (σ := Fin m) (hasIntegralCoeffs_map_subtype G'')
  have hsumI := (integralRestrictedSubring (Fin m) P).sum_mem (t := Finset.univ) fun i _ => hterm i
  apply (reduction_eq_zero_iff ((integralRestrictedSubring _ P).sub_mem hGI hsumI)).1
  rw [reduction_sub hGI hsumI, reduction_sum _ _ fun i _ => hterm i, reduction_coe_map_subtype, hq, sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reduction_mul (reduction_aeval_map _ hxrI (q'' i)).1 (coe_mem_integralRestrictedSubring (hasIntegralCoeffs_map_subtype _)), (reduction_aeval_map _ hxrI (q'' i)).2,
    reduction_coe_map_subtype, hq'', hb'']

end Desingularization.SemistableReduction.AffinoidFrames
