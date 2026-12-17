import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.AlgebraicBase
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.RestrictedEvaluation
open MvPowerSeries
open scoped Cardinal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FlagBases

theorem restrictedPowerSeries_reduction {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFlatModel : ExistsFlatModel.{u}) (hNu : ValuationInvariant.{u} k p) (hRF : ResidueFieldProperties.{u} k p) (hUE : HullDynamics.universalExtension.{u})
    (hBig : HullDynamics.largeExtension.{u} k) : FiniteExtensionBound k p := by
  intro K P _ _ _ _ _ η n n' j m T hfin hO M h A hWeightFrame hL
  have hR : residueFieldOf T := hRF K P η n n' j m T hfin
  obtain ⟨Q, iN, iU, iA, i, hQ, hiso, hcard⟩ := hBig P (#P)
  let E : FieldExtensionData k P := ⟨Q, hQ, i, hiso⟩
  haveI : CompleteSpace E.Q := Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GaussNormEstimates.completeSpace_of_sphericallyComplete hQ.sph
  haveI hinfR : Infinite (residue P) := infinite_residueField_of_large T.big
  haveI : Infinite (stalk P) := Infinite.of_surjective _ IsLocalRing.residue_surjective
  haveI : Infinite P := Infinite.of_injective (fun x : stalk P => (x : P)) Subtype.val_injective
  have hinf : Cardinal.aleph0 ≤ #P := Cardinal.aleph0_le_mk P
  have hRP : #(residue P) ≤ #P :=
    (Cardinal.mk_le_of_surjective IsLocalRing.residue_surjective).trans (Cardinal.mk_subtype_le _)
  set ι := residueMap (E.i : P →+* E.Q) E.iso
  set hfam : Fin M → (⊤ : IntermediateField k K) := fun a => ⟨h a, trivial⟩
  set B := A.map E.i
  have ht := exists_generator ι (hRP.trans_lt hcard) m
  have hXs : ∀ l, (X l : MvPowerSeries (Fin m) E.Q) ∈
      Submodule.span E.Q (Set.range fun a => exponentQuotient T E (hfam a)) := by
    intro l
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun P).1 (hL.1 l)
    have : (X l : MvPowerSeries (Fin m) E.Q) = ∑ a, E.i (c a) • exponentQuotient T E (hfam a) := by
      have h1 := congrArg (map (E.i : P →+* E.Q)) hc
      rw [map_X] at h1
      rw [← h1, _root_.map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_eq_C_mul, smul_eq_C_mul, _root_.map_mul, MvPowerSeries.map_C]; rfl
    rw [this]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hxr : ∀ a, basisElement (ex := exponentQuotient T E) hfam B a ∈ integerRing (Fin m) E.Q := fun a => by
    rw [generator_eq]; exact map_mem_integralSubring _ E.iso (generator_mem_ideal h A hR hWeightFrame a)
  have hfinQ := finite_of_invariant (extension_restrict T E) hfam B hFlatModel ι hQ.sph hQ.onto hXs hxr ht
    (fun w hw => exists_generators h A hUE hNu hR hO hWeightFrame hcard hinf w hw) (isAlgebraic_base h A hR hWeightFrame hL)
  set xb : Fin M → MvPolynomial (Fin m) (residue P) := fun a => Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FlagBases.reduction (T.coordinate h A a)
  have hxb : ∀ a, Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FlagBases.reduction (basisElement (ex := exponentQuotient T E) hfam B a) = MvPolynomial.map ι (xb a) := fun a => by
    rw [generator_eq]; exact reduction_map _ E.iso (generator_isRestricted h A a)
  have hA0 : baseAlgebra (ex := exponentQuotient T E) hfam B =
      Algebra.adjoin (residue E.Q) (Set.range fun a => MvPolynomial.map ι (xb a)) := by
    unfold baseAlgebra; congr 2; funext a; exact hxb a
  letI : Algebra (residue P) (residue E.Q) := ι.toAlgebra
  obtain ⟨ρ, hρ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap (residue P) (residue E.Q))
    (LinearMap.ker_eq_bot.2 ι.injective)
  have hone : ∀ b, ρ (ι b) = b := fun b => by
    have := LinearMap.congr_fun hρ b; exact this
  have hmul : ∀ a b, ρ (a * ι b) = ρ a * b := fun a b => by
    have : a * ι b = b • a := by rw [Algebra.smul_def, mul_comm]; rfl
    rw [this, _root_.map_smul, smul_eq_mul, mul_comm]
  have hint : ∀ l, _root_.IsIntegral (Algebra.adjoin (residue P) (Set.range xb))
      (MvPolynomial.X l : MvPolynomial (Fin m) (residue P)) := by
    intro l
    refine isIntegral_of_map ι ρ (_root_.map_add ρ) hmul hone xb _ ?_
    rw [MvPolynomial.map_X, ← hA0]
    exact Algebra.IsIntegral.isIntegral _
  obtain ⟨s, bb, hrep⟩ := exists_representation_of_isIntegral xb hint
  have hbl : ∀ i, ∃ b'' : MvPolynomial (Fin m) (stalk P), MvPolynomial.map (IsLocalRing.residue (stalk P)) b'' = bb i :=
    fun i => exists_lift (bb i)
  choose b'' hb'' using hbl
  refine ⟨s, fun i => MvPolynomial.map (stalk P).subtype (b'' i), fun i I => isIntegralPolynomial_map (b'' i) I,
    fun G hG => ?_⟩
  obtain ⟨G'', rfl⟩ := exists_lift_valuationRing hG
  obtain ⟨q, hq⟩ := hrep (MvPolynomial.map (IsLocalRing.residue (stalk P)) G'')
  have hql : ∀ i, ∃ q'' : MvPolynomial (Fin M) (stalk P), MvPolynomial.map (IsLocalRing.residue (stalk P)) q'' = q i :=
    fun i => exists_lift (q i)
  choose q'' hq'' using hql
  refine ⟨fun i => MvPolynomial.map (stalk P).subtype (q'' i), fun i I => isIntegralPolynomial_map (q'' i) I, ?_⟩
  have hxrI : ∀ a, T.coordinate h A a ∈ integerRing (Fin m) P := generator_mem_ideal h A hR hWeightFrame
  have hterm : ∀ i, MvPolynomial.aeval (T.coordinate h A) (MvPolynomial.map (stalk P).subtype (q'' i)) *
      ((MvPolynomial.map (stalk P).subtype (b'' i) : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P) ∈
        integerRing (Fin m) P :=
    fun i => (integerRing _ P).mul_mem (reduction_aeval _ hxrI (q'' i)).1 (coe_mem_integralSubring (isIntegralPolynomial_map _))
  have hGI := coe_mem_integralSubring (σ := Fin m) (isIntegralPolynomial_map G'')
  have hsumI := (integerRing (Fin m) P).sum_mem (t := Finset.univ) fun i _ => hterm i
  apply (reduction_eq_zero_iff ((integerRing _ P).sub_mem hGI hsumI)).1
  rw [reduction_sub hGI hsumI, reduction_sum _ _ fun i _ => hterm i, reduction_coe_map, hq, sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reduction_mul (reduction_aeval _ hxrI (q'' i)).1 (coe_mem_integralSubring (isIntegralPolynomial_map _)), (reduction_aeval _ hxrI (q'' i)).2,
    reduction_coe_map, hq'', hb'']

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
