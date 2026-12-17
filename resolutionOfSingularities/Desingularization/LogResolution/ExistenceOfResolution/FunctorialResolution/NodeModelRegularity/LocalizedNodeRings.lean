import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.NodeRelation
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.QuotientRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.LocalizedNodeRings
open IsLocalRing

universe u

section
section

variable (p : ℕ) [Fact p.Prime] (R : ℕ) (P : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRing.{u} p R)) [P.IsPrime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.localizationQuotientMap :
    Localization.AtPrime (P.comap (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R}))) →+*
      Localization.AtPrime P :=
  Localization.localRingHom (P.comap (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R}))) P
    (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R})) rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.localizationQuotientMap_surjective : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.localizationQuotientMap p R P) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.localRingHom_quotient_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R) P

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isLocalHom_localizationQuotientMap : IsLocalHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.localizationQuotientMap p R P) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.localizationQuotientMap; infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.localizationQuotientMap_algebraMap (x : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.localizationQuotientMap p R P (algebraMap _ _ x) =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRing.{u} p R) (Localization.AtPrime P) (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R}) x) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.localizationQuotientMap; exact Localization.localRingHom_to_map _ _ _ rfl x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.mem_span_of_localizationQuotientMap_eq_zero (y : Localization.AtPrime (P.comap (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R}))))
    (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.localizationQuotientMap p R P y = 0) :
    y ∈ Ideal.span {(algebraMap _ (Localization.AtPrime (P.comap (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R}))))
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R))} := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.localizationQuotientMap at hy
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.ker_localRingHom_quotient_le_span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R) P (RingHom.mem_ker.2 hy)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.nodeRelation_mem_comap : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R ∈ P.comap (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R})) := by
  rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
  exact P.zero_mem

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ker_localizationQuotientMap : RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.localizationQuotientMap p R P) =
    Ideal.span {(algebraMap _ (Localization.AtPrime (P.comap (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R}))))
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R))} := by
  refine le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.ker_localRingHom_quotient_le_span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R) P) ?_
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.localizationQuotientMap_algebraMap,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isRegularLocalRing_localization_nodeRing : IsRegularLocalRing (Localization.AtPrime P) := by
  set Q := P.comap (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R}))
  have hm : algebraMap _ (Localization.AtPrime Q) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R) ∈ maximalIdeal (Localization.AtPrime Q) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q _).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.nodeRelation_mem_comap p R P)
  have hreg := _root_.IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton hm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.nodeRelation_not_mem_maximalIdeal_sq p R Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.nodeRelation_mem_comap p R P))
  exact IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime Q ⧸ Ideal.span
    {algebraMap _ (Localization.AtPrime Q) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R)})
    ((Ideal.quotEquivOfEq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ker_localizationQuotientMap p R P).symm).trans (RingHom.quotientKerEquivOfSurjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.localizationQuotientMap_surjective p R P)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.uniformizer_not_mem_maximalIdeal_sq_nodeRing (hT : Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R}) (MvPolynomial.X (Sum.inr 0)) ∈ P) :
    algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRing.{u} p R) (Localization.AtPrime P)
      (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R}) (MvPolynomial.X (Sum.inr 0))) ∉
      maximalIdeal (Localization.AtPrime P) ^ 2 := by
  intro h
  have hT' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.uniformizer_not_mem_maximalIdeal_sq_sup_span_nodeRelation p R _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.nodeRelation_mem_comap p R P) hT
  rw [Ideal.map_span, Set.image_singleton] at hT'
  apply hT'
  have hmax : maximalIdeal (Localization.AtPrime P) ≤
      (maximalIdeal (Localization.AtPrime (P.comap (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R}))))).map
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.localizationQuotientMap p R P) := by
    intro b hb
    obtain ⟨a, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.localizationQuotientMap_surjective p R P b
    refine Ideal.mem_map_of_mem _ ?_
    intro ha; exact hb (ha.map _)
  have h1 : maximalIdeal (Localization.AtPrime P) ^ 2 ≤
      (maximalIdeal (Localization.AtPrime (P.comap (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R})))) ^ 2).map
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.localizationQuotientMap p R P) := by
    rw [Ideal.map_pow]; exact Ideal.pow_right_mono hmax 2
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.localizationQuotientMap_algebraMap] at h
  have h2 := h1 h
  rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.localizationQuotientMap_surjective p R P)] at h2
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h2
  exact Submodule.mem_sup.2 ⟨a, ha, b, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.mem_span_of_localizationQuotientMap_eq_zero p R P b (by simpa using hb), hab⟩

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.LocalizedNodeRings
