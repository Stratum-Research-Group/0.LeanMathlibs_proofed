import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PrincipalSubmodules
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularLocalRingCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrincipalSncOfRegularMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SpanInIdealSpan
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.RegularSncAtPrimes
open IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.partial_regular_parameters_of_maximalIdeal_eq_span {R : Type u} [CommRing R] [IsRegularLocalRing R] {s c : ℕ} (x : Fin s → R) (y : Fin c → R)
    (hm : maximalIdeal R = Ideal.span (Set.range x ∪ Set.range y))
    (hd : ringKrullDim R = ((s + c : ℕ) : WithBot ℕ∞)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x := by
  classical
  let z : Fin s ⊕ Fin c → R := Sum.elim x y
  have hr : Set.range z = Set.range x ∪ Set.range y := Set.Sum.elim_range x y
  have hz : ∀ i, z i ∈ maximalIdeal R := fun i => by
    rw [hm, ← hr]; exact Ideal.subset_span ⟨i, rfl⟩
  have hli := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.linearIndependent_toCotangent_of_span_eq_maximalIdeal z hz (by rw [hr, hm]) (by rw [hd]; simp)
  exact ⟨fun l => hz (Sum.inl l), hli.comp Sum.inl Sum.inl_injective⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.span_singleton_unit_mul' {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K} {u g : K}
    (hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R u) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {u * g} = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {g} :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.spanIn_singleton_unit_mul hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.isUnit_in_subalgebra_of_isUnit {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {u : R}
    (hu : IsUnit u) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (u : K) := by
  obtain ⟨v, rfl⟩ := hu
  have h1 : ((v : R) : K) * ((v⁻¹ : Rˣ) : R) = 1 := by
    rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
  refine ⟨(v : R).2, left_ne_zero_of_mul_eq_one h1, ?_⟩
  rw [inv_eq_of_mul_eq_one_right h1]
  exact ((v⁻¹ : Rˣ) : R).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.snc_of_regular_snc_at_primes : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.SncOfRegularSncAtPrimes.{u} := by
  intro k K A _ _ _ _ _ _ ι t hinj hreg R hR
  classical
  obtain ⟨P', hP', rfl⟩ := hR
  let PA : Ideal A := P'.comap ι.rangeRestrict.toRingHom
  have : PA.IsPrime := Ideal.comap_isPrime _ _
  let j : A →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P' := (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt ι.range P')).toRingHom.comp ι.rangeRestrict.toRingHom
  let _ : Algebra A (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') := j.toAlgebra
  have hj : ∀ a, ((algebraMap A (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') a : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') : K) = ι a := fun a => rfl
  have : IsLocalization PA.primeCompl (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') := by
    refine ⟨⟨?_, ?_, ?_⟩⟩
    · rintro ⟨b, hb⟩
      have hb' : ι.rangeRestrict b ∉ P' := hb
      have hu := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.isUnitIn_localizationAt hb'
      exact IsUnit.of_mul_eq_one (⟨_, hu.2.2⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') (Subtype.ext (mul_inv_cancel₀ hu.2.1))
    · intro z
      obtain ⟨a, b, hb, hz⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt hP').1 z.2
      obtain ⟨a0, ha0⟩ := a.2
      obtain ⟨b0, hb0⟩ := b.2
      have hbb : ι.rangeRestrict b0 = b := Subtype.ext hb0
      have ha0' : ι a0 = a := ha0
      have hb0' : ι b0 = b := hb0
      refine ⟨(a0, ⟨b0, ?_⟩), Subtype.ext ?_⟩
      · show ι.rangeRestrict b0 ∉ P'
        rw [hbb]; exact hb
      · show (z : K) * ι b0 = ι a0
        rw [hz, ← ha0', ← hb0']
        exact div_mul_cancel₀ _ (by rw [hb0']; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.coe_ne_zero_of_not_mem hb)
    · intro x y hxy
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      exact hinj (congrArg Subtype.val hxy)
  let e := IsLocalization.algEquiv PA.primeCompl (Localization.AtPrime PA) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P')
  obtain ⟨hreg0, s, c, x, y, a, v, hm, hd, ha, ht⟩ := hreg PA inferInstance
  have : IsRegularLocalRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') := IsRegularLocalRing.of_ringEquiv e.toRingEquiv
  let x' : Fin s → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P' := fun i => e (x i)
  let y' : Fin c → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P' := fun i => e (y i)
  have hm' : maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') = Ideal.span (Set.range x' ∪ Set.range y') := by
    have h1 : Set.range x' ∪ Set.range y' = e.toRingEquiv '' (Set.range x ∪ Set.range y) := by
      rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]; rfl
    rw [h1, ← Ideal.map_span, ← hm]
    ext r
    rw [Ideal.mem_map_of_equiv]
    constructor
    · intro hr
      refine ⟨e.toRingEquiv.symm r, ?_, by simp⟩
      rw [mem_maximalIdeal, mem_nonunits_iff] at hr ⊢
      intro hu; exact hr (by simpa using hu.map e.toRingEquiv)
    · rintro ⟨z, hz, rfl⟩
      rw [mem_maximalIdeal, mem_nonunits_iff] at hz ⊢
      intro hu; exact hz (by simpa using hu.map e.toRingEquiv.symm)
  have hd' : ringKrullDim (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') = ((s + c : ℕ) : WithBot ℕ∞) := by
    rw [← hd]; exact (ringKrullDim_eq_of_ringEquiv e.toRingEquiv).symm
  have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.partial_regular_parameters_of_maximalIdeal_eq_span x' y' hm' hd'
  have hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.principalIdeal (ι t) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') {((∏ l, x' l ^ a l : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') : K)} := by
    have h2 : ι t = ((e v : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') : K) * ((∏ l, x' l ^ a l : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt ι.range P') : K) := by
      rw [← hj, ← e.commutes, ht, map_mul, map_prod]
      simp only [map_pow, Subalgebra.coe_mul]
      rfl
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn _ {ι t} = _
    rw [h2]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.span_singleton_unit_mul' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.isUnit_in_subalgebra_of_isUnit ((Units.isUnit v).map e))
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.isStrictNormalCrossingsPrincipal_of_regular_monomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.principalIdeal (ι t)) _ s x' a hP ha hπ).1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.RegularSncAtPrimes
