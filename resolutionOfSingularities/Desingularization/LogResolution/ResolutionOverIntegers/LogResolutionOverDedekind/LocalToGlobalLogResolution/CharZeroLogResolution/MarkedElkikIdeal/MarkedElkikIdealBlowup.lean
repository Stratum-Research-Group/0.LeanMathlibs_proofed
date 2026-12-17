import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.CompleteIntersectionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.ComponentLogResolutionEqualChar
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.RegularPolynomialRings
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup TopologicalSpace Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ResolvesByBlowupOfLocalResolution

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution Desingularization.LogResolution.JacobianResolution.NonRegularLocusBlowup Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.AffineChartReduction

namespace ElkikIdealNonContainment

theorem not_prodMarkedElkikIdeal_le_of_isSncIdealFamily (hU : MarkedElkikIdealNotLeOfRegularSnc.{u}) (κ : Type u) [Field κ] [CharZero κ] (m N : ℕ) {B : Type u} [CommRing B]
    (φ : PolynomialRingOverPowerSeries κ m N →+* B) (hφ : Function.Surjective φ) {c : ℕ} (col : Fin c → Fin N) (hcol : Function.Injective col)
    (Q : Ideal B) [Q.IsPrime]
    (hS : IsSncIdealFamily (Localization.AtPrime Q) ⊤
      (fun j => Ideal.span {algebraMap B (Localization.AtPrime Q) (φ (MvPolynomial.X (col j)))})) :
    ¬ prodMarkedElkikIdeal φ col ≤ Q := by
  have hr : IsRegularLocalRing (Localization.AtPrime (Q.comap φ)) :=
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.RegularPolynomialPowerSeriesRings.isNoetherianAndRegularPolynomialRings κ m N).2.1 _ ((Ideal.ne_top_iff_one _).1 (Ideal.IsPrime.ne_top inferInstance))
  have hc := hU κ m N B φ hφ c col hcol Q hr hS
  intro hle
  unfold prodMarkedElkikIdeal at hle
  obtain ⟨I, -, hI⟩ := (Ideal.IsPrime.prod_le inferInstance).1 hle
  exact hc I hI

end ElkikIdealNonContainment

theorem existsBlowupGoodAlongSpecialFiber_of_markedElkikIdeal (hC : MarkedElkikIdealNotLeOfRegularSnc.{u}) (hCh : GoodAtBlowupOfMarkedElkikIdeal.{u}) (hL : LocalLogResolutionOfCompleteIntersection.{u}) : ExistsBlowupIsSncAtAlongSpecialFiber.{u} := by
  classical
  intro κ _ _ m Y _ f _ E hE ht c dd hdd hoff V hV
  have hd : ∀ y j, ∃ (U : Y.affineOpens) (g : Γ(Y, U.1)), y ∈ U.1 ∧ (dd j).ideal U = Ideal.span {g} := fun y j => by
    obtain ⟨U, g, hy, -, hU⟩ := hdd j y
    exact ⟨U, g, hy, hU⟩
  choose U π hcol hU hπ hUE hUd using fun y => exists_affine_chart_span_singleton E hE dd y (hd y)
  choose N φ col hφ hcolinj hφcol hφt using fun y => exists_surjective_polynomialRing_vars_eq κ m f (U y) (hcol y)
  let El : ∀ y, Ideal Γ(Y, (U y).1) := fun y => prodMarkedElkikIdeal (φ y) (col y)
  have hpre : ∀ y, (U y).2.fromSpec.base ⁻¹' (E.support : Set Y) = Desingularization.LogResolution.JacobianResolution.zeroLocus (B := Γ(Y, (U y).1)) (π y) :=
    fun y => preimage_support_eq_zeroLocus_of_ideal_eq_span E (U y) (π y) (hUE y)
  have hEl : ∀ y (Q : PrimeSpectrum Γ(Y, (U y).1)), El y ≤ Q.asIdeal →
      π y ∈ Q.asIdeal ∧ (U y).2.fromSpec.base Q ∉ (V : Set Y) := by
    intro y Q hQ
    have key : ∀ (E' : Y.IdealSheafData) (r : Γ(Y, (U y).1)), E'.ideal (U y) = Ideal.span {r} → r ∉ Q.asIdeal →
        IsSncAt E' dd ((U y).2.fromSpec Q) → False := by
      intro E' r hr hrQ hG'
      have hS := isSncIdealFamily_localization_of_isSncAt (U y) Q E' r hr hrQ dd (hcol y) (hUd y) hG'
      simp only [← hφcol y] at hS
      exact ElkikIdealNonContainment.not_prodMarkedElkikIdeal_le_of_isSncIdealFamily hC κ m (N y) (φ y) (hφ y) (col y) (hcolinj y) Q.asIdeal hS hQ
    refine ⟨?_, fun hv => key ⊤ 1 ?_ ?_ (hV _ hv).2⟩
    · by_contra hn
      refine key E (π y) (hUE y) hn (hoff _ fun hmem => hn ?_)
      have : Q ∈ (U y).2.fromSpec.base ⁻¹' (E.support : Set Y) := hmem
      rw [hpre] at this
      exact this
    · rw [Ideal.span_singleton_one]; rfl
    · exact (Ideal.ne_top_iff_one _).1 (Ideal.IsPrime.ne_top inferInstance)
  let I : Y → Y.IdealSheafData := fun y => (Desingularization.Blowup.specIdealSheaf (El y)).map (U y).2.fromSpec
  have hI : ∀ y, ((I y).support : Set Y) ⊆ (E.support : Set Y) ∩ (V : Set Y)ᶜ := by
    intro y
    have : IsOpenImmersion (U y).2.fromSpec := (U y).2.isOpenImmersion_fromSpec
    have := quasiCompact_of_isOpenImmersion (U y).2.fromSpec
    show (((Desingularization.Blowup.specIdealSheaf (El y)).map (U y).2.fromSpec).support : Set Y) ⊆ _
    rw [Scheme.IdealSheafData.support_map, TopologicalSpace.Closeds.coe_closure]
    refine closure_minimal ?_ (E.support.isClosed.inter V.isOpen.isClosed_compl)
    rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨h1, h2⟩ := hEl y Q ((mem_support_specIdealSheaf_iff _ _).1 hQ)
    refine ⟨?_, h2⟩
    have : Q ∈ Desingularization.LogResolution.JacobianResolution.zeroLocus (B := Γ(Y, (U y).1)) (π y) := h1
    rw [← hpre] at this
    exact this
  obtain ⟨s, hsc⟩ := (isCompact_univ (X := Y)).elim_finite_subcover (fun y => ((U y).1 : Set Y)) (fun y => (U y).1.2)
    (fun y _ => Set.mem_iUnion.2 ⟨y, hU y⟩)
  let J : Y.IdealSheafData := ∏ y ∈ s, I y
  have hJ : (J.support : Set Y) ⊆ (E.support : Set Y) ∩ (V : Set Y)ᶜ := support_prod_subset s I fun y _ => hI y
  obtain ⟨Y₁, ρ, hρ⟩ := Desingularization.Blowup.exists_isBlowupAlongIdealSheaf Y J
  have := isNoetherian_of_isBlowupAlongIdealSheaf hρ
  have hgood : ∀ w ∈ (E.comap ρ).support, HasLogResolutionNear Y₁ (E.comap ρ) (comapFamily dd ρ) w := by
    intro w hw
    have hw' : ρ.base w ∈ (E.support : Set Y) := by
      have : w ∈ ((E.comap ρ).support : Set Y₁) := hw
      rw [Scheme.IdealSheafData.support_comap] at this
      exact this
    obtain ⟨y, hys, hwy⟩ : ∃ y ∈ s, ρ w ∈ (U y).1 := by simpa using hsc (Set.mem_univ (ρ w))
    set g := (U y).2.fromSpec with hg
    have : IsOpenImmersion g := (U y).2.isOpenImmersion_fromSpec
    have := quasiCompact_of_isOpenImmersion g
    obtain ⟨j', hj'⟩ := exists_specIdealSheaf_eq (B := Γ(Y, (U y).1)) ((∏ z ∈ s.erase y, I z).comap g)
    have hJg : J.comap g = Desingularization.Blowup.specIdealSheaf (El y * j') := by
      rw [specIdealSheaf_mul, hj']
      show (∏ z ∈ s, I z).comap g = _
      rw [← Finset.mul_prod_erase s I hys, Scheme.IdealSheafData.comap_mul]
      congr 1
      exact comap_map_eq_of_flat_of_mono g _
    have hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf (pullback.snd ρ g) (Desingularization.Blowup.specIdealSheaf (El y * j')) := hJg ▸ isBlowupAlongIdealSheaf_pullback_snd_comap_of_flat hρ g
    obtain ⟨M, hM⟩ := exists_pow_mem_of_support_subset_zeroLocus (El y * j') (π y) (by
      rw [← hJg, ← hpre, Scheme.IdealSheafData.support_comap]
      intro x hx
      exact (hJ hx).1)
    have hw2 : w ∈ Set.range (pullback.fst ρ g) := by
      rw [Scheme.Pullback.range_fst, Set.mem_preimage, hg, (U y).2.range_fromSpec]
      exact hwy
    obtain ⟨q, rfl⟩ := hw2
    have hEg : E.comap g = idealSheafSpanSingleton (π y) := comap_fromSpec_eq_idealSheafSpanSingleton E (U y) (π y) (hUE y)
    have hdg : ∀ j, (dd j).comap g = idealSheafSpanSingleton ((φ y) (MvPolynomial.X (col y j))) := fun j => by
      rw [hφcol]; exact comap_fromSpec_eq_idealSheafSpanSingleton (dd j) (U y) _ (hUd y j)
    have hq : (pullback.snd ρ g).base q ∈ Desingularization.LogResolution.JacobianResolution.zeroLocus (B := Γ(Y, (U y).1)) (π y) := by
      rw [← hpre]
      show g (pullback.snd ρ g q) ∈ (E.support : Set Y)
      rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
      exact hw'
    have htv : ∀ i, (φ y) (parameter κ (N y) i) ∈ Ideal.span {π y} := fun i => by
      rw [← hUE y]; exact hφt y i E (ht i)
    have hC' := hCh hL κ m (N y) _ (φ y) (hφ y) c (col y) (hcolinj y) (π y) M j' htv hM _ _ hb (hπ y) q hq
    have e1 : (E.comap ρ).comap (pullback.fst ρ g) = (idealSheafSpanSingleton (π y)).comap (pullback.snd ρ g) := by
      rw [← hEg, ← Scheme.IdealSheafData.comap_comp, pullback.condition, Scheme.IdealSheafData.comap_comp]
    have e2 : comapFamily (comapFamily dd ρ) (pullback.fst ρ g) =
        comapFamily (fun i => idealSheafSpanSingleton ((φ y) (MvPolynomial.X (col y i)))) (pullback.snd ρ g) := funext fun i => by
      show ((dd i).comap ρ).comap _ = (idealSheafSpanSingleton _).comap _
      rw [← hdg i, ← Scheme.IdealSheafData.comap_comp, pullback.condition, Scheme.IdealSheafData.comap_comp]
    apply hasLogResolutionNear_of_openImmersion (pullback.fst ρ g)
    rw [e1, e2]
    exact hC'
  obtain ⟨a, W, ρ', hρ', ha, hinv, hgw⟩ := hasLogResolutionOfNear Y₁ (E.comap ρ) (Fin c) (comapFamily dd ρ) hgood
  obtain ⟨K, hKb, hKs⟩ := blowupCompIsBlowup Y Y₁ W ρ ρ' J a hρ hρ'
  refine ⟨K, W, ρ' ≫ ρ, hKb, fun x hx => ?_, fun y hy => ?_, fun w hw => ?_⟩
  · rcases hKs hx with h | ⟨w, hw, rfl⟩
    · exact (hJ h).1
    · have : w ∈ ((E.comap ρ).support : Set Y₁) := ha hw
      rw [Scheme.IdealSheafData.support_comap] at this
      exact this
  · have hyJ : y ∉ (J.support : Set Y) := fun h => (hJ h).2 hy
    refine isInvertibleAt_blowup_comp Y Y₁ W ρ ρ' J K a hρ hρ' hKb y (isInvertibleAt_of_not_mem_support J y hyJ) (fun w hwy => hinv w ?_)
    have : IsIso (ρ.stalkMap w) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ResolvesByBlowupOfLocalResolution.isIso_stalkMap_off_center hρ w (by rw [hwy]; exact hyJ)
    rw [(isSncAt_iff_of_isIso_stalkMap Y₁ Y ρ w this).1 E (Fin c) dd, hwy]
    exact (hV y hy).1
  · have hw' : ρ'.base w ∈ (E.comap ρ).support := by
      show ρ'.base w ∈ ((E.comap ρ).support : Set Y₁)
      rw [Scheme.IdealSheafData.support_comap]
      show ρ.base (ρ'.base w) ∈ (E.support : Set Y)
      rw [← Scheme.Hom.comp_apply]
      exact hw
    have e3 : comapFamily dd (ρ' ≫ ρ) = comapFamily (comapFamily dd ρ) ρ' := funext fun j => Scheme.IdealSheafData.comap_comp _ _ _
    rw [e3, Scheme.IdealSheafData.comap_comp]
    exact hgw w hw'

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
