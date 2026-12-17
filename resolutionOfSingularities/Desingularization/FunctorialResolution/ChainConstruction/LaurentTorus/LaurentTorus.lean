import Desingularization.FunctorialResolution.ChainConstruction.LaurentExtensionCharts
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution

noncomputable section

namespace LaurentTorus

open AddMonoidAlgebra Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts

def finsuppToProd : (Fin 2 →₀ ℤ) →+ ℤ × ℤ where
  toFun ν := (ν 0, ν 1)
  map_zero' := by simp
  map_add' _ _ := by simp

lemma finsuppToProd_injective : Function.Injective finsuppToProd := by
  intro ν ν' h
  have h0 : ν 0 = ν' 0 := congrArg Prod.fst h
  have h1 : ν 1 = ν' 1 := congrArg Prod.snd h
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma finsuppToProd_single_add_single (p : ℤ × ℤ) : finsuppToProd (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) = p := by
  show (((Finsupp.single (0 : Fin 2) p.1 + Finsupp.single 1 p.2 : Fin 2 →₀ ℤ)) 0,
    ((Finsupp.single (0 : Fin 2) p.1 + Finsupp.single 1 p.2 : Fin 2 →₀ ℤ)) 1) = p
  simp

variable {R R₀ : Type u} [CommRing R] [CommRing R₀]

def unitMonomial (U₁ U₂ : Rˣ) : Multiplicative (Fin 2 →₀ ℤ) →* Rˣ where
  toFun ν := U₁ ^ (finsuppToProd (Multiplicative.toAdd ν)).1 * U₂ ^ (finsuppToProd (Multiplicative.toAdd ν)).2
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, map_add, Prod.fst_add, Prod.snd_add, zpow_add]
    exact mul_mul_mul_comm _ _ _ _

theorem exists_laurent_equiv {γ : R →+* AddMonoidAlgebra R (ℤ × ℤ)} (hγ : IsTorusCoaction γ) (U₁ U₂ : Rˣ)
    (hU₁ : γ U₁ = single (1, 0) (U₁ : R)) (hU₂ : γ U₂ = single (0, 1) (U₂ : R)) (ρ : R₀ →+* R)
    (hρinj : Function.Injective ρ) (hρ : ∀ z, γ z = single 0 z ↔ z ∈ Set.range ρ)
    (I : Ideal R) (hI : I.map γ ≤ I.map (algebraMap R (AddMonoidAlgebra R (ℤ × ℤ)))) (g : R₀) :
    ∃ Θ : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) ≃+* AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g) (Fin 2 →₀ ℤ),
      ∀ (y : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g) (z : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)),
        (z : Localization.Away (ρ g)) = Localization.awayMap ρ g (y : Localization.Away g) →
          Θ z = single 0 y := by
  classical
  have hρ0 : γ (ρ g) = single 0 (ρ g) := coaction_map_eq_single_zero hρ g
  have hIeq : Ideal.map ρ (Ideal.comap ρ I) = I :=
    map_comap_eq_of_homogeneous hγ U₁ U₂ hU₁ hU₂ ρ (fun z hz => (hρ z).1 hz) I hI
  have hγ' : IsTorusCoaction (coactionAway (ρ g) hρ0) := hγ.away (ρ g) hρ0
  
  have hunit : ∀ ν : ℤ × ℤ, coactionAway (ρ g) hρ0
      (algebraMap R (Localization.Away (ρ g)) ↑(U₁ ^ ν.1 * U₂ ^ ν.2)) =
        single ν (algebraMap R (Localization.Away (ρ g)) ↑(U₁ ^ ν.1 * U₂ ^ ν.2)) := by
    intro ν
    rw [coactionAway_algebraMap, coaction_units_zpow_homogeneous U₁ U₂ hU₁ hU₂ ν,
      AddMonoidAlgebra.mapRingHom_single]
  let f₀ : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g →+*
      _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) :=
    ((Localization.awayMap ρ g).comp
      (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g).val.toRingHom).codRestrict _
      (fun y => awayMap_mem_normalizedBlowupChartSubalgebra ρ I g y.1 y.2)
  let uN : Multiplicative (Fin 2 →₀ ℤ) →*
      _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) :=
    (Units.coeHom _).comp ((Units.map (algebraMap R
      (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g))).toMonoidHom).comp
        (unitMonomial U₁ U₂))
  let Ψ := AddMonoidAlgebra.liftNCRingHom f₀ uN (fun _ _ => Commute.all _ _)
  have hΨs : ∀ (μ : Fin 2 →₀ ℤ) a, ((Ψ (single μ a) :
      _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) : Localization.Away (ρ g)) =
        Localization.awayMap ρ g a * algebraMap R (Localization.Away (ρ g)) ↑(U₁ ^ μ 0 * U₂ ^ μ 1) := by
    intro μ a
    simp only [Ψ, AddMonoidAlgebra.liftNCRingHom_single]
    rfl
  have hγs : ∀ (μ : Fin 2 →₀ ℤ) a, coactionAway (ρ g) hρ0 ((Ψ (single μ a) :
      _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) : Localization.Away (ρ g)) =
        single (finsuppToProd μ) ((Ψ (single μ a) :
          _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) : Localization.Away (ρ g)) := by
    intro μ a
    have hu := hunit (μ 0, μ 1)
    dsimp only at hu
    rw [hΨs, map_mul, coactionAway_awayMap hρ g, hu, single_mul_single, zero_add]
    rfl
  have hinjΨ : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro F hF
    have hsum : coactionAway (ρ g) hρ0 ((Ψ F :
        _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) : Localization.Away (ρ g)) =
        ∑ μ ∈ F.coeff.support, single (finsuppToProd μ) ((Ψ (single μ (F.coeff μ)) :
          _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) : Localization.Away (ρ g)) := by
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single F]
      rw [Finsupp.sum, map_sum, AddSubmonoidClass.coe_finsetSum, map_sum]
      exact Finset.sum_congr rfl (fun μ _ => hγs μ _)
    rw [hF, ZeroMemClass.coe_zero, map_zero] at hsum
    apply AddMonoidAlgebra.coeff_injective
    refine Finsupp.ext (fun μ₀ => ?_)
    have hc := congrArg (fun x => x.coeff (finsuppToProd μ₀)) hsum
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      finsuppToProd_injective.eq_iff, Finset.sum_ite_eq'] at hc
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs at hc with hμ
    · rw [hΨs] at hc
      have hu : IsUnit (algebraMap R (Localization.Away (ρ g)) ↑(U₁ ^ μ₀ 0 * U₂ ^ μ₀ 1)) :=
        (Units.isUnit _).map _
      have h0 : Localization.awayMap ρ g ↑(F.coeff μ₀) = 0 := (hu.mul_left_eq_zero).1 hc.symm
      exact Subtype.ext (awayMap_injective hρinj g (by rw [h0, ZeroMemClass.coe_zero, map_zero]))
    · exact Finsupp.notMem_support_iff.1 hμ
  have hsurjΨ : Function.Surjective Ψ := by
    intro z
    have hcoeff : ∀ ν, ((coactionAway (ρ g) hρ0) (z : Localization.Away (ρ g))).coeff ν ∈
        normalizedBlowupChartSubalgebra I (ρ g) :=
      fun ν => coeff_coactionAway_mem_normalizedBlowupChartSubalgebra I hI (ρ g) hρ0 z.2 ν
    have key : ∀ ν : ℤ × ℤ, ∃ y : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart
        (Ideal.comap ρ I) g,
        Localization.awayMap ρ g ↑y = ((coactionAway (ρ g) hρ0) (z : Localization.Away (ρ g))).coeff ν *
          algebraMap R (Localization.Away (ρ g)) ↑(U₁ ^ (-ν).1 * U₂ ^ (-ν).2) := by
      intro ν
      have hw : coactionAway (ρ g) hρ0
          (((coactionAway (ρ g) hρ0) (z : Localization.Away (ρ g))).coeff ν *
            algebraMap R (Localization.Away (ρ g)) ↑(U₁ ^ (-ν).1 * U₂ ^ (-ν).2)) =
          single 0 (((coactionAway (ρ g) hρ0) (z : Localization.Away (ρ g))).coeff ν *
            algebraMap R (Localization.Away (ρ g)) ↑(U₁ ^ (-ν).1 * U₂ ^ (-ν).2)) := by
        rw [map_mul, hγ'.apply_coeff, hunit (-ν), single_mul_single, add_neg_cancel]
      obtain ⟨y, hy⟩ := exists_awayMap_eq_of_degree_zero hρ g hγ _ hw
      refine ⟨⟨y, mem_normalizedBlowupChartSubalgebra_of_awayMap hρ g hρinj hγ I hIeq y ?_⟩, hy⟩
      rw [hy]
      exact Subalgebra.mul_mem _ (hcoeff ν) (Subalgebra.algebraMap_mem _ _)
    choose Y hY using key
    refine ⟨∑ ν ∈ ((coactionAway (ρ g) hρ0) (z : Localization.Away (ρ g))).coeff.support,
      single (Finsupp.single 0 ν.1 + Finsupp.single 1 ν.2) (Y ν), ?_⟩
    apply Subtype.ext
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    conv_rhs => rw [hγ'.sum_coeff_eq (z : Localization.Away (ρ g))]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl (fun ν _ => ?_)
    rw [hΨs, hY]
    have h0 : (Finsupp.single 0 ν.1 + Finsupp.single 1 ν.2 : Fin 2 →₀ ℤ) 0 = ν.1 := by simp
    have h1 : (Finsupp.single 0 ν.1 + Finsupp.single 1 ν.2 : Fin 2 →₀ ℤ) 1 = ν.2 := by simp
    have hone : U₁ ^ (-ν).1 * U₂ ^ (-ν).2 * (U₁ ^ ν.1 * U₂ ^ ν.2) = 1 := by
      rw [Prod.fst_neg, Prod.snd_neg, zpow_neg, zpow_neg, mul_mul_mul_comm, inv_mul_cancel,
        inv_mul_cancel, one_mul]
    rw [h0, h1, mul_assoc, ← map_mul, ← Units.val_mul, hone, Units.val_one, map_one, mul_one]
  refine ⟨(RingEquiv.ofBijective Ψ ⟨hinjΨ, hsurjΨ⟩).symm, fun y z hyz => ?_⟩
  rw [RingEquiv.symm_apply_eq]
  apply Subtype.ext
  show (z : Localization.Away (ρ g)) = ((Ψ (single 0 y) :
    _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) : Localization.Away (ρ g))
  rw [hΨs, hyz]
  simp

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma span_map_coaction_le_of_invariant (γ : R →+* AddMonoidAlgebra R (ℤ × ℤ)) (x : R) (hx : γ x = single 0 x) :
    (Ideal.span {x}).map γ ≤ (Ideal.span {x}).map (algebraMap R (AddMonoidAlgebra R (ℤ × ℤ))) := by
  have hx' : algebraMap R (AddMonoidAlgebra R (ℤ × ℤ)) x = single 0 x := by
    rw [AddMonoidAlgebra.coe_algebraMap]; rfl
  rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, hx, hx']

lemma add_map_coaction_le (γ : R →+* AddMonoidAlgebra R (ℤ × ℤ)) {J₁ J₂ : Ideal R}
    (h₁ : J₁.map γ ≤ J₁.map (algebraMap R (AddMonoidAlgebra R (ℤ × ℤ))))
    (h₂ : J₂.map γ ≤ J₂.map (algebraMap R (AddMonoidAlgebra R (ℤ × ℤ)))) :
    (J₁ + J₂).map γ ≤ (J₁ + J₂).map (algebraMap R (AddMonoidAlgebra R (ℤ × ℤ))) := by
  rw [Submodule.add_eq_sup, Ideal.map_sup, Ideal.map_sup]
  exact sup_le_sup h₁ h₂

lemma mul_map_coaction_le (γ : R →+* AddMonoidAlgebra R (ℤ × ℤ)) {J₁ J₂ : Ideal R}
    (h₁ : J₁.map γ ≤ J₁.map (algebraMap R (AddMonoidAlgebra R (ℤ × ℤ))))
    (h₂ : J₂.map γ ≤ J₂.map (algebraMap R (AddMonoidAlgebra R (ℤ × ℤ)))) :
    (J₁ * J₂).map γ ≤ (J₁ * J₂).map (algebraMap R (AddMonoidAlgebra R (ℤ × ℤ))) := by
  rw [Ideal.map_mul, Ideal.map_mul]
  exact Ideal.mul_mono h₁ h₂

lemma weightedFittingIdeal_map_coaction_le (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A] (Q : BigradedData A K) (hFG : Q.bigradedAlgebra.FG)
    {c c' : A} (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1))
    (s : Finset ℕ) (e : ℕ → K) (he : ∀ D ∈ s, e D ∈ Q.piece 0) :
    (weightedFittingIdeal k Q hc hc' s e).map (chartCoaction Q hc hc') ≤
      (weightedFittingIdeal k Q hc hc' s e).map (algebraMap _ (AddMonoidAlgebra (Q.Chart hc hc') (ℤ × ℤ))) := by
  unfold weightedFittingIdeal
  refine Finset.sum_induction _
    (fun J : Ideal (Q.Chart hc hc') => J.map (chartCoaction Q hc hc') ≤
      J.map (algebraMap _ (AddMonoidAlgebra (Q.Chart hc hc') (ℤ × ℤ))))
    (fun J₁ J₂ h₁ h₂ => add_map_coaction_le _ h₁ h₂) (by simp) ?_
  intro D hD
  refine mul_map_coaction_le _ ?_ (map_chartCoaction_exceptional_mul_fitting_le Q hc hc' k hFG D)
  refine span_map_coaction_le_of_invariant _ _ ?_
  have h0 : e D ∈ Q.piece ((0 : ℕ), (0 : ℕ)) := he D hD
  have key := chartCoaction_degreeZero_element Q hc hc' h0
  simp only [pow_zero, mul_one] at key
  unfold degreeZeroElement
  rw [dif_pos (he D hD)]
  exact key

end LaurentTorus

open LaurentTorus Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts in
theorem chart_is_laurent_extension : ChartIsLaurentExtension.{u} := by
  unfold ChartIsLaurentExtension
  intro k _ A K _ _ _ _ _ _ 𝔠 IS Q hFG s e he c c' hc hc' ρ hemb g
  obtain ⟨hinj, -, hrange⟩ := hemb
  have hU₁ := isUnit_firstGenerator Q hc hc'
  have hU₂ := isUnit_secondGenerator Q hc hc'
  exact exists_laurent_equiv (chartCoaction_isTorusCoaction Q hc hc') hU₁.unit hU₂.unit
    (by rw [IsUnit.unit_spec]; exact chartCoaction_firstGenerator Q hc hc')
    (by rw [IsUnit.unit_spec]; exact chartCoaction_secondGenerator Q hc hc')
    ρ hinj (chartCoaction_eq_single_zero_iff Q hc hc' ρ hrange)
    _ (weightedFittingIdeal_map_coaction_le k Q hFG hc hc' s e he) g

end

end Desingularization.FunctorialResolution.ChainConstruction
