import Desingularization.FunctorialResolution.LaurentDescent.RegularityDescent
import Desingularization.FunctorialResolution.ChainConstruction.RegularChartConditions
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.BlowupChartTransport

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution.FormalTubes

noncomputable section

variable {S S' : Type u} [CommRing S] [CommRing S']

theorem nregOver_of_dvd {J : Ideal S} {t t' : S} (h : NormalizedBlowupRegularOver J t) (hd : t' ∣ t) : NormalizedBlowupRegularOver J t' := by
  intro j hj Qp hQ
  obtain ⟨a, rfl⟩ := hd
  exact h j hj Qp (by rw [map_mul]; exact Qp.asIdeal.mul_mem_right _ hQ)

def awayRingEquiv (Θ : S ≃+* S') (j : S) : Localization.Away j ≃+* Localization.Away (Θ j) :=
  IsLocalization.ringEquivOfRingEquiv (Localization.Away j) (Localization.Away (Θ j)) Θ
    (show (Submonoid.powers j).map Θ.toMonoidHom = Submonoid.powers (Θ j) from Submonoid.map_powers _ _)

theorem awayRingEquiv_algebraMap (Θ : S ≃+* S') (j s : S) :
    awayRingEquiv Θ j (algebraMap S _ s) = algebraMap S' (Localization.Away (Θ j)) (Θ s) := by
  unfold awayRingEquiv
  exact IsLocalization.ringEquivOfRingEquiv_eq (S := Localization.Away j) (Q := Localization.Away (Θ j)) _ s

theorem awayRingEquiv_symm_algebraMap (Θ : S ≃+* S') (j : S) (s' : S') :
    (awayRingEquiv Θ j).symm (algebraMap S' (Localization.Away (Θ j)) s') = algebraMap S _ (Θ.symm s') := by
  rw [RingEquiv.symm_apply_eq, awayRingEquiv_algebraMap, RingEquiv.apply_symm_apply]

theorem awayRingEquiv_invSelf (Θ : S ≃+* S') (j : S) :
    awayRingEquiv Θ j (IsLocalization.Away.invSelf j) = IsLocalization.Away.invSelf (Θ j) := by
  have h1 := congrArg (awayRingEquiv Θ j) (IsLocalization.Away.mul_invSelf (S := Localization.Away j) j)
  rw [map_mul, awayRingEquiv_algebraMap, map_one] at h1
  have h2 := IsLocalization.Away.mul_invSelf (S := Localization.Away (Θ j)) (Θ j)
  linear_combination IsLocalization.Away.invSelf (Θ j) * h1 - awayRingEquiv Θ j (IsLocalization.Away.invSelf j) * h2

theorem awayRingEquiv_symm_invSelf (Θ : S ≃+* S') (j : S) :
    (awayRingEquiv Θ j).symm (IsLocalization.Away.invSelf (Θ j)) = IsLocalization.Away.invSelf j := by
  rw [RingEquiv.symm_apply_eq, awayRingEquiv_invSelf]

theorem blowupChart_map_mem (Θ : S ≃+* S') (J : Ideal S) (j : S) (x : Localization.Away j) (hx : x ∈ blowupChart J j) :
    awayRingEquiv Θ j x ∈ blowupChart (J.map Θ) (Θ j) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [map_mul, awayRingEquiv_algebraMap, awayRingEquiv_invSelf]
    exact Algebra.subset_adjoin ⟨Θ a, Ideal.mem_map_of_mem _ ha, rfl⟩
  | algebraMap r => rw [awayRingEquiv_algebraMap]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem blowupChart_map_symm_mem (Θ : S ≃+* S') (J : Ideal S) (j : S) (x : Localization.Away (Θ j))
    (hx : x ∈ blowupChart (J.map Θ) (Θ j)) : (awayRingEquiv Θ j).symm x ∈ blowupChart J j := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a', ha', rfl⟩ := hx
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_of_equiv Θ a').1 ha'
    rw [map_mul, awayRingEquiv_symm_algebraMap, awayRingEquiv_symm_invSelf, RingEquiv.symm_apply_apply]
    exact Algebra.subset_adjoin ⟨a, ha, rfl⟩
  | algebraMap r => rw [awayRingEquiv_symm_algebraMap]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem normalizedChart_map_mem (Θ : S ≃+* S') (J : Ideal S) (j : S) (x : Localization.Away j) (hx : x ∈ normalizedBlowupChart J j) :
    awayRingEquiv Θ j x ∈ normalizedBlowupChart (J.map Θ) (Θ j) := by
  let φ : blowupChart J j →+* blowupChart (J.map Θ) (Θ j) :=
    ((awayRingEquiv Θ j : Localization.Away j →+* Localization.Away (Θ j)).comp (blowupChart J j).val.toRingHom).codRestrict
      (blowupChart (J.map Θ) (Θ j)) (fun x => blowupChart_map_mem Θ J j x.1 x.2)
  exact IsIntegral.map_of_comp_eq φ (awayRingEquiv Θ j : Localization.Away j →+* Localization.Away (Θ j)) (by ext; rfl)
    (hx : IsIntegral _ x)

theorem normalizedChart_map_symm_mem (Θ : S ≃+* S') (J : Ideal S) (j : S) (x : Localization.Away (Θ j))
    (hx : x ∈ normalizedBlowupChart (J.map Θ) (Θ j)) : (awayRingEquiv Θ j).symm x ∈ normalizedBlowupChart J j := by
  let φ : blowupChart (J.map Θ) (Θ j) →+* blowupChart J j :=
    (((awayRingEquiv Θ j).symm : Localization.Away (Θ j) →+* Localization.Away j).comp
      (blowupChart (J.map Θ) (Θ j)).val.toRingHom).codRestrict (blowupChart J j) (fun x => blowupChart_map_symm_mem Θ J j x.1 x.2)
  exact IsIntegral.map_of_comp_eq φ ((awayRingEquiv Θ j).symm : Localization.Away (Θ j) →+* Localization.Away j) (by ext; rfl)
    (hx : IsIntegral _ x)

def chartRingEquiv (Θ : S ≃+* S') (J : Ideal S) (j : S) : normalizedBlowupChart J j ≃+* normalizedBlowupChart (J.map Θ) (Θ j) where
  toFun x := ⟨awayRingEquiv Θ j x, normalizedChart_map_mem Θ J j x x.2⟩
  invFun z := ⟨(awayRingEquiv Θ j).symm z, normalizedChart_map_symm_mem Θ J j z z.2⟩
  left_inv _ := Subtype.ext ((awayRingEquiv Θ j).symm_apply_apply _)
  right_inv _ := Subtype.ext ((awayRingEquiv Θ j).apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem chartRingEquiv_algebraMap (Θ : S ≃+* S') (J : Ideal S) (j t : S) :
    chartRingEquiv Θ J j (algebraMap S (normalizedBlowupChart J j) t) = algebraMap S' (normalizedBlowupChart (J.map Θ) (Θ j)) (Θ t) :=
  Subtype.ext (awayRingEquiv_algebraMap Θ j t)

theorem nregOver_map_ringEquiv (Θ : S ≃+* S') {J : Ideal S} {t : S} (h : NormalizedBlowupRegularOver J t) : NormalizedBlowupRegularOver (J.map Θ) (Θ t) := by
  intro j' hj' Qp hQ
  obtain ⟨j, hj, rfl⟩ := (Ideal.mem_map_of_equiv Θ j').1 hj'
  let e := chartRingEquiv Θ J j
  have hP : algebraMap S (normalizedBlowupChart J j) t ∈ Qp.asIdeal.comap e := by
    rw [Ideal.mem_comap]; show chartRingEquiv Θ J j _ ∈ _; rw [chartRingEquiv_algebraMap]; exact hQ
  have := h j hj ⟨Qp.asIdeal.comap e, inferInstance⟩ hP
  exact IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime (Qp.asIdeal.comap e))
    (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (Qp.asIdeal.comap e)) (Localization.AtPrime Qp.asIdeal) e
      (e.map_primeCompl_comap_eq Qp.asIdeal))

end

end Desingularization.FunctorialResolution.BlowupChartTransport
