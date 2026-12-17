import Desingularization.FunctorialResolution.NormalizedBlowupCharts.ChartSubalgebra
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Desingularization.Blowup Desingularization.FunctorialResolution.AffineCharts

universe u

noncomputable section

namespace Desingularization.FunctorialResolution.NormalizedBlowupCharts

variable {A : Type u} [CommRing A]

variable {f : A} {m : ℕ} (c : Fin m → A) (i : Fin m) (hci : c i = f)

include hci in
theorem isUnit_algebraMap_generator : IsUnit (algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) (c i)) := by
  rw [hci, IsScalarTower.algebraMap_apply A (FractionRing A)
    (Localization.Away (algebraMap A (FractionRing A) f))]
  exact IsLocalization.Away.algebraMap_isUnit _

def awayToFraction : Localization.Away (c i) →+* (Localization.Away (algebraMap A (FractionRing A) f)) :=
  IsLocalization.Away.lift (c i) (isUnit_algebraMap_generator c i hci)

theorem awayToFraction_algebraMap (r : A) : awayToFraction c i hci (algebraMap A _ r) =
    algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) r :=
  IsLocalization.lift_eq _ _

theorem awayToFraction_injective [IsReduced A] [IsNoetherianRing A] : Function.Injective (awayToFraction c i hci) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (c i)) x
  have h1 : algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) a = 0 := by
    rw [← awayToFraction_algebraMap c i hci, ← IsLocalization.mk'_spec (Localization.Away (c i)) a s, map_mul, hx,
      zero_mul]
  rw [IsScalarTower.algebraMap_apply A (FractionRing A)
    (Localization.Away (algebraMap A (FractionRing A) f))] at h1
  obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap A (FractionRing A) f))
      (Localization.Away (algebraMap A (FractionRing A) f)) _).mp h1
  have h2 : f ^ k * a = 0 := IsFractionRing.injective A (FractionRing A) (by
    rw [map_mul, map_pow, map_zero]; exact hk)
  rw [IsLocalization.mk'_eq_zero_iff]
  exact ⟨⟨c i ^ k, pow_mem (Submonoid.mem_powers (c i)) k⟩, by rw [hci]; exact h2⟩

def awayToFractionAlgHom : Localization.Away (c i) →ₐ[A] (Localization.Away (algebraMap A (FractionRing A) f)) :=
  { awayToFraction c i hci with commutes' := awayToFraction_algebraMap c i hci }

theorem awayToFraction_invSelf : awayToFraction c i hci (IsLocalization.Away.invSelf (c i)) =
    IsLocalization.Away.invSelf (algebraMap A (FractionRing A) f) := by
  have h1 : algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) (c i) *
      awayToFraction c i hci (IsLocalization.Away.invSelf (c i)) = 1 := by
    rw [← awayToFraction_algebraMap c i hci, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have e : algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) (c i) =
      algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) f := congrArg _ hci
  rw [e] at h1
  have h2 : algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) f *
      IsLocalization.Away.invSelf (algebraMap A (FractionRing A) f) = 1 := by
    rw [IsScalarTower.algebraMap_apply A (FractionRing A)
      (Localization.Away (algebraMap A (FractionRing A) f))]
    exact IsLocalization.Away.mul_invSelf _
  exact left_inv_eq_right_inv (by rw [mul_comm]; exact h1) h2

def chartRingToFraction : ChartRing c i →+* (Localization.Away (algebraMap A (FractionRing A) f)) :=
  (awayToFraction c i hci).comp (chartRingToLocalization c i)

theorem chartRingToFraction_injective [IsReduced A] [IsNoetherianRing A] : Function.Injective (chartRingToFraction c i hci) :=
  (awayToFraction_injective c i hci).comp (chartRingToLocalization_injective c i)

theorem chartRingToFraction_algebraMap (r : A) : chartRingToFraction c i hci (Desingularization.Blowup.chartRingHom (spanIdeal c) (spanGen c i) r) =
    algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) r := by
  simp only [chartRingToFraction, RingHom.comp_apply, chartRingToLocalization_chartRingHom, awayToFraction_algebraMap]

theorem chartRing_map_eq_chartSubalgebra (𝔞 : Ideal A) (hc : Ideal.span (Set.range c) = 𝔞) :
    (_root_.Desingularization.FunctorialResolution.AffineCharts.chartSubalgebra c i).map (awayToFractionAlgHom c i hci) = _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.chartSubalgebra 𝔞 f := by
  have hφ : ∀ l, awayToFractionAlgHom c i hci (algebraMap A _ (c l) * IsLocalization.Away.invSelf (c i)) =
      algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) (c l) *
        IsLocalization.Away.invSelf (algebraMap A (FractionRing A) f) := by
    intro l
    show awayToFraction c i hci (algebraMap A _ (c l) * IsLocalization.Away.invSelf (c i)) = _
    rw [map_mul, awayToFraction_algebraMap, awayToFraction_invSelf]
  rw [AlgHom.map_adjoin, chartSubalgebra_eq_adjoin 𝔞 f c hc]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨l, rfl⟩, rfl⟩
    exact ⟨l, (hφ l).symm⟩
  · rintro ⟨l, rfl⟩
    exact ⟨_, ⟨l, rfl⟩, hφ l⟩

theorem chartRingToFraction_mem (𝔞 : Ideal A) (hc : Ideal.span (Set.range c) = 𝔞) (x : ChartRing c i) :
    chartRingToFraction c i hci x ∈ _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.chartSubalgebra 𝔞 f := by
  rw [← chartRing_map_eq_chartSubalgebra c i hci 𝔞 hc]
  exact Subalgebra.mem_map.mpr ⟨chartRingToLocalization c i x, chartRingToLocalization_mem c i x, rfl⟩

theorem chartRingToFraction_surjective_onto (𝔞 : Ideal A) (hc : Ideal.span (Set.range c) = 𝔞)
    (y : Localization.Away (algebraMap A (FractionRing A) f)) (hy : y ∈ _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.chartSubalgebra 𝔞 f) :
    ∃ z, chartRingToFraction c i hci z = y := by
  rw [← chartRing_map_eq_chartSubalgebra c i hci 𝔞 hc] at hy
  obtain ⟨w, hw, rfl⟩ := Subalgebra.mem_map.mp hy
  obtain ⟨z, hz⟩ := exists_chartRingToLocalization_eq c i w hw
  exact ⟨z, by rw [← hz]; rfl⟩

def chartRingEquiv [IsReduced A] [IsNoetherianRing A] (𝔞 : Ideal A) (hc : Ideal.span (Set.range c) = 𝔞) :
    ChartRing c i ≃+* _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.chartSubalgebra 𝔞 f :=
  RingEquiv.ofBijective ((chartRingToFraction c i hci).codRestrict (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.chartSubalgebra 𝔞 f) (chartRingToFraction_mem c i hci 𝔞 hc))
    ⟨fun x y h => chartRingToFraction_injective c i hci (congrArg Subtype.val h), fun y => by
      obtain ⟨z, hz⟩ := chartRingToFraction_surjective_onto c i hci 𝔞 hc y.1 y.2
      exact ⟨z, Subtype.ext hz⟩⟩

theorem chartRingEquiv_algebraMap [IsReduced A] [IsNoetherianRing A] (𝔞 : Ideal A)
    (hc : Ideal.span (Set.range c) = 𝔞) (r : A) :
    chartRingEquiv c i hci 𝔞 hc (Desingularization.Blowup.chartRingHom (spanIdeal c) (spanGen c i) r) = algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.chartSubalgebra 𝔞 f) r :=
  Subtype.ext (chartRingToFraction_algebraMap c i hci r)

def blowupChartSectionsEquiv [IsReduced A] [IsNoetherianRing A] (𝔞 : Ideal A) (hc : Ideal.span (Set.range c) = 𝔞) :
    Γ(Desingularization.Blowup.affineBlowup (spanIdeal c), Desingularization.Blowup.affineBlowupChart (spanIdeal c) (spanGen c i) ''ᵁ ⊤) ≃+* _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.chartSubalgebra 𝔞 f :=
  (Desingularization.Blowup.chartSectionsIso (spanIdeal c) (spanGen c i)).commRingCatIsoToRingEquiv.symm.trans (chartRingEquiv c i hci 𝔞 hc)

theorem blowupChartSectionsEquiv_algebraMap [IsReduced A] [IsNoetherianRing A] (𝔞 : Ideal A)
    (hc : Ideal.span (Set.range c) = 𝔞)
    (h : Desingularization.Blowup.affineBlowupChart (spanIdeal c) (spanGen c i) ''ᵁ ⊤ ≤ Desingularization.Blowup.AffineBlowup.toSpec (spanIdeal c) ⁻¹ᵁ ⊤) (r : A) :
    blowupChartSectionsEquiv c i hci 𝔞 hc (((Desingularization.Blowup.AffineBlowup.toSpec (spanIdeal c)).appLE ⊤
      (Desingularization.Blowup.affineBlowupChart (spanIdeal c) (spanGen c i) ''ᵁ ⊤) h).hom
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom r)) = algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.chartSubalgebra 𝔞 f) r := by
  have h1 := congrArg (fun φ => φ.hom r) (Desingularization.Blowup.chartRingHom_comp_chartSectionsIso_hom (spanIdeal c) (spanGen c i))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h1
  rw [← h1]
  show chartRingEquiv c i hci 𝔞 hc ((Desingularization.Blowup.chartSectionsIso (spanIdeal c) (spanGen c i)).inv.hom
    ((Desingularization.Blowup.chartSectionsIso (spanIdeal c) (spanGen c i)).hom.hom (Desingularization.Blowup.chartRingHom (spanIdeal c) (spanGen c i) r))) = _
  rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
  exact chartRingEquiv_algebraMap c i hci 𝔞 hc r

def integralClosureChartEquiv {A : Type u} [CommRing A] (𝔞 : Ideal A) (f : A) :
    integralClosure (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.chartSubalgebra 𝔞 f) (Localization.Away (algebraMap A (FractionRing A) f)) ≃+*
      Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem integralClosureChartEquiv_algebraMap {A : Type u} [CommRing A] (𝔞 : Ideal A) (f : A) (r : A) :
    integralClosureChartEquiv 𝔞 f (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.chartSubalgebra 𝔞 f) _ (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.chartSubalgebra 𝔞 f) r)) =
      algebraMap A (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f) r := rfl

theorem integralClosure_chart_ringEquiv {Bv D : Type u} [CommRing Bv] [CommRing D] (φ : Bv →+* D) [IsReduced A]
    [IsNoetherianRing A]
    (𝔞 : Ideal A) (f : A)
    (e1 : letI := φ.toAlgebra; D ≃ₐ[Bv] integralClosure Bv (FractionRing Bv))
    (Ψ : Bv ≃+* _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.chartSubalgebra 𝔞 f) :
    ∃ Φ : D ≃+* Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f,
      ∀ t : Bv, Φ (φ t) = integralClosureChartEquiv 𝔞 f (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.chartSubalgebra 𝔞 f) _ (Ψ t)) := by
  letI := φ.toAlgebra
  haveI := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.isFractionRing_chartSubalgebra 𝔞 f
  obtain ⟨E, hE⟩ := exists_integralClosure_ringEquiv (S := FractionRing Bv)
    (S' := Localization.Away (algebraMap A (FractionRing A) f)) Ψ
  refine ⟨(e1.toRingEquiv.trans E).trans (integralClosureChartEquiv 𝔞 f), fun t => ?_⟩
  show integralClosureChartEquiv 𝔞 f (E (e1 (algebraMap Bv D t))) = _
  rw [AlgEquiv.commutes, hE]

end Desingularization.FunctorialResolution.NormalizedBlowupCharts
