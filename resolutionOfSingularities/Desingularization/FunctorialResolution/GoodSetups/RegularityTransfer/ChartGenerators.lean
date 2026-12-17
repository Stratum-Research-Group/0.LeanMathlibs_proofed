import Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.LocalEmbeddings
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
namespace Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.ChartGenerators
universe u

section

variable {A : Type u} [CommRing A] [IsDomain A]

noncomputable abbrev _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartSubalgebra (𝔟 : Ideal A) (f : A) :
    Subalgebra A (Localization.Away (algebraMap A (FractionRing A) f)) :=
  Algebra.adjoin A {x | ∃ g ∈ 𝔟, x = algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) g *
    IsLocalization.Away.invSelf (algebraMap A (FractionRing A) f)}

noncomputable def _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv (f : A) (hf : algebraMap A (FractionRing A) f ≠ 0) :
    Localization.Away (algebraMap A (FractionRing A) f) ≃ₐ[A] FractionRing A :=
  ((IsLocalization.atUnit (FractionRing A) (Localization.Away (algebraMap A (FractionRing A) f))
    (algebraMap A (FractionRing A) f) (isUnit_iff_ne_zero.mpr hf)).symm).restrictScalars A

variable (𝔟 : Ideal A) (f : A) (hf : algebraMap A (FractionRing A) f ≠ 0)

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv_algebraMap_fractionRing (z : FractionRing A) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv f hf (algebraMap (FractionRing A) (Localization.Away (algebraMap A (FractionRing A) f)) z) = z :=
  (IsLocalization.atUnit (FractionRing A) (Localization.Away (algebraMap A (FractionRing A) f))
    (algebraMap A (FractionRing A) f) (isUnit_iff_ne_zero.mpr hf)).symm.commutes z

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv_algebraMap (g : A) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv f hf (algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) g) = algebraMap A _ g :=
  (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv f hf).commutes g

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv_invSelf : _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv f hf (IsLocalization.Away.invSelf (algebraMap A (FractionRing A) f)) =
    (algebraMap A (FractionRing A) f)⁻¹ := by
  have h := congrArg (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv f hf) (IsLocalization.Away.mul_invSelf
    (S := Localization.Away (algebraMap A (FractionRing A) f)) (algebraMap A (FractionRing A) f))
  rw [map_mul, map_one, _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv_algebraMap_fractionRing] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

noncomputable def _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 f →ₐ[A] FractionRing A :=
  (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv f hf).toAlgHom.comp (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 f).val

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding_apply (y : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 f) : _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔟 f hf y = _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv f hf y.1 := rfl

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding_injective : Function.Injective (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔟 f hf) :=
  (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv f hf).injective.comp Subtype.val_injective

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.exists_chartEmbedding_mul_eq {g : A} (hg : g ∈ 𝔟) :
    ∃ c, _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔟 f hf c * algebraMap A (FractionRing A) f = algebraMap A (FractionRing A) g := by
  have hmem : algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) g *
      IsLocalization.Away.invSelf (algebraMap A (FractionRing A) f) ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 f := by
    rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
    exact (isIntegral_algebraMap : IsIntegral _ (algebraMap (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartSubalgebra 𝔟 f)
      (Localization.Away (algebraMap A (FractionRing A) f)) ⟨_, Algebra.subset_adjoin ⟨g, hg, rfl⟩⟩))
  refine ⟨⟨_, hmem⟩, ?_⟩
  rw [_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding_apply, map_mul, _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv_algebraMap, _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv_invSelf, mul_assoc, inv_mul_cancel₀ hf, mul_one]

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.range_chartEmbedding_le (T : Subalgebra A (FractionRing A)) (hT : _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.IsIntegrallyClosedSubalgebra T)
    (hgen : ∀ g ∈ 𝔟, algebraMap A (FractionRing A) g * (algebraMap A (FractionRing A) f)⁻¹ ∈ T) :
    (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔟 f hf).range ≤ T := by
  intro x hx
  obtain ⟨y, rfl⟩ := (AlgHom.mem_range _).mp hx
  have hy : IsIntegral (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartSubalgebra 𝔟 f) (y : Localization.Away (algebraMap A (FractionRing A) f)) := y.2
  have hle : _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartSubalgebra 𝔟 f ≤ T.comap (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv f hf).toAlgHom := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨g, hg, rfl⟩
    show _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv f hf _ ∈ T
    rw [map_mul, _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv_algebraMap, _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv_invSelf]
    exact hgen g hg
  let φ : _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartSubalgebra 𝔟 f →ₐ[A] T :=
    ((_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv f hf).toAlgHom.comp (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartSubalgebra 𝔟 f).val).codRestrict T fun t => hle t.2
  show _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv f hf y.1 ∈ T
  exact hT _ (hy.map_of_comp_eq (φ : _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartSubalgebra 𝔟 f →+* T)
    (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv f hf : Localization.Away (algebraMap A (FractionRing A) f) →+* FractionRing A)
    (RingHom.ext fun _ => rfl))

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.isIntegrallyClosed_range_chartEmbedding : _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.IsIntegrallyClosedSubalgebra (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔟 f hf).range := by
  intro x hx
  let e₁ := AlgEquiv.ofInjective (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔟 f hf) (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding_injective 𝔟 f hf)
  let ι2 : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 f →+*
      integralClosure (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartSubalgebra 𝔟 f) (Localization.Away (algebraMap A (FractionRing A) f)) :=
    { toFun := fun c => ⟨c.1, c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hx' : IsIntegral (integralClosure (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartSubalgebra 𝔟 f) (Localization.Away (algebraMap A (FractionRing A) f)))
      ((_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv f hf).symm x) := by
    refine hx.map_of_comp_eq (ι2.comp (e₁.symm : (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔟 f hf).range →+* _))
      ((_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv f hf).symm : FractionRing A →+* Localization.Away (algebraMap A (FractionRing A) f))
      (RingHom.ext fun z => ?_)
    have hw : _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔟 f hf (e₁.symm z) = z.1 := by
      rw [← AlgEquiv.ofInjective_apply _ (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding_injective 𝔟 f hf)]
      exact congrArg Subtype.val (e₁.apply_symm_apply z)
    show (e₁.symm z).1 = (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv f hf).symm z.1
    rw [← hw, _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding_apply, AlgEquiv.symm_apply_apply]
  have hmem : (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv f hf).symm x ∈ integralClosure
      (integralClosure (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartSubalgebra 𝔟 f) (Localization.Away (algebraMap A (FractionRing A) f)))
      (Localization.Away (algebraMap A (FractionRing A) f)) := hx'
  rw [integralClosure_idem] at hmem
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hmem
  refine (AlgHom.mem_range _).mpr ⟨⟨c.1, c.2⟩, ?_⟩
  rw [_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding_apply]
  show _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv f hf c.1 = x
  rw [show (c.1 : Localization.Away (algebraMap A (FractionRing A) f)) = (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv f hf).symm x from hc]
  exact (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.awayFractionRingEquiv f hf).apply_symm_apply x

end

end Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.ChartGenerators
