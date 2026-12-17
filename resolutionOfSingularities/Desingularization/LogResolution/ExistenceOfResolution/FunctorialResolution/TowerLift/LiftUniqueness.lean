import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerLift.LiftsOfRestrictionIsomorphisms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerLift.LiftUniqueness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerLift.valuationRing_of_perfectCompleteValuation {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    [IsDomain O] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : ValuationRing O := by
  rw [ValuationRing.iff_dvd_total]
  refine ⟨fun a b => ?_⟩
  rcases le_total (Vp.v a) (Vp.v b) with h | h
  · exact Or.inr (Vp.dvd_of_le a b h)
  · exact Or.inl (Vp.dvd_of_le b a h)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerLift.spec_algebraMap_fractionRing_eq_genericPoint (O : Type u) [CommRing O] [IsDomain O] (K : Type u) [Field K] [Algebra O K]
    [IsFractionRing O K] (x : Spec (CommRingCat.of K)) :
    (Spec.map (CommRingCat.ofHom (algebraMap O K))) x = genericPoint (Spec (CommRingCat.of O)) := by
  rw [genericPoint_eq_bot_of_affine]
  refine PrimeSpectrum.ext (R := O) ?_
  change Ideal.comap (algebraMap O K) x.asIdeal = ⊥
  have hx : (x.asIdeal : Ideal K) = ⊥ := @Ideal.eq_bot_of_prime K _ x.asIdeal x.isPrime
  rw [hx, Ideal.comap_bot_of_injective _ (IsFractionRing.injective O K)]

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.tower_lift_unique (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerLiftUnique.{u} p := by
  intro s T hT V B I hin O _ _ _ _ Vp ρ hρ i
  obtain ⟨G, hG, hi⟩ := hT.1 V B I hin
  obtain ⟨-, -, hprop, -, -, hiso, -⟩ := hi i
  have := hprop
  have := hiso
  have : ValuationRing O := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerLift.valuationRing_of_perfectCompleteValuation Vp
  have hgen : ∀ x, ρ ((Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) x) ∈ G := by
    intro x
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerLift.spec_algebraMap_fractionRing_eq_genericPoint]
    have h := hρ
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.GenericPointMapsInto at h
    rw [← hG] at h
    exact h
  obtain ⟨a, ha, haG⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerLift.exists_lift_of_isIso_restrict ((T V B I).p i) G
    (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))) ≫ ρ)
    (fun x => by rw [Scheme.Hom.comp_apply]; exact hgen x)
  have hex : ValuativeCriterion.Existence ((T V B I).p i) := by
    have h : UniversallyClosed ((T V B I).p i) := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  let S : ValuativeCommSq ((T V B I).p i) :=
    { R := O, K := FractionRing O, i₁ := a, i₂ := ρ, commSq := ⟨ha⟩ }
  obtain ⟨l⟩ := (hex S).exists_lift
  refine ⟨l.l, l.fac_right, fun ρ₂ h₂ => ?_⟩
  have hsep : ValuativeCriterion.Uniqueness ((T V B I).p i) := IsSeparated.valuativeCriterion _
  have e : Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))) ≫ ρ₂ = a := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerLift.eq_of_isIso_restrict ((T V B I).p i) G _ _ (fun x => ?_) haG
      (by rw [Category.assoc, h₂, ha])
    rw [← Scheme.Hom.comp_apply, Category.assoc, h₂, Scheme.Hom.comp_apply]
    exact hgen x
  have := hsep S
  have : (⟨ρ₂, e, h₂⟩ : S.commSq.LiftStruct) = l := Subsingleton.elim _ _
  exact congrArg CommSq.LiftStruct.l this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerLift.LiftUniqueness
