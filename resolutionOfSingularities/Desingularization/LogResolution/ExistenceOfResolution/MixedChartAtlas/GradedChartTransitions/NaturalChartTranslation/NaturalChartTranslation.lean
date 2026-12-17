import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.BasicOpenPointOver
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.BasicOpenPointOverSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.NaturalLifts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.NaturalChartTranslation
section

universe w w'

section

variable {p : ℕ} [Fact p.Prime] {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]
variable {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C} {N : ℕ} {S₁ : Type w} [CommRing S₁]

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.localizedQuotient (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) : Type w := Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) G.g)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) : S₁ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.localizedQuotient G :=
  (algebraMap _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.localizedQuotient G)).comp (Ideal.Quotient.mk (Ideal.span {G.FFn}))

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.denominatorPoly (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r') :=
  MvPolynomial.map (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r')) G.h₀

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.awayMapBaseChange (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) : Localization.Away G.h₀ →+* Localization.Away (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.denominatorPoly G r') :=
  Localization.awayMap (MvPolynomial.map (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r'))) G.h₀

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.localizedQuotient G →+* Localization.Away (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.denominatorPoly G r') :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.awayMapBaseChange G r').comp (G.modπ.toRingHom.comp (Ideal.Quotient.mk _))

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.torsorCoordRingToAway (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r' →+* Localization.Away (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.denominatorPoly G r') :=
  (algebraMap (MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r')) (Localization.Away (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.denominatorPoly G r'))).comp MvPolynomial.C

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.lambdaVar (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (r' : ℕ) (k : Fin n ⊕ Fin r') : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r' :=
  algebraMap _ _ (MvPolynomial.X k : MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap_apply (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (y : S₁) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap G y = algebraMap _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.localizedQuotient G) (Ideal.Quotient.mk (Ideal.span {G.FFn}) y) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway_apply (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.localizedQuotient G) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway G r' x = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.awayMapBaseChange G r' (G.modπ (Ideal.Quotient.mk _ x)) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway_chartMap_monomial_eq_zero (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap G (G.ι₁ (∏ k, C.coord k ^ C.α k))) = 0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway_apply]
  exact (congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.awayMapBaseChange G r') ((congrArg G.modπ (Ideal.Quotient.eq_zero_iff_mem.mpr
    (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap_apply]; exact Ideal.mem_span_singleton_self _))).trans (map_zero _))).trans (map_zero _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.awayMapBaseChange_algebraMap (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) (z : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.awayMapBaseChange G r' (algebraMap _ _ z) = algebraMap _ _ (MvPolynomial.map (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r')) z) := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.awayMapBaseChange, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.algebraMap_quotientPMonomial_eq_C (r' : ℕ) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C) :
    algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r') x = algebraMap _ _ (MvPolynomial.C x : MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C)) :=
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway_chartMap (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) (s : S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap G (G.ι₁ s)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.torsorCoordRingToAway G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ofChartRing (p := p) (r' := r') C s) := by
  have h : G.modπ (Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap G (G.ι₁ s))) =
      algebraMap _ _ (MvPolynomial.C (Ideal.Quotient.mk _ s : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C)) := G.hmod_s s
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway_apply, h, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.awayMapBaseChange_algebraMap, MvPolynomial.map_C]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway_polydiscVar (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) (i : Fin nB) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap G (G.bv i)) = algebraMap _ _ (MvPolynomial.X i : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r')) := by
  have h : G.modπ (Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap G (G.bv i))) =
      algebraMap _ _ (MvPolynomial.X i : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C)) := G.hmod_b i
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway_apply, h, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.awayMapBaseChange_algebraMap, MvPolynomial.map_X]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.lift_monomial (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) :
    G.tS (∏ k, C.coord k ^ C.α k) = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap G (G.ι₁ (∏ k, C.coord k ^ C.α k)) * ∏ k, G.u k ^ C.α k := by
  simp only [map_prod, map_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← mul_pow]
  by_cases hk : k ∈ C.xs
  · rw [(G.hu k hk).2]; rfl
  · simp [C.α_zero k hk]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMap (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) : S →+* Localization.Away (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.denominatorPoly G r') := (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway G r').comp G.tS

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMap_apply (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) (s : S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMap G r' s = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway G r' (G.tS s) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMap_monomial_eq_zero (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMap G r' (∏ k, C.coord k ^ C.α k) = 0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMap_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.lift_monomial, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway_chartMap_monomial_eq_zero, zero_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMap_p_eq_zero (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMap G r' (p : S) = 0 := by
  have h := G.liftHom_equation
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, map_sub, map_mul, sub_eq_zero] at h
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMap_apply, h, map_mul, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMap_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMap_monomial_eq_zero, zero_mul]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMapModP (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C →+* Localization.Away (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.denominatorPoly G r') :=
  Ideal.Quotient.lift _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMap G r') (by
    have hle : Ideal.span {(p : S), ∏ i, C.coord i ^ C.α i} ≤ RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMap G r') := by
      rw [Ideal.span_le]
      intro x hx
      rcases hx with rfl | hx
      · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMap_p_eq_zero G r'
      · rw [Set.mem_singleton_iff] at hx; subst hx; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMap_monomial_eq_zero G r'
    exact fun a ha => hle ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMapModP_mk (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) (s : S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMapModP G r' (Ideal.Quotient.mk _ s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMap G r' s :=
  Ideal.Quotient.lift_mk _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.isUnit_reductionToAway_unit (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) {i : Fin n} (hi : i ∈ C.xs) : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway G r' (G.u i)) :=
  (G.hu i hi).1.map _

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.variableImage (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) : Fin n ⊕ Fin r' → Localization.Away (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.denominatorPoly G r')
  | Sum.inl i => if i ∈ C.xs then _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.torsorCoordRingToAway G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.lambdaVar (p := p) C r' (Sum.inl i)) * Ring.inverse (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway G r' (G.u i))
      else _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.torsorCoordRingToAway G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.lambdaVar (p := p) C r' (Sum.inl i))
  | Sum.inr e => _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.torsorCoordRingToAway G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.lambdaVar (p := p) C r' (Sum.inr e))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.isUnit_lambdaVar_inl (r' : ℕ) {i : Fin n} (hi : i ∈ C.xs) : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.lambdaVar (p := p) C r' (Sum.inl i)) :=
  isUnit_of_dvd_unit (map_dvd (algebraMap _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r'))
    ((Finset.dvd_prod_of_mem (fun k => (MvPolynomial.X (Sum.inl k) : MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C))) hi).mul_right
      (∏ e : Fin r', MvPolynomial.X (Sum.inr e))))
    (IsLocalization.Away.algebraMap_isUnit _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.isUnit_lambdaVar_inr (r' : ℕ) (e : Fin r') : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.lambdaVar (p := p) C r' (Sum.inr e)) :=
  isUnit_of_dvd_unit (map_dvd (algebraMap _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r'))
    ((Finset.dvd_prod_of_mem (fun k => (MvPolynomial.X (Sum.inr k) : MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C)))
      (Finset.mem_univ e)).mul_left (∏ i ∈ C.xs, MvPolynomial.X (Sum.inl i))))
    (IsLocalization.Away.algebraMap_isUnit _)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.polynomialPart (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) :
    MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C) →+* Localization.Away (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.denominatorPoly G r') :=
  MvPolynomial.eval₂Hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMapModP G r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.variableImage G r')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.isUnit_eval_prod_X_logCoords (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) :
    IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.polynomialPart G r' ((∏ i ∈ C.xs, MvPolynomial.X (Sum.inl i)) * ∏ e : Fin r', MvPolynomial.X (Sum.inr e))) := by
  rw [map_mul, map_prod, map_prod]
  refine IsUnit.mul (IsUnit.prod_iff.mpr fun i hi => ?_) (IsUnit.prod_iff.mpr fun e _ => ?_)
  · rw [MvPolynomial.eval₂Hom_X', _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.variableImage, if_pos hi]
    exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.isUnit_lambdaVar_inl r' hi).map _).mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.isUnit_reductionToAway_unit G r' hi).ringInverse
  · rw [MvPolynomial.eval₂Hom_X', _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.variableImage]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.isUnit_lambdaVar_inr r' e).map _

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r' →+* Localization.Away (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.denominatorPoly G r') :=
  IsLocalization.Away.lift _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.isUnit_eval_prod_X_logCoords G r')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap_ofChartRing (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) (s : S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ofChartRing (p := p) (r' := r') C s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMap G r' s := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap, IsLocalization.Away.lift_eq, MvPolynomial.eval₂Hom_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMapModP_mk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap_lambdaVar (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) (k : Fin n ⊕ Fin r') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.lambdaVar (p := p) C r' k) = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.variableImage G r' k := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap, IsLocalization.Away.lift_eq, MvPolynomial.eval₂Hom_X']

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.toLocalTranslation (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.LocalTorsorMap p C r' nB :=
  ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.denominatorPoly G r', by rw [MvPolynomial.constantCoeff_map, G.h₀0, map_one], _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap G r'⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.isTauOfNaturalChart_toLocalTranslation (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsTorsorMapOfDeformation G (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.toLocalTranslation G r') := by
  refine ⟨rfl, fun D _ ev ev₀ hev => ?_⟩
  have hμ : ∀ y, ev (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.awayMapBaseChange G r' y) = ev₀ y := by
    have : ev.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.awayMapBaseChange G r' : Localization.Away G.h₀ →+* Localization.Away (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.toLocalTranslation G r').h) = ev₀ :=
      IsLocalization.ringHom_ext (Submonoid.powers G.h₀)
        (RingHom.ext fun z => (congrArg ev (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.awayMapBaseChange_algebraMap G r' z)).trans (hev z))
    exact fun y => RingHom.congr_fun this y
  refine ⟨fun s => ?_, fun i hi => ?_⟩
  · show ev (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap G r' _) = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap_ofChartRing, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMap_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway_apply]
    exact hμ _
  · have h2 : ev₀ (G.modπ (Ideal.Quotient.mk _ (G.u i))) = ev (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway G r' (G.u i)) := (hμ _).symm
    have h4 : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.lambdaVar (p := p) C r' (Sum.inl i)) * _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway G r' (G.u i) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.torsorCoordRingToAway G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.lambdaVar (p := p) C r' (Sum.inl i)) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap_lambdaVar, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.variableImage, if_pos hi, mul_assoc, Ring.inverse_mul_cancel _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.isUnit_reductionToAway_unit G r' hi), mul_one]
    have h3 : ev (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.lambdaVar (p := p) C r' (Sum.inl i))) * ev (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway G r' (G.u i)) =
        ev (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.torsorCoordRingToAway G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.lambdaVar (p := p) C r' (Sum.inl i))) := (map_mul ev _ _).symm.trans (congrArg ev h4)
    exact (congrArg (fun t => ev (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.lambdaVar (p := p) C r' (Sum.inl i))) * t) h2).trans h3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.definingEquation_mem_span_p_monomial : C.equation p ∈ Ideal.span {(p : S), ∏ i, C.coord i ^ C.α i} := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation]
  exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert _ _))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.quotientToExpansionRing (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (r' : ℕ) : S ⧸ Ideal.span {C.equation p} →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r' :=
  Ideal.Quotient.lift _ ((algebraMap (MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r')).comp
    (MvPolynomial.C.comp (Ideal.Quotient.mk _))) (by
    have hle : Ideal.span {C.equation p} ≤ RingHom.ker ((algebraMap (MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r')).comp
        (MvPolynomial.C.comp (Ideal.Quotient.mk (Ideal.span {(p : S), ∏ i, C.coord i ^ C.α i})))) := by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply,
        RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.definingEquation_mem_span_p_monomial, map_zero, map_zero]
    exact fun a ha => hle ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.quotientToExpansionRing_mk (r' : ℕ) (s : S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.quotientToExpansionRing (p := p) C r' (Ideal.Quotient.mk _ s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ofChartRing (p := p) (r' := r') C s :=
  Ideal.Quotient.lift_mk _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.evaluation_comp_eq_of_section (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) (ev : Localization.Away (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.denominatorPoly G r') →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r')
    (hev : ∀ x, ev (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.torsorCoordRingToAway G r' x) = x)
    (hb : ∀ b, ev (algebraMap _ _ (MvPolynomial.X b : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r'))) = 0) :
    ∀ x : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.localizedQuotient G, ev (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway G r' x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.quotientToExpansionRing (p := p) C r' (G.e x) := by
  have hs : ∀ s, ev (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap G (G.ι₁ s))) = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.quotientToExpansionRing (p := p) C r' (G.e (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap G (G.ι₁ s))) := fun s => by
    have he : G.e (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap G (G.ι₁ s)) = Ideal.Quotient.mk _ s := G.he_s s
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway_chartMap, hev, he, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.quotientToExpansionRing_mk]
  have hb₁ : ∀ i, ev (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap G (G.bv i))) = 0 := fun i => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway_polydiscVar, hb]
  have hb₂ : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.quotientToExpansionRing (p := p) C r' (G.e (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap G (G.bv i))) = 0 := fun i => by
    have he : G.e (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap G (G.bv i)) = 0 := G.he_b i
    rw [he, map_zero]
  have hker : ∀ f : S₁ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r', (∀ i, f (G.bv i) = 0) →
      Ideal.span (Set.range fun i => G.ι₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N) * G.bv i) ≤ RingHom.ker f := by
    intro f hf
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_mul, hf, mul_zero]
  have hpoly : ((ev.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway G r')).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap G)).comp (MvPolynomial.eval₂Hom G.ι₁ G.bv) =
      (((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.quotientToExpansionRing (p := p) C r').comp G.e).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap G)).comp (MvPolynomial.eval₂Hom G.ι₁ G.bv) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      exact hs s
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      rw [hb₁, hb₂]
  have key : (ev.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway G r')).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap G) = ((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.quotientToExpansionRing (p := p) C r').comp G.e).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap G) := by
    refine RingHom.ext fun z => ?_
    obtain ⟨y, hy⟩ := G.c3 z
    have h1 := hker ((ev.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway G r')).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap G)) (fun i => hb₁ i) hy
    have h2 := hker (((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.quotientToExpansionRing (p := p) C r').comp G.e).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap G)) (fun i => hb₂ i) hy
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h1 h2
    rw [h1, h2]
    exact RingHom.congr_fun hpoly y
  have key2 : ev.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway G r') = (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.quotientToExpansionRing (p := p) C r').comp G.e := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk (Ideal.span {G.FFn}) G.g))
    apply Ideal.Quotient.ringHom_ext
    rw [RingHom.comp_assoc, RingHom.comp_assoc]
    exact key
  exact fun x => RingHom.congr_fun key2 x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.comp_expansionMap_eq_id (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) (ev : Localization.Away (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.denominatorPoly G r') →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r')
    (hev' : ∀ x, ev (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.torsorCoordRingToAway G r' x) = x)
    (hb : ∀ b, ev (algebraMap _ _ (MvPolynomial.X b : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r'))) = 0) :
    ev.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap G r') = RingHom.id _ := by
  have hA := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.evaluation_comp_eq_of_section G r' ev hev' hb
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.torsorLaurentRing_hom_ext C
  · intro s
    show ev (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap G r' _) = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap_ofChartRing, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMap_apply, hA, G.he_t]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.quotientToExpansionRing_mk r' s
  · intro k
    show ev (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.lambdaVar (p := p) C r' k)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.lambdaVar (p := p) C r' k
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap_lambdaVar]
    rcases k with i | e
    · by_cases hi : i ∈ C.xs
      · have h1 : ev (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway G r' (G.u i)) = 1 := by rw [hA, G.he_u i hi, map_one]
        have h2 : ev (Ring.inverse (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway G r' (G.u i))) = 1 := by
          have := congrArg ev (Ring.inverse_mul_cancel _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.isUnit_reductionToAway_unit G r' hi))
          rwa [map_mul, h1, mul_one, map_one] at this
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.variableImage, if_pos hi, map_mul, h2, mul_one, hev']
      · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.variableImage, if_neg hi, hev']
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.variableImage, hev']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.identityOnZeroSection_toLocalTranslation (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsIdOnZeroSection (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.toLocalTranslation G r') := by
  intro ev hev hb
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.comp_expansionMap_eq_id G r' ev (fun x => RingHom.congr_fun hev x) hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.monomial_dvd_baseMonomialPow (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C) (hN : 1 ≤ N) : (∏ k, C.coord k ^ C.α k) ∣ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N := by
  have h : (∏ i, CB.coord i ^ (N * CB.α i)) = (∏ i, CB.coord i ^ CB.α i) ^ N := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm]
  show _ ∣ B.L.Φ (∏ i, CB.coord i ^ (N * CB.α i))
  rw [h, map_pow, B.L.hπ]
  exact dvd_pow (dvd_mul_right _ _) (by omega)

set_option synthInstance.maxHeartbeats 150000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.fixesTorsorCoords_toLocalTranslation (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) (hN : 1 ≤ N) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.FixesTorsorCoordsAndBase B (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.toLocalTranslation G r') := by
  refine ⟨fun i hi => ?_, fun e => ?_, fun sB => ?_⟩
  · show _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ofChartRing (p := p) (r' := r') C (C.coord i) * _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.lambdaVar (p := p) C r' (Sum.inl i)) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.torsorCoordRingToAway G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ofChartRing (p := p) (r' := r') C (C.coord i) * _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.lambdaVar (p := p) C r' (Sum.inl i))
    have h' : G.tS (C.coord i) = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap G (G.ι₁ (C.coord i)) * G.u i := (G.hu i hi).2
    rw [map_mul, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap_ofChartRing, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap_lambdaVar, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMap_apply, h', map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway_chartMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.variableImage, if_pos hi,
      mul_mul_mul_comm, Ring.mul_inverse_cancel _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.isUnit_reductionToAway_unit G r' hi), mul_one]
  · show _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.lambdaVar (p := p) C r' (Sum.inr e)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.torsorCoordRingToAway G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.lambdaVar (p := p) C r' (Sum.inr e))
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap_lambdaVar, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.variableImage]
  · show _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ofChartRing (p := p) (r' := r') C (B.L.Φ sB)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.torsorCoordRingToAway G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ofChartRing (p := p) (r' := r') C (B.L.Φ sB))
    have h' : G.tS (B.L.Φ sB) = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap G (G.ψ sB) := G.htΦ sB
    have hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap G (G.ι₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N))) = 0 := by
      obtain ⟨c, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.monomial_dvd_baseMonomialPow B hN
      rw [hc, map_mul, map_mul, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway_chartMap_monomial_eq_zero, zero_mul]
    have hle : Ideal.span (Set.range fun i => G.ι₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N) * G.bv i) ≤
        RingHom.ker ((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway G r').comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.structureMap G)) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, map_mul, map_mul, hT, zero_mul]
    have h3 := hle (G.hψΦ sB)
    rw [RingHom.mem_ker, RingHom.comp_apply, (structureMap G).map_sub,
      (reductionToAway G r').map_sub, sub_eq_zero] at h3
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap_ofChartRing, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.liftMap_apply, h', h3, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.reductionToAway_chartMap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.fixesUnusedVars_toLocalTranslation (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (r' : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.FixesUnusedVars (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.toLocalTranslation G r') := by
  intro i hi
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.lambdaVar (p := p) C r' (Sum.inl i)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.torsorCoordRingToAway G r' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.lambdaVar (p := p) C r' (Sum.inl i))
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.expansionMap_lambdaVar, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.variableImage, if_neg hi]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.NaturalChartTranslation
