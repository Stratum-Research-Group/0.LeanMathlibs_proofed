import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.SeparatedUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.FirstOrderTruncation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LinearTruncation
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TrivSqZeroExt

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.germ_eq_of_specMap {V : Scheme.{u}} {Rc : CommRingCat.{u}} (c : Spec Rc ⟶ V) [IsOpenImmersion c]
    (z' : Spec Rc) (z : V) (hz' : c.base z' = z) (hz : z ∈ c ''ᵁ ⊤) {B : Type u} [CommRing B] (β : V.presheaf.stalk z →+* B) (γ : Rc →+* B)
    (h : Spec.map (CommRingCat.ofHom β) ≫ V.fromSpecStalk z = Spec.map (CommRingCat.ofHom γ) ≫ c) (r : Rc) :
    β (V.presheaf.germ (c ''ᵁ ⊤) z hz ((c.appIso ⊤).inv ((Scheme.ΓSpecIso Rc).inv r))) = γ r := by
  subst hz'
  have hsm := Scheme.SpecMap_stalkMap_fromSpecStalk c (x := z')
  have hfs : V.fromSpecStalk (c.base z') =
      Spec.map (inv (c.stalkMap z')) ≫ (Spec Rc).fromSpecStalk z' ≫ c := by
    rw [← hsm, ← Category.assoc, ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
  rw [hfs, Spec.fromSpecStalk_eq, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp] at h
  have h2 := Spec.map_injective ((cancel_mono c).1 h)
  have keyH : (c.appIso ⊤).inv ≫ V.presheaf.germ (c ''ᵁ ⊤) (c.base z') hz ≫ c.stalkMap z' =
      (Spec Rc).presheaf.germ ⊤ z' trivial := by
    rw [Scheme.Hom.germ_stalkMap, Scheme.Hom.appIso_inv_app_assoc]
    exact (Spec Rc).presheaf.germ_res _ _ _
  have keyI : (Spec Rc).presheaf.germ ⊤ z' trivial ≫ inv (c.stalkMap z') =
      (c.appIso ⊤).inv ≫ V.presheaf.germ (c ''ᵁ ⊤) (c.base z') hz := by
    rw [IsIso.comp_inv_eq]
    exact keyH.symm
  have e1 : (inv (c.stalkMap z')).hom ((Spec Rc).presheaf.germ ⊤ z' trivial ((Scheme.ΓSpecIso Rc).inv r)) =
      V.presheaf.germ (c ''ᵁ ⊤) (c.base z') hz ((c.appIso ⊤).inv ((Scheme.ΓSpecIso Rc).inv r)) :=
    congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso Rc).inv r)) keyI
  have e2 : β ((inv (c.stalkMap z')).hom ((Spec Rc).presheaf.germ ⊤ z' trivial ((Scheme.ΓSpecIso Rc).inv r))) = γ r :=
    congrArg (fun φ => φ.hom r) h2
  rw [← e1]
  exact e2

end

section

section
variable {A : Type u} [CommRing A] {n : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.trunc_one_rescale (ρ : A) (f : MvPowerSeries (Fin n) A) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc 1 (MvPowerSeries.rescale (fun _ => ρ) f) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc ρ f := by
  ext i
  · simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc_fst]
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.coeff_rescale]
    simp
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc_snd, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc_snd, MvPowerSeries.coeff_rescale, Finsupp.prod_single_index (by simp)]
    ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.trunc_one_C (c : A) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc (n := n) 1 (algebraMap A (MvPowerSeries (Fin n) A) c) = inl c := by
  ext i
  · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc_fst, MvPowerSeries.algebraMap_apply]
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc_snd]
    simp [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]

end

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {n : ℕ} {S : Type u} [CommRing S]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.toLinearTruncation {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j Jg) (ρ : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg ρ (C.equation p) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderQuotient (j (C.equation p)) ρ (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (C.equation p) i) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc 1)) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [RingHom.comp_apply, map_mul, map_mul]
    have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc 1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (C.equation p)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.equationElement (j (C.equation p)) ρ (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (C.equation p) i) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.trunc_one_rescale]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.firstOrderTruncationMap_apply hG ρ (C.equation p)
    rw [e, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _)), mul_zero])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.toLinearTruncation_mk {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j Jg) (ρ : WittVector p O)
    (f : MvPowerSeries (Fin n) (WittVector p O)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.toLinearTruncation hG ρ (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc 1 f) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.toLinearTruncation_movedHom {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j Jg) (ρ : WittVector p O) (s : S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.toLinearTruncation hG ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedHom Jg ρ (C.equation p) (Ideal.Quotient.mk _ s)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.firstOrderQuotientMap Jg (j (C.equation p)) ρ (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (C.equation p) i) s := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedHom_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.toLinearTruncation_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.trunc_one_rescale]
  rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j Jg) (ρ : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg ρ (C.equation p) →+* WittVector p O ⧸ Ideal.span {j (C.equation p)} :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction _ _ _).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.toLinearTruncation hG ρ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom_movedHom {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j Jg) (ρ : WittVector p O) (s : S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom hG ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedHom Jg ρ (C.equation p) (Ideal.Quotient.mk _ s)) = Ideal.Quotient.mk _ (j s) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.toLinearTruncation_movedHom]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.reduction_firstOrderQuotientMap hG _ _ _ s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom_algebraMap {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j Jg) (ρ : WittVector p O)
    (c : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom hG ρ (Ideal.Quotient.mk _ (algebraMap _ (MvPowerSeries (Fin n) (WittVector p O)) c)) = Ideal.Quotient.mk _ c := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.toLinearTruncation_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.trunc_one_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction_mk]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom_surjective {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j Jg) (ρ : WittVector p O) :
    Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom hG ρ) := by
  intro y
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom_algebraMap hG ρ c⟩

end

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {n : ℕ} {S : Type u} [CommRing S]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.toLinearTruncationOfEq {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j Jg) (ρ ρ' : WittVector p O)
    (hρ : ρ = ρ') : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg ρ (C.equation p) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderQuotient (j (C.equation p)) ρ' (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (C.equation p) i) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc 1)) (by
    subst hρ
    intro a ha
    exact (congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.toLinearTruncation hG ρ) (Ideal.Quotient.eq_zero_iff_mem.2 ha)).trans (map_zero _))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.toLinearTruncationOfEq_mk {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j Jg) (ρ ρ' : WittVector p O)
    (hρ : ρ = ρ') (f : MvPowerSeries (Fin n) (WittVector p O)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.toLinearTruncationOfEq hG ρ ρ' hρ (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc 1 f) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.toLinearTruncationOfEq_movedHom {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j Jg) (ρ ρ' : WittVector p O)
    (hρ : ρ = ρ') (s : S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.toLinearTruncationOfEq hG ρ ρ' hρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedHom Jg ρ (C.equation p) (Ideal.Quotient.mk _ s)) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.firstOrderQuotientMap Jg (j (C.equation p)) ρ' (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (C.equation p) i) s := by
  subst hρ
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedHom_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.toLinearTruncationOfEq_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.trunc_one_rescale]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reduction_comp_toLinearTruncationOfEq {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j Jg) (ρ ρ' : WittVector p O)
    (hρ : ρ = ρ') : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction _ _ _).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.toLinearTruncationOfEq hG ρ ρ' hρ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom hG ρ := by
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun f => ?_)
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.toLinearTruncationOfEq_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.reductionHom, RingHom.comp_apply,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.toLinearTruncation_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction_mk]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LinearTruncation
