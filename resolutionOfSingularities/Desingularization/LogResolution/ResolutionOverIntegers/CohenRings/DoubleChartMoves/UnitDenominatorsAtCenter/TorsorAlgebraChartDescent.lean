import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TorsorTransportConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TorsorAlgebraChart

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)

variable (p : ℕ) [Fact p.Prime]

lemma coord_of_label_inl {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : Finset (Fin n)) {r r' : ℕ}
    (lab : Fin r ≃ ↥J ⊕ Fin r') (a : Fin r) (i : ↥J) (h : lab a = Sum.inl i) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord p C J lab a = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p C J r' (C.coord i) * torsorVar p C J r' (Sum.inl i) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord
  rw [h]

lemma coord_of_label_inr {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : Finset (Fin n)) {r r' : ℕ}
    (lab : Fin r ≃ ↥J ⊕ Fin r') (a : Fin r) (e : Fin r') (h : lab a = Sum.inr e) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord p C J lab a = torsorVar p C J r' (Sum.inr e) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord
  rw [h]

lemma equiv_coord_relabel_eq {n₁ n₂ : ℕ} {S₁ S₂ : Type u} [CommRing S₁] [CommRing S₂] (C₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n₁ S₁) (C₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n₂ S₂)
    (eS : S₁ ≃+* S₂) (hn : n₁ = n₂) (J₁ : Finset (Fin n₁)) (J₂ : Finset (Fin n₂)) {r r' : ℕ}
    (ε : TorsorAlgebra p C₁ J₁ r' ≃+* TorsorAlgebra p C₂ J₂ r') (ht : ∀ i, eS (C₁.coord i) = C₂.coord (Fin.cast hn i))
    (h1 : ∀ s, ε (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p C₁ J₁ r' s) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p C₂ J₂ r' (eS s))
    (h2 : ∀ i (hi : i ∈ J₁) (hi' : Fin.cast hn i ∈ J₂),
      ε (torsorVar p C₁ J₁ r' (Sum.inl ⟨i, hi⟩)) = torsorVar p C₂ J₂ r' (Sum.inl ⟨Fin.cast hn i, hi'⟩))
    (h3 : ∀ e, ε (torsorVar p C₁ J₁ r' (Sum.inr e)) = torsorVar p C₂ J₂ r' (Sum.inr e))
    (eJ : ↥J₂ ≃ ↥J₁) (heJ : ∀ j, Fin.cast hn (eJ j).1 = j.1)
    (lab : Fin r ≃ ↥J₂ ⊕ Fin r') (k : Fin r) :
    ε (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord p C₁ J₁ (lab.trans (Equiv.sumCongr eJ (Equiv.refl _))) k) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord p C₂ J₂ lab k := by
  rcases h : lab k with j | e
  · have h' : (lab.trans (Equiv.sumCongr eJ (Equiv.refl _))) k = Sum.inl (eJ j) := by
      simp [h]
    rw [coord_of_label_inl p C₁ J₁ _ k _ h', coord_of_label_inl p C₂ J₂ lab k j h, map_mul, h1, ht]
    have hj := heJ j
    generalize eJ j = i at hj ⊢
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj'⟩
    simp only at hj
    subst hj
    rw [h2 i hi hj']
  · have h' : (lab.trans (Equiv.sumCongr eJ (Equiv.refl _))) k = Sum.inr e := by
      simp [h]
    rw [coord_of_label_inr p C₁ J₁ _ k _ h', coord_of_label_inr p C₂ J₂ lab k e h, h3]

lemma away_comp_comp_algebraMap_eq {E₀ E₁ E₂ : Type u} [CommRing E₀] [CommRing E₁] [CommRing E₂] {nB : ℕ} (pr : E₀ →+* E₁)
    (ε : E₁ ≃+* E₂) (h0 : MvPolynomial (Fin nB) E₀) (h1 : MvPolynomial (Fin nB) E₁) (h2 : MvPolynomial (Fin nB) E₂)
    (prhD : Localization.Away h0 →+* Localization.Away h1) (prhT : Localization.Away h1 →+* Localization.Away h2)
    (hD : prhD.comp (algebraMap (MvPolynomial (Fin nB) E₀) (Localization.Away h0)) =
      (algebraMap (MvPolynomial (Fin nB) E₁) (Localization.Away h1)).comp (MvPolynomial.map pr))
    (hT : prhT.comp (algebraMap (MvPolynomial (Fin nB) E₁) (Localization.Away h1)) =
      (algebraMap (MvPolynomial (Fin nB) E₂) (Localization.Away h2)).comp (MvPolynomial.map ε.toRingHom)) :
    (prhT.comp prhD).comp (algebraMap (MvPolynomial (Fin nB) E₀) (Localization.Away h0)) =
      (algebraMap (MvPolynomial (Fin nB) E₂) (Localization.Away h2)).comp (MvPolynomial.map (ε.toRingHom.comp pr)) := by
  rw [RingHom.comp_assoc, hD, ← RingHom.comp_assoc, hT, RingHom.comp_assoc]
  congr 1
  exact RingHom.ext fun x => by simp [MvPolynomial.map_map]

theorem exists_transported_chart_on_torsorAlgebra (hP : ExistsUniqueStandardProjection.{u} p) (hD : ZeroSectionNbhdMapDescends.{u} p) (hPr : DescendedMapInheritsProperties.{u} p) (hT : ExistsTorsorAlgebraEquivOfChartEquiv.{u} p)
    (hTr : TransportAlongRingEquiv.{u}) {n nB l r n₂ : ℕ} {S SB S₂ : Type u} [CommRing S] [CommRing SB] [CommRing S₂]
    (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (B : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.BaseLogLift p CB l C) (r' : ℕ) (τL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.LocalTranslation p C r' nB) (t0 : IdentityOnZeroSection τL)
    (add : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.AdditivityRing τL) (fix : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.FixesTorsorCoords B τL) (fixu : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.FixesUnusedVars τL) (C₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n₂ S₂) (eS : S ≃+* S₂) (hn : n = n₂)
    (ht : ∀ i, eS (C.coord i) = C₂.coord (Fin.cast hn i)) (hα : ∀ i, C₂.α (Fin.cast hn i) = C.α i) (J₂ : Finset (Fin n₂))
    (hmem : ∀ i, i ∈ C.xs ↔ Fin.cast hn i ∈ J₂) (lab : Fin r ≃ ↥J₂ ⊕ Fin r') :
    ∃ τ : ZeroSectionNbhdMap (TorsorAlgebra p C₂ J₂ r') nB,
      (∃ (pr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorsorCoordRing p C r' →+* TorsorAlgebra p C C.xs r') (ε : TorsorAlgebra p C C.xs r' ≃+* TorsorAlgebra p C₂ J₂ r'), IsStandardProjection p C r' pr ∧
        ((∀ s, ε (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p C C.xs r' s) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p C₂ J₂ r' (eS s)) ∧
          (∀ i (hi : i ∈ C.xs) (hi' : Fin.cast hn i ∈ J₂),
            ε (torsorVar p C C.xs r' (Sum.inl ⟨i, hi⟩)) = torsorVar p C₂ J₂ r' (Sum.inl ⟨Fin.cast hn i, hi'⟩)) ∧
          ∀ e, ε (torsorVar p C C.xs r' (Sum.inr e)) = torsorVar p C₂ J₂ r' (Sum.inr e)) ∧
        τ.h = MvPolynomial.map (ε.toRingHom.comp pr) τL.h ∧
        ∃ prh : Localization.Away τL.h →+* Localization.Away τ.h,
          prh.comp (algebraMap _ _) = (algebraMap (MvPolynomial (Fin nB) (TorsorAlgebra p C₂ J₂ r')) (Localization.Away τ.h)).comp
            (MvPolynomial.map (ε.toRingHom.comp pr)) ∧
          ∀ e, τ.tau (ε (pr e)) = prh (τL.tau e)) ∧
      IsIdentityOnZeroSection τ ∧ IsAdditiveInFiberCoords τ ∧ (∀ k, τ.tau (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord p C₂ J₂ lab k) = τ.baseMap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord p C₂ J₂ lab k)) ∧
      ∀ sB, τ.tau (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p C₂ J₂ r' (eS (B.L.Φ sB))) = τ.baseMap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p C₂ J₂ r' (eS (B.L.Φ sB))) := by
  obtain ⟨pr, hpr, -⟩ := hP n S C r'
  obtain ⟨τE, hdesc⟩ := hD n S C r' nB τL pr hpr fixu
  obtain ⟨ε, hε1, hε2, hε3⟩ := hT n n₂ S S₂ C C₂ eS hn C.xs J₂ r' ht hα hmem
  obtain ⟨τ, hτh, ⟨prhT, hprT1, hprT2⟩, hT0, hADD, hfix⟩ := hTr _ _ nB ε τE
  let eJ : ↥J₂ ≃ ↥C.xs := Equiv.subtypeEquiv (finCongr hn.symm) (fun a => by
    rw [hmem]; simp)
  have heJ : ∀ j, Fin.cast hn (eJ j).1 = j.1 := fun j => by simp [eJ]
  obtain ⟨t0E, addE, xE, bE⟩ := hPr n nB S SB C CB l r r' B τL pr τE
    (lab.trans (Equiv.sumCongr eJ (Equiv.refl _))) hpr hdesc t0 add fix
  obtain ⟨hDh, prhD, hprD1, hprD2⟩ := hdesc
  refine ⟨τ, ⟨pr, ε, hpr, ⟨hε1, hε2, hε3⟩, ?_, prhT.comp prhD, ?_, fun e => ?_⟩, hT0 t0E, hADD addE, fun k => ?_,
    fun sB => ?_⟩
  · rw [hτh, hDh, MvPolynomial.map_map]
  · exact away_comp_comp_algebraMap_eq pr ε _ _ _ prhD prhT hprD1 hprT1
  · rw [hprT2, hprD2]; rfl
  · rw [← equiv_coord_relabel_eq p C C₂ eS hn C.xs J₂ ε ht hε1 hε2 hε3 eJ heJ lab k]
    exact hfix _ (xE k)
  · rw [← hε1]
    exact hfix _ (bE sB)

lemma residueMap_red_eq_of_lift {Λ kb K : Type u} [CommRing Λ] [Field kb] [Field K] [Algebra Λ K] {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ}
    {π : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ K} {U : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ K} (ek : IsSurjectiveReductionWithKernel p red t) {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} (hc : KerLeKerReduction red c)
    (J : Finset (Fin c.n)) (r' : ℕ) (a : Λ) (s : c.S) (h : c.fch.ι (algebraMap Λ c.A a) = Ideal.Quotient.mk _ s) :
    residueFieldToTorsorAlgebraOfChart p ek hc J r' (red a) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p c.C J r' s := by
  have h7 : residueFieldToQuotient p ek hc (red a) = Ideal.Quotient.mk _ s := by
    rw [residueFieldToQuotient, RingHom.liftOfSurjective_comp_apply]
    change factorToModPMonomial p c.C (c.fch.ι (algebraMap Λ c.A a)) = _
    rw [h]; rfl
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing, ← h7]; rfl

set_option maxHeartbeats 800000 in
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions in
theorem exists_torsorAlgebra_chart_of_descent_transport {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (Λ kb : Type u)
    [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] (hP : ExistsUniqueStandardProjection.{u} p) (hD : ZeroSectionNbhdMapDescends.{u} p) (hPr : DescendedMapInheritsProperties.{u} p) (hT : ExistsTorsorAlgebraEquivOfChartEquiv.{u} p)
    (hTr : TransportAlongRingEquiv.{u}) : ExistsDescendedZeroSectionNbhdMap Vp Λ kb := by
  intro red mt t K₀ KV _ _ _ _ _ _ l FV TD ek F₀ N X' V L
  have hmem : ∀ i, i ∈ L.tauData.c.C.xs ↔ Fin.cast L.hn i ∈ L.doubleChart.P.J := fun i => by
    rw [L.hJ]; exact L.hxs i
  obtain ⟨τ, h1, h2, h3, h4, h5⟩ := exists_transported_chart_on_torsorAlgebra p hP hD hPr hT hTr L.tauData.c.C L.tauData.cB.C L.tauData.B L.doubleChart.P.numUnmatched L.tauData.τL L.tauData.t0 L.tauData.add L.tauData.expansion_fixes_base L.tauData.fixu
    L.doubleChart.zc.C L.eS L.hn L.ht L.hα L.doubleChart.P.J hmem L.doubleChart.P.componentLabel
  refine ⟨τ, h1, h2, h3, h4, fun c => ?_⟩
  obtain ⟨a, rfl⟩ := ek.surj c
  obtain ⟨sB, hsB⟩ := Ideal.Quotient.mk_surjective (L.tauData.cB.fch.ι (algebraMap Λ L.tauData.cB.A a))
  obtain ⟨a', ha', hι⟩ := L.tauData.hΦ _ sB hsB
  have h6 := L.hσ a' (algebraMap Λ L.doubleChart.zc.A a) _
    (ha'.trans (IsScalarTower.algebraMap_apply Λ K₀ KV a).symm) hι
  rw [residueMap_red_eq_of_lift p ek L.doubleChart.kap _ _ a _ h6]
  exact h5 sB

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TorsorAlgebraChart
