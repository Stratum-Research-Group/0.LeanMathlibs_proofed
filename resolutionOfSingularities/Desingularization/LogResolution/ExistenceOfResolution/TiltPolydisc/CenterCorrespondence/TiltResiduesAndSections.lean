import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.ResidueMapSurjective
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.MaximalIdealMembership
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtBoundaryPrime
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.TiltResiduesAndSections
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.exists_eval_eq_algebraMap_of_val_le_one (τX : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) {x : Kb} (hx : x ∈ τX.R) (h1 : τX.seminorm x ≤ 1) :
    ∃ o : O, τX.η ⟨x, hx⟩ = algebraMap O (FractionRing O) o := by
  have h2 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm V (τX.η ⟨x, hx⟩) : ℝ) ≤ 1 := by unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm at h1; rwa [dif_pos hx] at h1
  obtain ⟨c, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.exists_algebraMap_eq_of_fractionFieldNorm_le_one V _ (by exact_mod_cast h2)
  exact ⟨c, hc.symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.mul_eq_of_tiltPoint_eval {S' : Type u} [CommRing S'] (z : Ideal S') [(z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))).IsPrime]
    (ιK : Kb →+* FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (Rb : Subalgebra kb Kb) (τX : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (σX : S' →+* O)
    (hl : ∀ (x : Kb) (hx : x ∈ τX.R), x ∈ Rb → ∀ s m : S', m ∉ z →
          ιK x * algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z m) =
            algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s) →
          τX.η ⟨x, hx⟩ * algebraMap O (FractionRing O) (σX m) = algebraMap O (FractionRing O) (σX s))
    {x : Kb} (hx : x ∈ τX.R) (hxR : x ∈ Rb) {o : O} (ho : τX.η ⟨x, hx⟩ = algebraMap O (FractionRing O) o)
    {b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z} (hb : ιK x = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) b) {s m : S'} (hm : m ∉ z)
    (e : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z m * b = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s) : o * σX m = σX s := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.isDomain V
  have h := hl x hx hxR s m hm (by rw [hb, ← map_mul, mul_comm, e])
  rw [ho, ← map_mul] at h
  exact IsFractionRing.injective O (FractionRing O) h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.val_sub_lt_one_of_mul_unit {a b u : O} (hu : V.v u = 1) (h : V.v (a * u - b * u) < 1) : V.v (a - b) < 1 := by
  rwa [← sub_mul, map_mul, hu, mul_one] at h

end

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.tiltResidues_close_of_sections_close {S' : Type u} [CommRing S'] (z : Ideal S')
    [(z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))).IsPrime] (hpz : (p : S') ∈ z)
    (ιK : Kb →+* FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (Rb : Subalgebra kb Kb)
    (hin : ∀ x ∈ Rb, ∃ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z, ιK x = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) b)
    (τP τQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (σP σQ : S' →+* O)
    (hvP : ∀ x, x ∈ τP.R → x ∈ Rb → τP.seminorm x ≤ 1) (hvQ : ∀ x, x ∈ τQ.R → x ∈ Rb → τQ.seminorm x ≤ 1)
    (huQ : ∀ m, m ∉ z → V.v (σQ m) = 1)
    (hlP : ∀ (x : Kb) (hx : x ∈ τP.R), x ∈ Rb → ∀ s m : S', m ∉ z →
          ιK x * algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z m) =
            algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s) →
          τP.η ⟨x, hx⟩ * algebraMap O (FractionRing O) (σP m) = algebraMap O (FractionRing O) (σP s))
    (hlQ : ∀ (x : Kb) (hx : x ∈ τQ.R), x ∈ Rb → ∀ s m : S', m ∉ z →
          ιK x * algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z m) =
            algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s) →
          τQ.η ⟨x, hx⟩ * algebraMap O (FractionRing O) (σQ m) = algebraMap O (FractionRing O) (σQ s))
    (hM : ∀ s, V.v (σQ s - σP s) < 1) :
    ∀ f (h : f ∈ τP.R) (h' : f ∈ τQ.R), f ∈ Rb → (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm V (τQ.η ⟨f, h'⟩ - τP.η ⟨f, h⟩) : ℝ) < 1 := by
  intro f h h' hf
  obtain ⟨b, hb⟩ := hin f hf
  obtain ⟨b₀, s₀, hs₀, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.exists_fraction_representative z hpz b
  obtain ⟨oP, hoP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.exists_eval_eq_algebraMap_of_val_le_one V τP h (hvP f h hf)
  obtain ⟨oQ, hoQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.exists_eval_eq_algebraMap_of_val_le_one V τQ h' (hvQ f h' hf)
  have eP := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.mul_eq_of_tiltPoint_eval V z ιK Rb τP σP hlP h hf hoP hb hs₀ e
  have eQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.mul_eq_of_tiltPoint_eval V z ιK Rb τQ σQ hlQ h' hf hoQ hb hs₀ e
  rw [hoQ, hoP, ← map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.fractionFieldNorm_algebraMap]
  have hlt : V.v (oQ * σQ s₀ - oP * σQ s₀) < 1 := by
    have e2 : oQ * σQ s₀ - oP * σQ s₀ = (σQ b₀ - σP b₀) + oP * (σP s₀ - σQ s₀) := by
      rw [eQ, ← eP]; ring
    rw [e2]
    refine Valuation.map_add_lt _ (hM b₀) ?_
    rw [map_mul]
    calc V.v oP * V.v (σP s₀ - σQ s₀) ≤ 1 * V.v (σP s₀ - σQ s₀) :=
          mul_le_mul_of_nonneg_right (V.le_one _) zero_le
      _ < 1 := by rw [one_mul, ← neg_sub, Valuation.map_neg]; exact hM s₀
  exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.val_sub_lt_one_of_mul_unit V (huQ s₀ hs₀) hlt

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.sections_close_of_tiltResidues_close {S' : Type u} [CommRing S'] (z : Ideal S')
    [(z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))).IsPrime] (hpz : (p : S') ∈ z)
    (ιK : Kb →+* FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (Rb : Subalgebra kb Kb)
    (τP τQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (σP σQ : S' →+* O) (hRbP : ∀ x ∈ Rb, x ∈ τP.R) (hRbQ : ∀ x ∈ Rb, x ∈ τQ.R)
    (hvP : ∀ x, x ∈ τP.R → x ∈ Rb → τP.seminorm x ≤ 1) (hvQ : ∀ x, x ∈ τQ.R → x ∈ Rb → τQ.seminorm x ≤ 1)
    (huP : ∀ m, m ∉ z → V.v (σP m) = 1) (huQ : ∀ m, m ∉ z → V.v (σQ m) = 1)
    (hzP : ∀ s ∈ z, V.v (σP s) < 1) (hzQ : ∀ s ∈ z, V.v (σQ s) < 1)
    (hlP : ∀ (x : Kb) (hx : x ∈ τP.R), x ∈ Rb → ∀ s m : S', m ∉ z →
          ιK x * algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z m) =
            algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s) →
          τP.η ⟨x, hx⟩ * algebraMap O (FractionRing O) (σP m) = algebraMap O (FractionRing O) (σP s))
    (hlQ : ∀ (x : Kb) (hx : x ∈ τQ.R), x ∈ Rb → ∀ s m : S', m ∉ z →
          ιK x * algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z m) =
            algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s) →
          τQ.η ⟨x, hx⟩ * algebraMap O (FractionRing O) (σQ m) = algebraMap O (FractionRing O) (σQ s))
    (hsurj : ∀ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z, ∃ x ∈ Rb, ∃ b' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z, ιK x = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) b' ∧
      b' - b ∈ maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z))
    (hT : ∀ f (h : f ∈ τP.R) (h' : f ∈ τQ.R), f ∈ Rb → (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm V (τQ.η ⟨f, h'⟩ - τP.η ⟨f, h⟩) : ℝ) < 1) :
    ∀ s, V.v (σQ s - σP s) < 1 := by
  intro s
  obtain ⟨x, hxR, b', hb', hmx⟩ := hsurj (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s)
  obtain ⟨b₁, s₁, hs₁, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.exists_fraction_representative z hpz b'
  have hz1 : b₁ - s₁ * s ∈ z := by
    by_contra hn
    have hu := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.isUnit_of_not_mem z hpz hn
    have h4 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z (b₁ - s₁ * s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s₁ * (b' - _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s) := by
      rw [map_sub, map_mul, ← e]; ring
    rw [h4] at hu
    exact (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 (Ideal.mul_mem_left _ _ hmx))) hu
  have hxP := hRbP x hxR
  have hxQ := hRbQ x hxR
  obtain ⟨oP, hoP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.exists_eval_eq_algebraMap_of_val_le_one V τP hxP (hvP x hxP hxR)
  obtain ⟨oQ, hoQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.exists_eval_eq_algebraMap_of_val_le_one V τQ hxQ (hvQ x hxQ hxR)
  have eP := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.mul_eq_of_tiltPoint_eval V z ιK Rb τP σP hlP hxP hxR hoP hb' hs₁ e
  have eQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.mul_eq_of_tiltPoint_eval V z ιK Rb τQ σQ hlQ hxQ hxR hoQ hb' hs₁ e
  have near : ∀ (σX : S' →+* O) (oX : O), V.v (σX s₁) = 1 → (∀ t ∈ z, V.v (σX t) < 1) →
      oX * σX s₁ = σX b₁ → V.v (oX - σX s) < 1 := by
    intro σX oX hu1 hzX eX
    have h5 := hzX _ hz1
    rw [map_sub, map_mul, ← eX, mul_comm (σX s₁) (σX s)] at h5
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.val_sub_lt_one_of_mul_unit V hu1 h5
  have nP := near σP oP (huP s₁ hs₁) hzP eP
  have nQ := near σQ oQ (huQ s₁ hs₁) hzQ eQ
  have hPQ : V.v (oQ - oP) < 1 := by
    have h6 := hT x hxP hxQ hxR
    rw [hoQ, hoP, ← map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointLifting.fractionFieldNorm_algebraMap] at h6
    exact_mod_cast h6
  have e3 : σQ s - σP s = (oQ - oP) - (oQ - σQ s) + (oP - σP s) := by ring
  rw [e3]
  exact Valuation.map_add_lt _ ((Valuation.map_sub _ _ _).trans_lt (max_lt hPQ nQ)) nP

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.exists_mul_eq_of_mem_localization {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {R A' : Subalgebra Λ K} {S' : Type u}
    [CommRing S'] {z : Ideal S'} {σ' : S' →+* A'} (hRA : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A') (hsurj : Function.Surjective σ')
    (hNonU : ∀ a : A', (a : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R ↔ ∃ s ∈ z, σ' s = a) :
    ∀ f ∈ R, ∃ s m : S', m ∉ z ∧ f * ((σ' m : A') : K) = ((σ' s : A') : K) := by
  intro f hf
  obtain ⟨q, hq, rfl⟩ := hRA
  obtain ⟨a, b, hb, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull.mem_localizationAt_iff hq).1 hf
  obtain ⟨s, rfl⟩ := hsurj a
  obtain ⟨m, rfl⟩ := hsurj b
  have hb0 : ((σ' m : A') : K) ≠ 0 := by
    intro h0; apply hb
    have h7 : σ' m = 0 := Subtype.ext h0
    rw [h7]; exact q.zero_mem
  refine ⟨s, m, fun hm => ?_, div_mul_cancel₀ _ hb0⟩
  obtain ⟨-, hnu⟩ := (hNonU (σ' m)).2 ⟨m, hm, rfl⟩
  exact hnu ⟨Algebra.subset_adjoin (Or.inl (σ' m).2), hb0, Algebra.subset_adjoin (Or.inr ⟨σ' m, hb, rfl⟩)⟩

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.TiltResiduesAndSections
