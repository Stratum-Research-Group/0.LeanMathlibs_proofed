import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.ChartTransferPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity


universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace ChartLiftTransfer

variable {n₁ n₂ : ℕ} {S₁ S₂ : Type u} [CommRing S₁] [CommRing S₂]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ChartLiftTransfer.prod_pow_exponent_eq_of_cast {p : ℕ} {M : Type*} [CommMonoid M] (C₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n₁ S₁) (C₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n₂ S₂) (hn : n₂ = n₁)
    (hα : ∀ i, C₁.α (Fin.cast hn i) = C₂.α i) (ξ : Fin n₁ → M) :
    (∏ i, ξ i ^ C₁.α i) = ∏ i, ξ (Fin.cast hn i) ^ C₂.α i := by
  symm
  refine Fintype.prod_equiv (finCongr hn) _ _ ?_
  intro x
  simp [finCongr_apply, hα]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ChartLiftTransfer.algebraMap_mk_definingEquation_eq_zero {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
    {Λ KV : Type u} [CommRing Λ] [Field KV] [Algebra Λ KV] {nt : ℕ} {t : Fin nt → Λ} {π₁ π₂ : IdealSheaf Λ KV}
    {U₁ U₂ : PointSpace Λ KV} (c₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π₁ U₁) (c₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π₂ U₂) (e : c₂.S ≃+* c₁.S)
    (hx : e c₂.C.monomial = c₁.C.monomial) (hA : c₂.A = c₁.A)
    (hσ : ∀ (a : c₂.A) (a' : c₁.A) (s : c₂.S), (a : KV) = a' → c₂.fch.ι a = Ideal.Quotient.mk _ s →
      c₁.fch.ι a' = Ideal.Quotient.mk _ (e s))
    (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t) (j : c₁.S →+* WittVector p O) {τ : Fin c₁.n → O} {τ' : Fin c₂.n → O}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp c₁.C j τ) (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c₂ (AlgHom.id Λ KV) P (j.comp e.toRingHom) τ') :
    algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk _ (j (c₁.C.definingEquation p))) = 0 := by
  obtain ⟨n1, hdom, nm, na, n0, n6, n7⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp P.ξ P.dist
  let J : c₁.S →+* UntiltField Vp P.ξ :=
    ((algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ)).comp (Ideal.Quotient.mk (Ideal.span {P.ξ}))).comp j
  show J (c₁.C.definingEquation p) = 0
  have hJ : ∀ s, untiltFieldNorm Vp P.ξ (J s) ≤ 1 := fun s => (n7 _).2 ⟨_, rfl⟩
  have H : ∀ (a : c₂.A) (s : c₂.S), Ideal.Quotient.mk _ s = c₂.fch.ι a → J (e s) = P.η ⟨a, (h.1 a a.2).1⟩ :=
    fun a s hs => (h.2.2 a s hs).2
  have hX : untiltFieldNorm Vp P.ξ (J c₁.C.monomial) < 1 := by
    obtain ⟨W, -, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CoordinatePowerUnits.exists_isUnit_prod_coord_pow_eq_teichmuller_mul hL
    show untiltFieldNorm Vp P.ξ (algebraMap (UntiltRing Vp P.ξ) _ (Ideal.Quotient.mk _ (j c₁.C.monomial))) < 1
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, hW, map_mul, map_mul, nm, n6, n1, (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp P.ξ P.dist).1]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((n7 _).2 ⟨_, rfl⟩)) hL.2.2
  have hF2 : J (e (c₂.C.definingEquation p)) = 0 := by
    rw [H 0 _ (by rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _)]
    exact map_zero P.η
  have hp : J (p : c₁.S) = J c₁.C.monomial * J (e c₂.C.g) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation, map_sub, map_mul, map_natCast, hx, map_sub, map_mul, sub_eq_zero] at hF2; exact hF2
  set w : c₁.A := ∏ i, c₁.xA i ^ c₁.C.α i with hw
  have hιw : c₁.fch.ι w = Ideal.Quotient.mk _ c₁.C.monomial := by
    simp only [hw, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_prod, map_pow, c₁.hx]
  have hwA : (w : KV) ∈ c₂.A := hA.ge w.2
  have hηw : untiltFieldNorm Vp P.ξ (P.η ⟨w, (h.1 _ hwA).1⟩) ≤ untiltFieldNorm Vp P.ξ (J c₁.C.monomial) := by
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (c₂.fch.ι ⟨w, hwA⟩)
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 ((hσ ⟨w, hwA⟩ w s rfl hs.symm).symm.trans hιw))
    have : e s = c₁.C.monomial + u * ((p : c₁.S) - c₁.C.monomial * c₁.C.g) := by
      rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation, hu]; ring
    rw [← H ⟨w, hwA⟩ s hs, this, map_add, map_mul, map_sub, hp, map_mul,
      show J c₁.C.monomial + J u * (J c₁.C.monomial * J (e c₂.C.g) - J c₁.C.monomial * J c₁.C.g) =
        J c₁.C.monomial * J (1 + u * (e c₂.C.g - c₁.C.g)) by rw [map_add, map_one, map_mul, map_sub]; ring, nm]
    exact mul_le_of_le_one_right' (hJ _)
  have npow : ∀ (z : UntiltField Vp P.ξ) (m : ℕ), untiltFieldNorm Vp P.ξ (z ^ (m + 1)) = untiltFieldNorm Vp P.ξ z ^ (m + 1) := fun z m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, nm, ih, ← pow_succ]
  have key : ∀ m : ℕ, untiltFieldNorm Vp P.ξ (J (c₁.C.definingEquation p)) ≤ untiltFieldNorm Vp P.ξ (J c₁.C.monomial) ^ (m + 1) := fun m => by
    obtain ⟨r, y, hr⟩ := (c₂.fch.modπ (m + 1)).1 (e.symm (c₁.C.definingEquation p))
    have hr' : Ideal.Quotient.mk _ (e.symm (c₁.C.definingEquation p) - c₂.C.monomial ^ (m + 1) * y) = c₂.fch.ι r := by
      rw [map_sub, ← hr]; ring
    have hrA : (r : KV) ∈ c₁.A := hA.le r.2
    have h1 := hσ r ⟨r, hrA⟩ _ rfl hr'.symm
    rw [map_sub, e.apply_symm_apply, map_mul, map_pow, hx] at h1
    have h2 := (c₁.fch.modπ (m + 1)).2 ⟨r, hrA⟩ ⟨-e y, by
      rw [h1, Ideal.Quotient.eq]; exact Ideal.mem_span_singleton'.2 ⟨1, by ring⟩⟩
    rw [Ideal.span_singleton_pow] at h2
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h2
    have hzA : (z : KV) ∈ c₂.A := hA.ge z.2
    have h3 := H r _ hr'
    rw [map_sub, e.apply_symm_apply, map_mul, map_pow, hx, map_sub, map_mul, map_pow, sub_eq_iff_eq_add,
      show (⟨r, (h.1 r r.2).1⟩ : P.R) = ⟨z, (h.1 _ hzA).1⟩ * ⟨w, (h.1 _ hwA).1⟩ ^ (m + 1) from
        Subtype.ext (congrArg Subtype.val hz).symm, map_mul, map_pow] at h3
    have hz1 : untiltFieldNorm Vp P.ξ (P.η ⟨z, (h.1 _ hzA).1⟩) ≤ 1 := by
      have := (h.1 _ hzA).2
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint.seminorm, dif_pos (h.1 _ hzA).1] at this
      exact_mod_cast this
    rw [h3]
    refine (na _ _).trans (max_le ?_ ?_)
    · rw [nm, npow]; exact (mul_le_of_le_one_left' hz1).trans (pow_le_pow_left' hηw _)
    · rw [nm, npow]; exact mul_le_of_le_one_right' (hJ _)
  refine (n0 _).1 (le_antisymm ?_ zero_le)
  exact ge_of_tendsto' ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hX).comp (Filter.tendsto_add_atTop_nat 1)) key

end ChartLiftTransfer

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ChartLiftTransfer

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.liftsTransferAlongChartIso (Vp : PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] : LiftsTransferAlongChartIso Vp Λ := by
  intro nt t KV _ _ π₁ π₂ U₁ U₂ c₁ c₂ e hn ht hα hxs hA hσ
  have hvar : ∀ ξ : Fin c₁.n → O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.admissibleMonomial c₁.C ξ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.admissibleMonomial c₂.C (fun i => ξ (Fin.cast hn i)) :=
    fun ξ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ChartLiftTransfer.prod_pow_exponent_eq_of_cast c₁.C c₂.C hn hα ξ
  have hcast : ∀ i : Fin c₁.n, Fin.cast hn (Fin.cast hn.symm i) = i := fun i => by simp
  have hx : e c₂.C.monomial = c₁.C.monomial := by
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_prod, map_pow, ht]
    exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ChartLiftTransfer.prod_pow_exponent_eq_of_cast c₁.C c₂.C hn hα c₁.C.coord).symm
  refine ⟨?_, ?_, hvar⟩
  · intro P j τ
    have hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp c₁.C j τ ↔ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp c₂.C (j.comp e.toRingHom) (fun i => τ (Fin.cast hn i)) := by
      unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift
      rw [show (∏ i, τ i ^ c₁.C.α i) = ∏ i, τ (Fin.cast hn i) ^ c₂.C.α i from Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ChartLiftTransfer.prod_pow_exponent_eq_of_cast c₁.C c₂.C hn hα τ]
      refine and_congr ?_ Iff.rfl
      constructor
      · intro H i hi
        obtain ⟨w, hw, hw'⟩ := H (Fin.cast hn i) ((hxs i).1 hi)
        refine ⟨w, hw, ?_⟩
        simpa [ht] using hw'
      · intro H i hi
        obtain ⟨w, hw, hw'⟩ := H (Fin.cast hn.symm i) ((hxs _).2 (by rwa [hcast]))
        refine ⟨w, hw, ?_⟩
        simpa [ht, hcast] using hw'
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun a ha => h1 a (hA.le ha), hL.1 h2, fun a s hs => ?_⟩
      exact h3 ⟨a, hA.le a.2⟩ (e s) (hσ a _ s rfl hs.symm).symm
    · intro h
      have h0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ChartLiftTransfer.algebraMap_mk_definingEquation_eq_zero c₁ c₂ e hx hA hσ P j (hL.2 h.2.1) h
      refine ⟨fun a ha => h.1 a (hA.ge ha), hL.2 h.2.1, fun a s hs => ?_⟩
      obtain ⟨s₂, hs₂⟩ := Ideal.Quotient.mk_surjective (c₂.fch.ι ⟨a, hA.ge a.2⟩)
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (hs.trans (hσ _ a s₂ rfl hs₂.symm)))
      obtain ⟨hm, hv⟩ := h.2.2 _ s₂ hs₂
      refine ⟨hm, Eq.trans ?_ hv⟩
      rw [show s = e s₂ + u * c₁.C.definingEquation p by rw [hu]; ring, map_add, map_add, map_add, map_mul, map_mul, map_mul, h0,
        mul_zero, add_zero]
      rfl
  · intro τ ξ
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsAdmissible
    constructor
    · intro H i hi
      exact H _ ((hxs i).1 hi)
    · intro H i hi
      have := H (Fin.cast hn.symm i) ((hxs _).2 (by rwa [hcast]))
      simpa [hcast] using this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
