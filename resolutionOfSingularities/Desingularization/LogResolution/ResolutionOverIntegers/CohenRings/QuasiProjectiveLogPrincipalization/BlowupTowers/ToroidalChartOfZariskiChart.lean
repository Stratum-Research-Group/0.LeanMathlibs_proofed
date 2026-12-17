import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ZariskiAndToroidalCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ToricPolynomialQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.ToricMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.ToroidalChartUnits
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FlatOfFormallySmooth
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NonnegOrthant
universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem toroidalChartOfZariskiChart_of_existsToricData (hFP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricCoordinateSplitting.ExistsToricDataOfCoordinateSplitting.{u} p) : ToroidalChartOfZariskiChart Λ p κ red s t φ := by
  intro hB K _ _ _ π U c r ex eu hinj hin hsurj he
  classical
  have := hB.isNoetherianRing_of_frobeniusLiftBase
  have := c.C.noeth
  let ey : Fin (c.C.xsᶜ).card → Fin c.n := fun j => (c.C.xsᶜ).orderEmbOfFin rfl j
  have hey : ∀ j, ey j ∉ c.C.xs := fun j => Finset.mem_compl.1 ((c.C.xsᶜ).orderEmbOfFin_mem rfl j)
  have hbij : Function.Bijective (Sum.elim ex ey) := by
    refine ⟨hinj.sumElim ((c.C.xsᶜ).orderEmbOfFin rfl).injective (fun a b h => hey b (h ▸ hin a)), fun i => ?_⟩
    by_cases hi : i ∈ c.C.xs
    · obtain ⟨j, hj⟩ := hsurj i hi; exact ⟨Sum.inl j, hj⟩
    · have : i ∈ Set.range ((c.C.xsᶜ).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 (Finset.mem_compl.2 hi)
      obtain ⟨j, hj⟩ := this; exact ⟨Sum.inr j, hj⟩
  obtain ⟨T0, hχ, hy⟩ := hFP c.S c.n r _ c.C.coord ex ey hbij c.C.fpair
  let α : nonnegOrthant r := ⟨fun j => (c.C.α (ex j) : ℤ), fun j => Int.natCast_nonneg _⟩
  have hprod : ∀ {M : Type u} [CommMonoid M] (f : Fin c.n → M), ∏ j, f (ex j) ^ (α.1 j).toNat = ∏ i, f i ^ c.C.α i := by
    intro M _ f
    refine Fintype.prod_of_injective ex hinj _ (fun i => f i ^ c.C.α i) (fun i hi => ?_) (fun j => by simp [α])
    have : i ∉ c.C.xs := fun h => hi (hsurj i h)
    simp [c.C.α_zero i this]
  have hχα : T0.χ (Multiplicative.ofAdd α) = c.C.monomial := by rw [hχ, hprod]; rfl
  have hint : IsInterior (nonnegOrthant r) α.1 := by
    refine ⟨α.2, fun q hq => ⟨∑ j, (q j).toNat, fun j => ?_⟩⟩
    have h1 : (1 : ℤ) ≤ α.1 j := by
      have := c.C.α_pos _ (hin j)
      show (1 : ℤ) ≤ (c.C.α (ex j) : ℤ)
      exact_mod_cast this
    have h2 : (q j).toNat ≤ ∑ j, (q j).toNat := Finset.single_le_sum (f := fun j => (q j).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h3 : q j ≤ ((∑ j, (q j).toNat : ℕ) : ℤ) := (Int.self_le_toNat _).trans (by exact_mod_cast h2)
    show 0 ≤ (∑ j, (q j).toNat) • α.1 j - q j
    rw [nsmul_eq_mul]
    have h4 := mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg (∑ j, (q j).toNat))
    linarith
  let T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ToricChart p (nonnegOrthant r) _ c.S :=
    { T0 with α := α, αint := hint, g := c.C.g, isAdicComplete_span_p_interiorCharacter := by rw [hχα]; exact c.C.complete }
  have hTα : T.interiorCharacter = c.C.monomial := hχα
  have hFF : Ideal.span {c.C.definingEquation p} = Ideal.span {T.definingElement} := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ToricChart.definingElement; rw [hTα]; rfl
  let ψ := Ideal.quotEquivOfEq hFF
  have hψ : ∀ z : c.S, ψ (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ z := fun z => Ideal.quotEquivOfEq_mk hFF z
  have hem : ∀ q ∈ nonnegOrthant r, unitMonomial eu q = ((∏ j, c.xA (ex j) ^ (q j).toNat : c.A) : K) := by
    intro q hq
    rw [Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.MonomialSubalgebra.unitMonomial_eq_prod]
    push_cast
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [he j, ← zpow_natCast, Int.toNat_of_nonneg (hq j)]
  have hmem : ∀ q ∈ nonnegOrthant r, unitMonomial eu q ∈ c.A := fun q hq => by rw [hem q hq]; exact Subtype.prop _
  have hsub : ∀ q (hq : q ∈ nonnegOrthant r), (⟨unitMonomial eu q, hmem q hq⟩ : c.A) = ∏ j, c.xA (ex j) ^ (q j).toNat :=
    fun q hq => Subtype.ext (hem q hq)
  have hι : ∀ q : nonnegOrthant r, ψ (c.fch.ι ⟨unitMonomial eu q, hmem q q.2⟩) = Ideal.Quotient.mk _ (T.χ (Multiplicative.ofAdd q)) := by
    intro q
    rw [hsub q q.2, show T.χ (Multiplicative.ofAdd q) = _ from hχ q, ← hψ, map_prod c.fch.ι, map_prod (Ideal.Quotient.mk _)]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by rw [map_pow, map_pow, c.hx]
  have hπI : Ideal.span {(⟨unitMonomial eu α.1, hmem α.1 hint.1⟩ : c.A)} = Ideal.span {∏ i, c.xA i ^ c.C.α i} := by
    rw [hsub α.1 hint.1, hprod]
  let O : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ToricFChartOf T c.A (Ideal.span {(⟨unitMonomial eu α.1, hmem α.1 hint.1⟩ : c.A)}) :=
    { ι := ψ.toRingHom.comp c.fch.ι
      hπ := by
        rw [hπI, ← Ideal.map_map, c.fch.hπ, Ideal.map_span, Set.image_singleton, hTα]
        exact congrArg (fun z => Ideal.span {z}) (hψ _)
      modπ := fun n => by
        rw [hπI, hTα]
        refine ⟨fun z => ?_, fun x ⟨z, hz⟩ => (c.fch.modπ n).2 x ⟨z, ψ.injective (hz.trans (hψ _).symm)⟩⟩
        obtain ⟨x, y, h⟩ := (c.fch.modπ n).1 z
        refine ⟨x, y, ?_⟩
        have := congrArg ψ h
        rwa [map_sub, hψ, hψ] at this
      ch0 := fun q => ⟨_, hι q⟩ }
  refine ⟨⟨T0.toric, hint, isNoetherianRing_of_fg c.chart.1, _, fun i => (c.xA (ey i) : K), fun i => Subtype.prop _, hmem, c.S, T,
    rfl, O, hι, fun i => ?_⟩, fun l => ⟨ey l, hey l, rfl⟩⟩
  show ψ (c.fch.ι (c.xA (ey i))) = Ideal.Quotient.mk _ (T0.y i)
  rw [c.hx, hψ, hy]

theorem toroidalChartOfZariskiChart_of_flatOfFormallySmooth (hFS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatOfFormallySmoothNoetherian.{0, u}) : ToroidalChartOfZariskiChart Λ p κ red s t φ :=
  toroidalChartOfZariskiChart_of_existsToricData Λ p κ red s t φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricCoordinateSplitting.existsToricDataOfCoordinateSplitting_of_flatOfFormallySmooth p hFS)

theorem toroidalChartOfZariskiChart : ToroidalChartOfZariskiChart Λ p κ red s t φ :=
  toroidalChartOfZariskiChart_of_flatOfFormallySmooth Λ p κ red s t φ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFormallySmoothNoetherian

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
