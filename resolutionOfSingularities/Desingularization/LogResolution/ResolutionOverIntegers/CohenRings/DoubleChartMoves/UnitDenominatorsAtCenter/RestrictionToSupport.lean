import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ChartLiftTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.RestrictionExistence

noncomputable section

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ KV Kh : Type u} [CommRing Λ] [Field KV] [Algebra Λ KV] [Field Kh] [Algebra Λ Kh] {mt : ℕ} {t : Fin mt → Λ}

theorem isUnitIn_one (R : Subalgebra Λ Kh) : IsUnitIn R (1 : Kh) := ⟨R.one_mem, one_ne_zero, by simp⟩

theorem isUnitIn_mul {R : Subalgebra Λ Kh} {x y : Kh} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem eta_ne_zero_iff (Ph : UntiltPoint Vp Λ Kh t) (x : Ph.R) : Ph.η x ≠ 0 ↔ IsUnitIn Ph.R (x : Kh) := by
  rw [Ne, Ph.ker x, not_not]

def supportMaximalIdeal (Ph : UntiltPoint Vp Λ Kh t) : Ideal Ph.R := RingHom.ker Ph.η

theorem isPrime_ker (Ph : UntiltPoint Vp Λ Kh t) : (supportMaximalIdeal Ph).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one]
    intro h
    rw [supportMaximalIdeal, RingHom.mem_ker] at h
    exact (eta_ne_zero_iff Ph 1).2 (by rw [OneMemClass.coe_one]; exact isUnitIn_one _) h
  · intro x y hxy
    rw [supportMaximalIdeal, RingHom.mem_ker] at hxy ⊢
    by_contra hc
    push Not at hc
    have hu := isUnitIn_mul ((eta_ne_zero_iff Ph x).1 hc.1) ((eta_ne_zero_iff Ph y).1 hc.2)
    exact (eta_ne_zero_iff Ph (x * y)).2 (by rw [MulMemClass.coe_mul]; exact hu) hxy

theorem exists_valuationSubring_dominates (Ph : UntiltPoint Vp Λ Kh t) : ∃ B : ValuationSubring Kh, (∀ x ∈ Ph.R, x ∈ B) ∧
    ∀ x (hx : x ∈ Ph.R), Ph.η ⟨x, hx⟩ = 0 → x ∈ B.nonunits := by
  obtain ⟨B, hle, hI⟩ := Ideal.image_subset_nonunits_valuationSubring (A := Ph.R.toSubring) (supportMaximalIdeal Ph)
    (isPrime_ker Ph).ne_top
  refine ⟨B, fun x hx => hle hx, fun x hx h0 => hI ⟨⟨x, hx⟩, ?_, rfl⟩⟩
  show _ ∈ RingHom.ker Ph.η
  rw [RingHom.mem_ker]; exact h0

variable (ι : KV →ₐ[Λ] Kh) (Ph : UntiltPoint Vp Λ Kh t) (A : Subalgebra Λ KV) (hA : ∀ a ∈ A, ι a ∈ Ph.R)

def restrictToSupport : A →ₐ[Λ] Ph.R := (ι.comp A.val).codRestrict Ph.R (fun a => hA a a.2)

def vanishingPrime : Ideal A := Ideal.comap (restrictToSupport ι Ph A hA) (supportMaximalIdeal Ph)

theorem isPrime_nonunitIdeal : (vanishingPrime ι Ph A hA).IsPrime := by
  have := isPrime_ker Ph
  exact Ideal.comap_isPrime _ _

theorem mem_nonunitIdeal_iff (a : A) : a ∈ vanishingPrime ι Ph A hA ↔ ¬ IsUnitIn Ph.R (ι a) := by
  rw [vanishingPrime, Ideal.mem_comap, supportMaximalIdeal, RingHom.mem_ker]
  exact Ph.ker _

theorem isUnitIn_of_not_mem_nonunitIdeal {a : A} (ha : a ∉ vanishingPrime ι Ph A hA) : IsUnitIn Ph.R (ι a) := by
  by_contra h; exact ha ((mem_nonunitIdeal_iff ι Ph A hA a).2 h)

theorem embedding_mem_support_of_mem_localization (x : KV) (hx : x ∈ localizationAt A (vanishingPrime ι Ph A hA)) : ι x ∈ Ph.R := by
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff (isPrime_nonunitIdeal ι Ph A hA)).1 hx
  rw [map_div₀, div_eq_mul_inv]
  exact Ph.R.mul_mem (hA a a.2) (isUnitIn_of_not_mem_nonunitIdeal ι Ph A hA hb).2.2

theorem isUnitIn_localization_iff (x : KV) (hx : x ∈ localizationAt A (vanishingPrime ι Ph A hA)) :
    IsUnitIn (localizationAt A (vanishingPrime ι Ph A hA)) x ↔ IsUnitIn Ph.R (ι x) := by
  have hq := isPrime_nonunitIdeal ι Ph A hA
  constructor
  · rintro ⟨hx1, hx0, hxi⟩
    refine ⟨embedding_mem_support_of_mem_localization ι Ph A hA x hx1, (map_ne_zero ι).2 hx0, ?_⟩
    rw [← map_inv₀]; exact embedding_mem_support_of_mem_localization ι Ph A hA _ hxi
  · intro hu
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hq).1 hx
    have hb0 : (b : KV) ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.coe_ne_zero_of_not_mem hb
    have hub := isUnitIn_of_not_mem_nonunitIdeal ι Ph A hA hb
    have hea : ι (a : KV) = ι ((a : KV) / b) * ι b := by
      rw [← map_mul, div_mul_cancel₀ _ hb0]
    have hua : IsUnitIn Ph.R (ι a) := by rw [hea]; exact isUnitIn_mul hu hub
    have ha : a ∉ vanishingPrime ι Ph A hA := fun h => (mem_nonunitIdeal_iff ι Ph A hA a).1 h hua
    refine ⟨hx, ?_, ?_⟩
    · intro h0; rw [h0, map_zero] at hu; exact hu.2.1 rfl
    · rw [inv_div]; exact (mem_localizationAt_iff hq).2 ⟨b, a, ha, rfl⟩

def comapValuationSubring (B : ValuationSubring Kh) (hB : ∀ c : Λ, algebraMap Λ Kh c ∈ B) : Subalgebra Λ KV :=
  { (B.comap ι.toRingHom).toSubring with
    algebraMap_mem' := fun c => by
      show ι (algebraMap Λ KV c) ∈ B
      rw [ι.commutes]; exact hB c }

theorem mem_comapValuationSubring_iff (B : ValuationSubring Kh) (hB : ∀ c : Λ, algebraMap Λ Kh c ∈ B) (x : KV) :
    x ∈ comapValuationSubring ι B hB ↔ ι x ∈ B := Iff.rfl

theorem mem_or_inv_mem_comapValuationSubring (B : ValuationSubring Kh) (hB : ∀ c : Λ, algebraMap Λ Kh c ∈ B) (x : KV) :
    x ∈ comapValuationSubring ι B hB ∨ x⁻¹ ∈ comapValuationSubring ι B hB := by
  rw [mem_comapValuationSubring_iff, mem_comapValuationSubring_iff, map_inv₀]; exact B.mem_or_inv_mem _

theorem dominates_comapValuationSubring (B : ValuationSubring Kh) (hB : ∀ c : Λ, algebraMap Λ Kh c ∈ B) (hPB : ∀ x ∈ Ph.R, x ∈ B)
    (hnu : ∀ x (hx : x ∈ Ph.R), Ph.η ⟨x, hx⟩ = 0 → x ∈ B.nonunits) :
    Dominates (comapValuationSubring ι B hB) (localizationAt A (vanishingPrime ι Ph A hA)) := by
  refine ⟨fun x hx => hPB _ (embedding_mem_support_of_mem_localization ι Ph A hA x hx), ?_⟩
  rintro x ⟨hx, hnx⟩
  have hxR := embedding_mem_support_of_mem_localization ι Ph A hA x hx
  refine ⟨hPB _ hxR, ?_⟩
  have h0 : Ph.η ⟨ι x, hxR⟩ = 0 := by
    rw [Ph.ker]; intro hu; exact hnx ((isUnitIn_localization_iff ι Ph A hA x hx).2 hu)
  have hn := (ValuationSubring.mem_nonunits_iff_or B).1 (hnu _ hxR h0)
  rintro ⟨-, hx0, hxi⟩
  rcases hn with hn | hn
  · exact hx0 ((map_eq_zero ι).1 hn)
  · rw [mem_comapValuationSubring_iff, map_inv₀] at hxi; exact hn hxi

def restrictToLocalization : UntiltPoint Vp Λ KV t where
  ξ := Ph.ξ
  dist := Ph.dist
  R := localizationAt A (vanishingPrime ι Ph A hA)
  η := Ph.η.comp ((ι.comp (localizationAt A (vanishingPrime ι Ph A hA)).val).codRestrict Ph.R (fun x => embedding_mem_support_of_mem_localization ι Ph A hA x x.2))
  ker := fun x => by
    rw [isUnitIn_localization_iff ι Ph A hA x x.2]; exact Ph.ker ⟨ι x, embedding_mem_support_of_mem_localization ι Ph A hA x x.2⟩
  adm := fun i => (congrArg (fun z => untiltFieldNorm Vp Ph.ξ (Ph.η z)) (Subtype.ext (ι.commutes (t i)))).trans_lt (Ph.adm i)
  bdd := fun c => (congrArg (fun z => untiltFieldNorm Vp Ph.ξ (Ph.η z)) (Subtype.ext (ι.commutes c))).trans_le (Ph.bdd c)

theorem isRestriction_restrictToSubalgebra : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.IsRestriction ι Ph (restrictToLocalization ι Ph A hA) :=
  ⟨rfl, fun x hx => embedding_mem_support_of_mem_localization ι Ph A hA x hx, fun _ _ _ => rfl⟩

end

theorem embedding_mem_support_of_isChartLift {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
    {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
    {KV : Type u} [Field KV] [Algebra Λ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
    {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV} {ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t} (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) {Ph : UntiltPoint Vp Λ TD.Kh t}
    {j : CD.D.S →+* WittVector p O} (hj : CD.D.IsChartLift Vp Ph j) : ∀ a ∈ CD.zc.A, TD.ι a ∈ Ph.R := by
  obtain ⟨h, -⟩ := hj
  intro a ha
  have hB : TD.ι a ∈ CD.P.B₀ := by
    rw [CD.P.hB₀]; exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨⟨a, ha⟩, Set.mem_univ _, rfl⟩)))
  have hD : TD.ι a ∈ CD.D.R := by
    rw [CD.P.hR]; exact Algebra.subset_adjoin (Or.inl hB)
  exact h ⟨_, hD⟩

theorem existsRestriction : ExistsRestriction.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ red mt t KV _ _ l FV TD ek CD CD' Ph j j' hj hj'
  have h1 := embedding_mem_support_of_isChartLift CD hj
  have h2 := embedding_mem_support_of_isChartLift CD' hj'
  obtain ⟨B, hPB, hnu⟩ := exists_valuationSubring_dominates Ph
  have hB : ∀ c : Λ, algebraMap Λ TD.Kh c ∈ B := fun c => hPB _ (Ph.R.algebraMap_mem c)
  have hR1 : localizationAt CD.zc.A (vanishingPrime TD.ι Ph _ h1) ∈ FV.X := CD.zc.sub ⟨_, isPrime_nonunitIdeal TD.ι Ph _ h1, rfl⟩
  have hR2 : localizationAt CD'.zc.A (vanishingPrime TD.ι Ph _ h2) ∈ FV.X := CD'.zc.sub ⟨_, isPrime_nonunitIdeal TD.ι Ph _ h2, rfl⟩
  have heq := FV.var.2 _ hR1 _ hR2 (comapValuationSubring TD.ι B hB) (mem_or_inv_mem_comapValuationSubring TD.ι B hB)
    (dominates_comapValuationSubring TD.ι Ph _ h1 B hB hPB hnu) (dominates_comapValuationSubring TD.ι Ph _ h2 B hB hPB hnu)
  refine ⟨restrictToLocalization TD.ι Ph _ h1, isRestriction_restrictToSubalgebra TD.ι Ph _ h1, hR1,
    fun a ha => Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_localizationAt _ _ ha, fun a ha => ?_⟩
  show a ∈ localizationAt CD.zc.A _
  rw [heq]; exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_localizationAt _ _ ha

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.RestrictionExistence
