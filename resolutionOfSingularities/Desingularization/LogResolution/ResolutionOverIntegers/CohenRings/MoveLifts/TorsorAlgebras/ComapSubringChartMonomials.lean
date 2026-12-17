import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.GradedPiecesValuation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LocalizedDoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousAdjoinInverse
import Mathlib.RingTheory.Valuation.LocalSubring
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.DominatingValuationSubalgebra
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TransitionMatrices

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension 

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_of_isUnit {R : Subalgebra k K} {x : R} (h : IsUnit x) : IsUnitIn R (x : K) := by
  obtain ⟨w, rfl⟩ := h
  refine ⟨w.1.2, fun h0 => ?_, ?_⟩
  · have : ((w.1 * w.2 : R) : K) = 1 := by rw [w.3]; rfl
    rw [Subalgebra.coe_mul, h0, zero_mul] at this
    exact zero_ne_one this
  · have : (w.1 : K) * (w.2 : K) = 1 := by rw [← Subalgebra.coe_mul, w.3]; rfl
    rw [inv_eq_of_mul_eq_one_right this]
    exact w.2.2

theorem isUnit_of_isUnitIn {R : Subalgebra k K} {x : R} (h : IsUnitIn R (x : K)) : IsUnit x :=
  isUnit_iff_exists_inv.2 ⟨⟨_, h.2.2⟩, Subtype.ext (mul_inv_cancel₀ h.2.1)⟩

end

section
variable {Λ KV Kh : Type u} [CommRing Λ] [Field KV] [Algebra Λ KV] [Field Kh] [Algebra Λ Kh]

def comapSubring (ι : KV →ₐ[Λ] Kh) (R : Subalgebra Λ Kh) : Subring KV := (R.toSubring).comap ι.toRingHom

theorem isUnit_of_isUnitIn_comapSubring (ι : KV →ₐ[Λ] Kh) (R : Subalgebra Λ Kh) (x : comapSubring ι R)
    (h : IsUnitIn R (ι (x : KV))) : IsUnit x := by
  have hx0 : (x : KV) ≠ 0 := fun h0 => h.2.1 (by rw [h0, map_zero])
  have hinv : (x : KV)⁻¹ ∈ comapSubring ι R := by
    show ι ((x : KV)⁻¹) ∈ R
    rw [map_inv₀]
    exact h.2.2
  exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩

theorem isUnitIn_of_isUnit_comapSubring (ι : KV →ₐ[Λ] Kh) (R : Subalgebra Λ Kh) (x : comapSubring ι R) (h : IsUnit x) :
    IsUnitIn R (ι (x : KV)) := by
  obtain ⟨w, rfl⟩ := h
  have e : (w.1 : KV) * (w.2 : KV) = 1 := by rw [← Subring.coe_mul, w.3]; rfl
  have h0 : (w.1 : KV) ≠ 0 := fun h0 => by rw [h0, zero_mul] at e; exact zero_ne_one e
  refine ⟨w.1.2, by rwa [map_ne_zero], ?_⟩
  rw [← map_inv₀, inv_eq_of_mul_eq_one_right e]
  exact w.2.2

theorem isLocalRing_comapSubring (ι : KV →ₐ[Λ] Kh) (R : Subalgebra Λ Kh) [IsLocalRing R] : IsLocalRing (comapSubring ι R) := by
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb hab
  let f : comapSubring ι R → R := fun x => ⟨ι (x : KV), x.2⟩
  have hf : ∀ x : comapSubring ι R, x ∈ nonunits _ → f x ∈ nonunits R := fun x hx hu =>
    hx (isUnit_of_isUnitIn_comapSubring ι R x (isUnitIn_of_isUnit hu))
  have hsum : f (a + b) = f a + f b := Subtype.ext (by simp [f])
  have := IsLocalRing.nonunits_add (hf a ha) (hf b hb)
  rw [← hsum] at this
  exact this (isUnit_of_isUnitIn (isUnitIn_of_isUnit_comapSubring ι R _ hab))

theorem eq_of_dominated_of_isNormalVariety (ι : KV →ₐ[Λ] Kh) {W : PointSpace Λ KV} (hW : IsNormalVariety W) (R : Subalgebra Λ Kh) [IsLocalRing R]
    {R₁ R₂ : Subalgebra Λ KV} (h₁ : R₁ ∈ W) (h₂ : R₂ ∈ W)
    (d₁ : (∀ x ∈ R₁, ι x ∈ R) ∧ ∀ x ∈ nonUnitsIn R₁, ι x ∈ nonUnitsIn R)
    (d₂ : (∀ x ∈ R₂, ι x ∈ R) ∧ ∀ x ∈ nonUnitsIn R₂, ι x ∈ nonUnitsIn R) : R₁ = R₂ := by
  letI := isLocalRing_comapSubring ι R
  obtain ⟨B, hB⟩ := (LocalSubring.mk (comapSubring ι R)).exists_le_valuationSubring
  obtain ⟨hle, hlh⟩ := hB
  let Oa : Subalgebra Λ KV :=
    { carrier := B
      mul_mem' := fun ha hb => B.mul_mem _ _ ha hb
      add_mem' := fun ha hb => B.add_mem _ _ ha hb
      algebraMap_mem' := fun c => hle (show ι (algebraMap Λ KV c) ∈ R by
        rw [AlgHom.commutes]; exact R.algebraMap_mem c) }
  have hval : ∀ x : KV, x ∈ Oa ∨ x⁻¹ ∈ Oa := fun x => B.mem_or_inv_mem x
  have dom : ∀ R' : Subalgebra Λ KV, ((∀ x ∈ R', ι x ∈ R) ∧ ∀ x ∈ nonUnitsIn R', ι x ∈ nonUnitsIn R) → Dominates Oa R' := by
    intro R' ⟨hm, hn⟩
    refine ⟨fun x hx => hle (hm x hx), ?_⟩
    intro x hx
    have hxR := hn x hx
    refine ⟨hle (hm x hx.1), fun hU => hxR.2 ?_⟩
    have hu : IsUnit (Subring.inclusion hle ⟨x, hm x hx.1⟩) :=
      isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, hU.2.2⟩, Subtype.ext (mul_inv_cancel₀ hU.2.1)⟩
    have hu' : IsUnit (⟨x, hm x hx.1⟩ : comapSubring ι R) := hlh.map_nonunit _ hu
    exact isUnitIn_of_isUnit_comapSubring ι R _ hu'
  exact hW.2 R₁ h₁ R₂ h₂ Oa hval (dom R₁ d₁) (dom R₂ d₂)

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
  {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
  {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t j FV} {ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t}

noncomputable abbrev chartMonomial (TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t j FV) : TD.AA := ∏ i, TD.XA i ^ TD.α i

noncomputable abbrev tiltChartMonomial (TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t j FV) : TD.AAb := ∏ i, TD.XbA i ^ TD.α i

theorem coe_chartMonomial : ((chartMonomial TD : TD.AA) : TD.Kh) = ∏ i, TD.coord i ^ TD.α i := by
  simp only [chartMonomial, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]

theorem coe_tiltChartMonomial : ((tiltChartMonomial TD : TD.AAb) : TD.Kb) = ∏ i, TD.tiltCoord i ^ TD.α i := by
  simp only [tiltChartMonomial, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas in
theorem affineRing_le_localizationAt (CD : TiltChart TD ek) {Q : Ideal TD.AA} (hQ : Q.IsPrime) (hg : CD.g ∉ Q) :
    (CD.D.R : Subalgebra Λ TD.Kh) ≤ localizationAt TD.AA Q := by
  rw [CD.hR, LocalizedDoubleChart.awayOfField_eq_away]
  refine Algebra.adjoin_le ?_
  rintro x (hx | hx)
  · exact le_localizationAt TD.AA Q hx
  · rw [Set.mem_singleton_iff.1 hx]
    exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside.inv_mem_localizationAt hg

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas in
theorem embedding_mem_affineRing (CD : TiltChart TD ek) : ∀ a ∈ CD.zc.A, TD.ι a ∈ CD.D.R := fun a ha => by
  rw [CD.P.hR]
  refine Algebra.subset_adjoin (Or.inl ?_)
  show TD.ι a ∈ CD.P.B₀
  rw [CD.P.hB₀]
  exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨⟨a, ha⟩, Set.mem_univ _, rfl⟩)))

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas in
theorem embedding_mem_localizationAt (CD : TiltChart TD ek) {Q : Ideal TD.AA} (hQ : Q.IsPrime) (hg : CD.g ∉ Q) :
    ∀ a ∈ CD.zc.A, TD.ι a ∈ localizationAt TD.AA Q := fun a ha => affineRing_le_localizationAt CD hQ hg (embedding_mem_affineRing CD a ha)

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas in
theorem exists_common_boundary_point_of_isPrime (CD₁ CD₂ : TiltChart TD ek) (Pb : Ideal TD.AAb) (hPb : Pb.IsPrime)
    (hx : tiltChartMonomial TD ∈ Pb) (h₁ : CD₁.hb ∉ Pb) (h₂ : CD₂.hb ∉ Pb) :
    ∃ Q : Ideal TD.AA, Q.IsPrime ∧
      (∀ a b, TD.residueEquiv (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b → (a ∈ Q ↔ b ∈ Pb)) ∧
      CD₁.g ∉ Q ∧ CD₂.g ∉ Q ∧ chartMonomial TD ∈ Q ∧
      ∃ R₁ : Subalgebra Λ KV, R₁ ∈ spec CD₁.zc.A ∧ R₁ ∈ spec CD₂.zc.A ∧ (1 : KV) ∉ FV.π R₁ ∧
        (∀ x ∈ R₁, TD.ι x ∈ localizationAt TD.AA Q) ∧ ∀ x ∈ nonUnitsIn R₁, TD.ι x ∈ nonUnitsIn (localizationAt TD.AA Q) := by
  obtain ⟨-, -, -, -, -, -, hpullA, -, hpullι, -, -, -, -, hXA, -⟩ := TD.clauses
  have hIb : Ideal.span {tiltChartMonomial TD} ≤ Pb := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact hx
  obtain ⟨Q, hQ, hIQ, hcorr⟩ := GradedChartCover.exists_isPrime_of_quotient_ringEquiv TD.residueEquiv Pb hPb hIb
  have hg₁ : CD₁.g ∉ Q := fun h => h₁ ((hcorr _ _ CD₁.hκ).1 h)
  have hg₂ : CD₂.g ∉ Q := fun h => h₂ ((hcorr _ _ CD₂.hκ).1 h)
  have hXQ : chartMonomial TD ∈ Q := hIQ (Ideal.subset_span rfl)
  obtain ⟨R₁, hR₁, d₁⟩ := LocalizedDoubleChart.exists_mem_spec_dominated_by_localizationAt CD₁.zc.A TD.ι hQ (embedding_mem_localizationAt CD₁ hQ hg₁)
  obtain ⟨R₂, hR₂, d₂⟩ := LocalizedDoubleChart.exists_mem_spec_dominated_by_localizationAt CD₂.zc.A TD.ι hQ (embedding_mem_localizationAt CD₂ hQ hg₂)
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isLocalRing_localizationAt (k := Λ) hQ
  have e : R₁ = R₂ := eq_of_dominated_of_isNormalVariety TD.ι FV.var (localizationAt TD.AA Q) (CD₁.zc.sub hR₁) (CD₂.zc.sub hR₂) d₁ d₂
  refine ⟨Q, hQ, hcorr, hg₁, hg₂, hXQ, R₁, hR₁, e ▸ hR₂, ?_, d₁⟩
  have hR : localizationAt TD.AA Q ∈ TD.T.F.X := by
    rw [hXA]
    exact ⟨Q, hQ, rfl⟩
  have hRb : (1 : TD.Kh) ∉ pullback TD.T.F.X TD.T.F.π (localizationAt TD.AA Q) := by
    have e2 : (∏ i, ((TD.XA i : TD.AA) : TD.Kh) ^ TD.α i) = ((chartMonomial TD : TD.AA) : TD.Kh) := coe_chartMonomial.symm
    rw [hpullA _ hR, e2, GradedChartCover.one_mem_spanIn_localizationAt_iff hQ (chartMonomial TD).2]
    exact fun h => h hXQ
  intro h1
  apply hRb
  have h1' : (1 : KV) ∈ pullback FV.X FV.π R₁ :=
    Submodule.subset_span ⟨R₁, CD₁.zc.sub hR₁, ⟨le_rfl, subset_rfl⟩, h1⟩
  rw [hpullι _ hR R₁ (CD₁.zc.sub hR₁) d₁.1 d₁.2]
  exact Submodule.subset_span ⟨1, h1', map_one _⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TransitionMatrices
