import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.LogLiftComp
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LocalSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianDeterminant
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization MvPowerSeries
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal LiesOver IsSncInvariantOpen)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.JacobianDetLowerBound (untiltNorm_eq_one_of_isUnit)
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {n₀ : ℕ} {t : Fin n₀ → Λ}

noncomputable def untiltNormHom {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) : WittVector p O →* NNReal where
  toFun := untiltNorm Vp ξ
  map_one' := untiltNorm_eq_one_of_isUnit Vp hξ isUnit_one
  map_mul' x y := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).2.1 x y

theorem isUnitIn_unitBallSubalgebra_of_seminorm_eq_one (P : UntiltPoint Vp Λ K t) {x : K} (hx : x ∈ UnitBallSubalgebra.unitBallSubalgebra P) (h : P.seminorm x = 1) : IsUnitIn (UnitBallSubalgebra.unitBallSubalgebra P) x := by
  obtain ⟨hU, h1⟩ := UnitBallSubalgebra.isUnitIn_of_seminorm_eq_one P hx.1 h
  exact ⟨hx, hU.2.1, hU.2.2, h1.le⟩

theorem isLocalSubalgebra_unitBallSubalgebra (P : UntiltPoint Vp Λ K t) : IsLocalSubalgebra (UnitBallSubalgebra.unitBallSubalgebra P) := by
  intro x hx
  rcases hx.2.lt_or_eq with hlt | heq
  · right
    have hmem : (1 - x) ∈ UnitBallSubalgebra.unitBallSubalgebra P := (UnitBallSubalgebra.unitBallSubalgebra P).sub_mem (UnitBallSubalgebra.unitBallSubalgebra P).one_mem hx
    refine isUnitIn_unitBallSubalgebra_of_seminorm_eq_one Vp P hmem (le_antisymm hmem.2 ?_)
    have e : (1 : K) = (1 - x) + x := by ring
    have := UnitBallSubalgebra.seminorm_add_le_max P hmem.1 hx.1
    rw [← e, UnitBallSubalgebra.seminorm_one] at this
    rcases le_max_iff.1 this with h | h
    · exact h
    · exact absurd h (not_le.2 hlt)
  · left
    exact isUnitIn_unitBallSubalgebra_of_seminorm_eq_one Vp P hx heq

theorem isCenter_of_dominates_unitBallSubalgebra {P : UntiltPoint Vp Λ K t} {R : Subalgebra Λ K} (hd : Dominates (UnitBallSubalgebra.unitBallSubalgebra P) R) :
    IsCenter P R := by
  refine ⟨fun f hf => (hd.1 hf).1, fun f hf => ⟨(hd.1 hf).2, ?_, ?_⟩⟩
  · intro hlt hU
    have hi : f⁻¹ ∈ UnitBallSubalgebra.unitBallSubalgebra P := hd.1 hU.2.2
    have e := UnitBallSubalgebra.seminorm_mul P (hd.1 hf).1 hi.1
    rw [mul_inv_cancel₀ hU.2.1, UnitBallSubalgebra.seminorm_one] at e
    have h3 : P.seminorm f * P.seminorm f⁻¹ ≤ P.seminorm f * 1 := mul_le_mul_of_nonneg_left hi.2 (UnitBallSubalgebra.seminorm_nonneg P f)
    linarith
  · intro hnU
    rcases (hd.1 hf).2.lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (isUnitIn_unitBallSubalgebra_of_seminorm_eq_one Vp P (hd.1 hf) heq) (hd.2 ⟨hf, hnU⟩).2

theorem seminorm_prod_coordinate_pow_lt_one_of_isChartLift {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : ZariskiChart p π U) (P : UntiltPoint Vp Λ K t)
    (j : c.S →+* WittVector p O) (τ : Fin c.n → O) (hl : IsChartLift c (AlgHom.id Λ K) P j τ) :
    ∃ hg : ((∏ i, c.xA i ^ c.C.α i : c.A) : K) ∈ P.R,
      P.seminorm ((∏ i, c.xA i ^ c.C.α i : c.A) : K) < 1 := by
  classical
  have hsa : Ideal.Quotient.mk _ (∏ i, c.C.coord i ^ c.C.α i) = c.fch.ι (∏ i, c.xA i ^ c.C.α i) := by
    rw [map_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [map_pow, map_pow, c.hx i]
  obtain ⟨hP, hη⟩ := hl.2.2 _ _ hsa
  refine ⟨hP, ?_⟩
  obtain ⟨hO, -, -, -, -, hOC, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp P.ξ P.dist
  have key : untiltNormHom Vp P.dist (j (∏ i, c.C.coord i ^ c.C.α i)) = Vp.v (∏ i, τ i ^ c.C.α i) := by
    rw [map_prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow, map_pow]
    by_cases hi : i ∈ c.C.xs
    · obtain ⟨w, hw, hjw⟩ := hl.2.1.1 i hi
      rw [hjw, map_mul]
      show (untiltNorm Vp P.ξ (WittVector.teichmuller p (τ i)) * untiltNorm Vp P.ξ w) ^ _ = _
      rw [(Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp P.ξ P.dist).1, untiltNorm_eq_one_of_isUnit Vp P.dist hw, mul_one]
    · rw [c.C.α_zero i hi]
      simp
  have h22 := hl.2.1.2.2
  rw [← key] at h22
  have hP' : ((∏ i, c.xA i ^ c.C.α i : c.A) : K) ∈ P.R := hP
  have hv : P.seminorm ((∏ i, c.xA i ^ c.C.α i : c.A) : K) = (untiltFieldNorm Vp P.ξ (P.η ⟨_, hP⟩) : ℝ) := by
    unfold UntiltPoint.seminorm
    rw [dif_pos hP']
    rfl
  rw [hv]
  have : untiltFieldNorm Vp P.ξ (P.η ⟨_, hP⟩) < 1 := by
    rw [← hη, hOC, hO]
    exact h22
  exact_mod_cast this

theorem exists_mem_spec_isCenter_one_not_mem_of_isChartLift [FaithfulSMul Λ K] {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : ZariskiChart p π U) (P : UntiltPoint Vp Λ K t)
    (j : c.S →+* WittVector p O) (τ : Fin c.n → O) (hl : IsChartLift c (AlgHom.id Λ K) P j τ) :
    ∃ R ∈ spec c.A, IsCenter P R ∧ (1 : K) ∉ π R := by
  have hAS : c.A ≤ UnitBallSubalgebra.unitBallSubalgebra P := fun a ha => ⟨(hl.1 a ha).1, (hl.1 a ha).2⟩
  obtain ⟨R, ⟨hR, hd⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.existsUnique_mem_spec_dominates (isLocalSubalgebra_unitBallSubalgebra Vp P) hAS
  have hc := isCenter_of_dominates_unitBallSubalgebra Vp hd
  refine ⟨R, hR, hc, ?_⟩
  rw [c.pi R hR]
  intro hmem
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
  obtain ⟨hgP, hglt⟩ := seminorm_prod_coordinate_pow_lt_one_of_isChartLift Vp c P j τ hl
  have hrP := hc.1 r.2
  have hr1 := (hc.2 r r.2).1
  have e : (r : K) * ((∏ i, c.xA i ^ c.C.α i : c.A) : K) = 1 := by
    simpa [Subalgebra.smul_def, smul_eq_mul] using hr
  have hm := UnitBallSubalgebra.seminorm_mul P hrP hgP
  rw [e, UnitBallSubalgebra.seminorm_one] at hm
  nlinarith [UnitBallSubalgebra.seminorm_nonneg P (r : K), UnitBallSubalgebra.seminorm_nonneg P ((∏ i, c.xA i ^ c.C.α i : c.A) : K)]

end

section

theorem card_eq_of_isPBasis {p : ℕ} [Fact p.Prime] {κ : Type*} [Field κ] [CharP κ p] {d d' : ℕ} {b : Fin d → κ}
    {b' : Fin d' → κ} (hb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p b) (hb' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p b') : d = d' := by
  have h1 := Module.finrank_eq_card_basis (Module.Basis.mk hb.1 hb.2.ge)
  have h2 := Module.finrank_eq_card_basis (Module.Basis.mk hb'.1 hb'.2.ge)
  simp only [Fintype.card_fun, Fintype.card_fin] at h1 h2
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le (h1.symm.trans h2)

theorem dimAddPDegreeEq_unique {p : ℕ} [Fact p.Prime] {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
    {R : Subalgebra Λ K} {δ δ' : ℕ} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R δ) (h' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R δ') : δ = δ' := by
  obtain ⟨_, _, d, b, hb, he⟩ := h
  obtain ⟨_, _, d', b', hb', he'⟩ := h'
  have hdd := card_eq_of_isPBasis hb hb'
  subst hdd
  have : (δ : WithBot ℕ∞) = (δ' : WithBot ℕ∞) := he.symm.trans he'
  exact_mod_cast this

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {n₀ : ℕ} (t : Fin n₀ → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

theorem exists_isChartLift_pow_dim_le_of_isJacobianNormAt (h5 : BallCoordinatesExistWithDistinguishedRelation Vp t F) (hAC : MonicPolynomialsHaveRoots Vp) (V W : PointSpace Λ K) (I : IdealSheaf Λ K)
    (hV : IsSncInvariantOpen F V) (hW : IsSncInvariantOpen F W) (hI : IsCoherentIdeal V I) (hWo : IsOpenSubspace W (normalizedBlowup V I))
    (P : UntiltPoint Vp Λ K t) (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F W) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hball : ∀ Q, InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q r.toNNReal true →
      untiltIdealNorm V I Q = untiltIdealNorm V I P)
    (a : ℝ) (ha : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.IsJacobianNormAt Vp t (frameBoundaryIdeal F) V W P a) :
    ∃ (c' : ZariskiChart p (frameBoundaryIdeal F) W) (j' : c'.S →+* WittVector p O) (τ' : Fin c'.n → O),
      IsChartLift c' (AlgHom.id Λ K) P j' τ' ∧ r ^ c'.n ≤ a := by
  obtain ⟨c, c', h, L, j', τ', J', E, hA, hσ, hlift, hJ, hE0, hEq, rfl⟩ := ha
  obtain ⟨ρ, π₀, hh, Θ, hρ, hπ, hspan, hΘ, hs⟩ :=
    h5 hAC V W I hV hW hI hWo P hP r hr0 hr1 hball c c' h L j' τ' J' E hA hσ hlift hJ hE0 hEq
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    rw [map_zero, NNReal.coe_zero] at hρ
    linarith
  have hb := valuation_pow_le_untiltNorm_jacobianDet Vp h π₀ ρ hh E Θ hπ hρ0 hE0 hΘ hs
  rw [LogCoordinateNorm.untiltNorm_eq_of_span_eq Vp hspan] at hb
  refine ⟨c', j', τ', hlift, ?_⟩
  have e1 : r ^ c'.n = ((Vp.v ρ ^ c.n : NNReal) : ℝ) := by
    rw [← h, ← hρ]; push_cast; rfl
  rw [e1]
  exact_mod_cast hb

theorem pow_le_of_isJacobianNormAt_of_dimAddPDegreeEq_le [IsLocalRing Λ] [FaithfulSMul Λ K] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e : ℕ}
    {s : Fin e → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red s t φ) (hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties Λ)
    (hRk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDimAddPDegreeEq Λ) (h5 : BallCoordinatesExistWithDistinguishedRelation Vp t F) (hAC : MonicPolynomialsHaveRoots Vp) (V W : PointSpace Λ K)
    (I : IdealSheaf Λ K) (hV : IsSncInvariantOpen F V) (hW : IsSncInvariantOpen F W) (hI : IsCoherentIdeal V I) (hWo : IsOpenSubspace W (normalizedBlowup V I))
    (P : UntiltPoint Vp Λ K t) (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F W) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hball : ∀ Q, InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q r.toNNReal true →
      untiltIdealNorm V I Q = untiltIdealNorm V I P)
    (n : ℕ) (hn : ∃ R ∈ W, IsCenter P R ∧ ∃ δ ≤ n, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R δ) (a : ℝ)
    (ha : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.IsJacobianNormAt Vp t (frameBoundaryIdeal F) V W P a) : r ^ n ≤ a := by
  obtain ⟨c', j', τ', hlift, hb⟩ := exists_isChartLift_pow_dim_le_of_isJacobianNormAt Vp t F h5 hAC V W I hV hW hI hWo P hP r hr0 hr1 hball a ha
  obtain ⟨R, hRW, hRc, δ, hδn, hδ⟩ := hn
  obtain ⟨R₀, hR₀, hc₀, h1⟩ := exists_mem_spec_isCenter_one_not_mem_of_isChartLift Vp c' P j' τ' hlift
  obtain ⟨M, hMod, hWM⟩ := hW.1
  have hvar : IsNormalVariety M := (hM.var hMod).1
  have hRR : R₀ = R := UnitBallSubalgebra.eq_of_isCenter_of_mem hvar (hWM.1 (c'.sub hR₀)) (hWM.1 hRW) hc₀ hRc
  have hp0 : (p : K) ≠ 0 := by
    rw [← map_natCast (algebraMap Λ K) p]
    intro h0
    exact hB.p_ne_zero ((FaithfulSMul.algebraMap_injective Λ K) (h0.trans (map_zero _).symm))
  have hd₀ := hRk p κ red e n₀ s t φ hB K hp0 (frameBoundaryIdeal F) W c' R₀ hR₀ h1
  rw [hRR] at hd₀
  have hδc : δ = c'.n := dimAddPDegreeEq_unique hδ hd₀
  calc r ^ n ≤ r ^ c'.n := pow_le_pow_of_le_one hr0.le hr1 (hδc ▸ hδn)
    _ ≤ a := hb

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianDeterminant
