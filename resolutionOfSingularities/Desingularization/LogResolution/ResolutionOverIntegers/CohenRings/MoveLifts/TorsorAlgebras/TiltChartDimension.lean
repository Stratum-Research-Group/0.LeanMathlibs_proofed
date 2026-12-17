import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartEtaleSeparable
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasis
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace ChartDimension

theorem deltaAt_add_trdeg_of_mem_pullback {Λ κ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] [Field K] [Algebra Λ K]
    [FaithfulSMul Λ K] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : FrobeniusLiftBase Λ p κ red s t φ) {W : PointSpace Λ K} {J : IdealSheaf Λ K} {A R : Subalgebra Λ K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A)
    (hR : R ∈ spec A) (h1 : (1 : K) ∉ pullback W J R) (hp : (p : K) ∈ pullback W J R)
    (ht : ∀ i, algebraMap Λ K (t i) ∈ pullback W J R) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R (m + 1 + (Algebra.trdeg Λ K).toNat + e) := by
  have hall : ∀ x ∈ IsLocalRing.maximalIdeal Λ,
      algebraMap Λ K x ∈ Submodule.span R {f | ∃ R' ∈ W, Dominates R R' ∧ f ∈ J R'} := by
    intro x hx
    rw [hB.maxl] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl | ⟨i, rfl⟩
      · rw [map_natCast]; exact hp
      · exact ht i
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
    | smul a y _ h =>
      rw [smul_eq_mul, map_mul]
      exact Submodule.smul_mem _ (⟨_, R.algebraMap_mem a⟩ : R) h
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.dimAddPDegreeEq_of_isChartPoint_over_closedPoint hB K R ⟨A, hA, hR⟩ fun x hx hu => h1 ?_
  have := Submodule.smul_mem _ (⟨_, hu.2.2⟩ : R) (hall x hx)
  rwa [Subalgebra.smul_def, smul_eq_mul, show ((⟨_, hu.2.2⟩ : R) : K) * algebraMap Λ K x = 1 from
    inv_mul_cancel₀ hu.2.1] at this

theorem card_eq_of_isPBasis {κ : Type*} [Field κ] [CharP κ p] {d d' : ℕ} {b : Fin d → κ}
    {b' : Fin d' → κ} (hb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p b) (hb' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p b') : d = d' := by
  have h1 := Module.finrank_eq_card_basis (Module.Basis.mk hb.1 hb.2.ge)
  have h2 := Module.finrank_eq_card_basis (Module.Basis.mk hb'.1 hb'.2.ge)
  simp only [Fintype.card_fun, Fintype.card_fin] at h1 h2
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le (h1.symm.trans h2)

end ChartDimension

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartDimension in
theorem tiltChartDim (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] :
    TiltChartDimsEqOfCenterRank Vp Λ kb := by
  intro red mt t KV _ _ _ j FV TD ek hExistsWittBase hp hsc hrank CD CD'
  obtain ⟨_, _, e, s, φ, hB⟩ := hExistsWittBase
  have hp0 : (p : KV) ≠ 0 := fun h => hB.p_ne_zero
    (FaithfulSMul.algebraMap_injective Λ KV (by rw [map_natCast, map_zero]; exact h))
  have hδ : ∀ c : TiltChart TD ek, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p c.R0 (mt + 1 + (Algebra.trdeg Λ KV).toNat + e) := by
    intro c
    have hX : c.R0 ∈ FV.X := c.zc.sub c.R0_mem
    have hpull : ∀ f ∈ FV.π c.R0, f ∈ pullback FV.X FV.π c.R0 := fun f hf =>
      Submodule.subset_span ⟨c.R0, hX, ⟨le_rfl, fun _ h => h⟩, hf⟩
    exact deltaAt_add_trdeg_of_mem_pullback hB c.zc.chart c.R0_mem c.R0_bd (hpull _ (hp ▸ FV.pπ c.R0 hX)) fun i => hpull _ (hsc c.R0 hX i)
  have hn := hrank p kb red e mt s t φ hB KV hp0 (pullback FV.X FV.π) FV.X CD.zc CD.R0 CD.R0_mem CD.R0_bd
  have hn' := hrank p kb red e mt s t φ hB KV hp0 (pullback FV.X FV.π) FV.X CD'.zc CD'.R0 CD'.R0_mem CD'.R0_bd
  have hnn : CD.zc.n = CD'.zc.n :=
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.DepthDimension.dimAddPDegreeEq_unique hn (hδ CD)).trans (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.DepthDimension.dimAddPDegreeEq_unique hn' (hδ CD')).symm
  refine ⟨hnn, ?_⟩
  have : CharP TD.Kb p := charP_of_injective_algebraMap (algebraMap kb TD.Kb).injective p
  have hq : ringExpChar kb = p := ringExpChar.eq kb p
  have h2 := (EtaleSeparableCoordinates.coord_etale_and_separable CD).2
  have h2' := (EtaleSeparableCoordinates.coord_etale_and_separable CD').2
  unfold MixedCoordsIsPBasis at h2 h2'
  rw [hq] at h2 h2'
  have hc := card_eq_of_isPBasis ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.isPBasis_iff_isPBasisOfRing _).2 h2) ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.isPBasis_iff_isPBasisOfRing _).2 h2')
  change TD.r + (CD.zc.n + CD.P.e) = TD.r + (CD'.zc.n + CD'.P.e) at hc
  omega

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
