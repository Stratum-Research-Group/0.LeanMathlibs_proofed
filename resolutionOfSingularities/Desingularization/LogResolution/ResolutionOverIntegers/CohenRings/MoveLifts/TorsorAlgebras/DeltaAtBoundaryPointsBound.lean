import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.DeltaAtBoundaryPoints
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace DimensionPDegree

theorem one_le_of_dimAddPDegreeEq {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {p : ℕ} [Fact p.Prime]
    {R : Subalgebra Λ K} {S : Set K} {m : K} {r₀ δ : ℕ} (hm : m ≠ 0) (hmR : m ∈ R)
    (hS : S = spanIn R {m ^ r₀}) (h1 : (1 : K) ∉ S) (hδ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R δ) : 1 ≤ δ := by
  obtain ⟨_, _, d, _, _, hdim⟩ := hδ
  by_contra hlt
  have hδ0 : δ = 0 := by omega
  subst hδ0
  have hR0 : ringKrullDim R ≤ ((0 : ℕ) : WithBot ℕ∞) := by
    have hd : (0 : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by exact_mod_cast Nat.zero_le d
    calc ringKrullDim R ≤ ringKrullDim R + d := le_add_of_nonneg_right hd
      _ = ((0 : ℕ) : WithBot ℕ∞) := hdim
  haveI : Ring.KrullDimLE 0 R := (Ring.krullDimLE_iff).2 hR0
  have hfield : IsField R := Ring.KrullDimLE.isField_of_isDomain
  have hne : (⟨m, hmR⟩ : R) ≠ 0 := fun h => hm (congrArg Subtype.val h)
  obtain ⟨b, hb⟩ := hfield.mul_inv_cancel hne
  have hbK : m * (b : K) = 1 := congrArg Subtype.val hb
  apply h1
  rw [hS]
  show (1 : K) ∈ (Submodule.span R ({m ^ r₀} : Set K) : Set K)
  have heq : ((b ^ r₀ : R) : K) * m ^ r₀ = 1 := by
    rw [SubmonoidClass.coe_pow, ← mul_pow, mul_comm, hbK, one_pow]
  refine (Submodule.mem_span_singleton).2 ⟨b ^ r₀, ?_⟩
  first
    | exact heq
    | simpa [Subalgebra.smul_def] using heq

end DimensionPDegree

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem two_le_of_existsDeltaAtBoundaryPoints (Vp : PerfectCompleteValuation p O) {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    (hΔ : ExistsDeltaAtBoundaryPoints p Λ κ) (red : Λ →+* κ) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV]
    [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ)
    (hred : HasWittBaseOver p red t) (hprem : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.WindowPremises κ t Vp F)
    (hwin : WindowHypotheses (p := p) F (fun _ => True) V Tv r₀) (hconn : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.IsBoundaryNonemptyConnected F V) : 2 ≤ r₀ := by
  obtain ⟨⟨R, hRV, hbd⟩, -⟩ := hconn
  obtain ⟨δ, hδ⟩ := hΔ red t F V Tv r₀ hred hprem.1 hprem.2.1 hwin R hRV hbd
  obtain ⟨-, -, -, -, -, hIM, hpow, hrad⟩ := hwin
  obtain ⟨mm, ⟨hmR, hm0, -⟩, hT⟩ := hIM.2.2 R hRV
  have hπ := hpow R hRV mm hT
  have h1 := DimensionPDegree.one_le_of_dimAddPDegreeEq hm0 hmR hπ hbd hδ
  have h2 := hrad R hRV hbd δ hδ
  omega

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
