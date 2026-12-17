import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.LowerBoundAtUntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NeighborhoodUniformLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.AffineChartEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.Homogenization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsAdmissibleUntiltField
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.IdealNormBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.GenericLocalRingEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogDerivations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAppend
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.EquivariantResolutionOfWindows
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (PointOverResidue formIdeal pullbackAlong)
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction (evalAffineChart dehomogenize)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift (IsDualToCoordinates)
universe u

namespace LowerBound
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem exists_isDualToCoordinates (hB : FrobeniusLiftBase Λ p κ red s t φ) : ∃ D : Fin (e + m) → Derivation ℤ Λ Λ, IsDualToCoordinates s t D := by
  choose D hD using fun i => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUnique_derivation_of_isPBasisPair p Fact.out (Fin.append s t)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.isPBasisPair_append_of_frobeniusLiftBase hB) i).exists
  refine ⟨D, fun i j => ?_⟩
  rw [hD i j]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]

theorem ballGrowthGe_of_le {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O} {L : Type u} [Field L]
    [Algebra Λ L] {π : IdealSheaf Λ L} {U : PointSpace Λ L} {fI : IdealSheaf Λ L} {P : UntiltPoint V Λ L t} {c c' : ℝ}
    (h : BallGrowthGe π U fI P c) (hc : c' ≤ c) : BallGrowthGe π U fI P c' := by
  intro r hr0 hr1 ε hε
  obtain ⟨Q, hQ, hv⟩ := h r hr0 hr1 ε hε
  refine ⟨Q, hQ, lt_of_le_of_lt ?_ hv⟩
  have : (0 : ℝ) ≤ r := r.2
  nlinarith

theorem form_div_coord_pow_mem_and_toFun_eq_zero {S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t} {c : ℕ} (fd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DefiningForms S c) {j : ℕ} {H : BundledBoundaryVariety.{u} Λ p t j}
    (ym : EquivariantMapToProductAffineSpace S H) {w₀ : LocalSeminorm Λ S.K} {wH : LocalSeminorm Λ H.K} {b : Fin (S.N + 1)} (hb : IsCentredInChart S w₀ b)
    (htr : ∀ (y : S.e.η) (z : ym.η), (z : S.KY) = y → ym.ρ z ∈ wH.R → wH.v (ym.ρ z) = w₀.v (S.e.ρ y))
    (hR : ∀ i, ∃ y : ym.η, (y : S.KY) = S.s i / S.s b ∧ ym.ρ y ∈ wH.R) (k : Fin c)
    (y : ym.η) (hy : (y : S.KY) = MvPolynomial.aeval S.s (fd.P k) / S.s b ^ fd.d) :
    ym.ρ y ∈ wH.R ∧ wH.v (ym.ρ y) = 0 := by
  choose yR hyR hρR using hR
  have hdiv : MvPolynomial.aeval S.s (fd.P k) / S.s b ^ fd.d = MvPolynomial.aeval (fun i => S.s i / S.s b) (fd.P k) :=
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AffineChartEvaluation.aeval_div_eq_div_pow_of_isHomogeneous S.s (S.s b) (fd.hom k)).symm
  have hyeq : y = MvPolynomial.aeval yR (fd.P k) := by
    apply Subtype.ext
    have := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.IdealNormLowerBound.aeval_algHom_comp_eq (R := Λ) (A := ym.η) (B := S.KY) ym.η.val yR (fd.P k)
    simp only [Subalgebra.coe_val] at this
    rw [← this, hy, hdiv]; simp only [hyR]
  have hmem : ym.ρ y ∈ wH.R := by
    rw [hyeq, ← Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.IdealNormLowerBound.aeval_algHom_comp_eq (R := Λ) (A := ym.η) (B := H.K) ym.ρ yR (fd.P k)]
    exact Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.IdealNormLowerBound.aeval_mem_subalgebra wH.R _ hρR _
  refine ⟨hmem, ?_⟩
  have hy' : (y : S.KY) = Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.evalAffineChart S.s b (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) := by
    rw [hy, hdiv, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AffineChartEvaluation.eval_dehomogenize_eq_aeval_div S.s b (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AffineChartEvaluation.coordinates_ne_zero S b)]
  rw [htr ⟨_, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AffineChartEvaluation.evalAffineChart_mem_chart S hb (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k))⟩ y hy' hmem]
  have h0 : S.e.ρ ⟨Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.evalAffineChart S.s b (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AffineChartEvaluation.evalAffineChart_mem_chart S hb _⟩ = 0 := by
    apply fd.onX k
    show Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.evalAffineChart S.s b (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) ∈ formIdeal S.s fd.d (fd.P k) S.e.η
    rw [← hy', hy]
    refine Submodule.subset_span ⟨b, fun i => ?_, rfl⟩
    obtain ⟨R, -, -, hR⟩ := hb; obtain ⟨y, hy, -⟩ := hR i; rw [← hy]; exact y.2
  rw [h0]
  exact (w₀.supp 0 (Subalgebra.zero_mem _)).2 (fun h => h.2.1 rfl)

end LowerBound

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.EquivariantResolutionOfWindows.LowerBound in
theorem pullbackFormIdealLowerBound_of_lowerBoundAtUntiltPoint (hCF : FormIdealNormContinuous Λ p κ red s t φ) (hCG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ExistsUnitJacobianMinor Λ p κ red s t φ)
    (hCC : ExistsCentredChart Λ p κ red s t φ) (hCS : SupportInChartOfCentred Λ p κ red s t φ)
    (hJC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ExistsUniformCokernelBound Λ p κ red s t φ) (hOf : SeminormPointLiftsToUntiltPoint Λ t κ p) (hUF : ExistsAdmissibleUntiltField.{u} p)
    (hPF : PullbackFormIdealPrincipal Λ p κ red s t φ) (hPB : LiftPointProperties Λ p κ red s t φ) (hLN : LiftsNonempty Λ p κ red s t φ)
    (hPL : LowerBoundAtUntiltPoint Λ p κ red s t φ) : PullbackFormIdealLowerBound Λ p κ red s t φ := by
  intro hB S c fd XT j hj H ym xm C hSt
  have := hB.isDomain
  have := hB.noeth
  have := hB.charZero
  obtain ⟨D, hD⟩ := exists_isDualToCoordinates hB
  obtain ⟨C', hC'C, hC'N, δ₀, hδ0, hδ1, hCB⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.UniformLowerBound.exists_subset_nbhd_uniform_lower_bound hCF hCG hCC hCS hB D hD S fd C hSt.1
  choose a' ha' using hJC hB S c fd XT j H ym xm C hSt
  obtain ⟨m₀, hm₀⟩ := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.IdealNormLowerBound.exists_exp_neg_nat_lt hδ0
  set A := Finset.univ.sup a'
  obtain ⟨b0, hb0, hCB0⟩ := hCB S.w hC'N.2.1
  obtain ⟨w'0, hw'0⟩ := hLN hB S XT j S.w S.hw
  obtain ⟨wH0, hwH0, hOE0, -⟩ := hSt.2.2.2.2.2.2.2.2.2 S.w (hC'C hC'N.2.1) w'0 hw'0
  obtain ⟨O, i1, i2, i3, V, hU⟩ := hUF Λ κ red s t φ hB
  obtain ⟨hπ0, h10, ⟨x0, hx0, hxc0⟩, -, hch0⟩ :=
    hPB hB S c fd XT j H ym xm C hSt S.w (hC'C hC'N.2.1) w'0 hw'0 wH0 hwH0 hOE0
  have hXX : IsOpenSubspace H.F.X H.F.X := ⟨subset_rfl, fun _ hR => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB).pt H.F.var hR⟩
  have hle : ∀ f ∈ H.F.π x0, wH0.v f ≤ idealNorm H.F.X H.F.π wH0 := fun f hf => by
    obtain ⟨hsub, -, T, hT, ⟨g, hgT, -⟩, e⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB).at_pt hXX H.F.idl hx0
    have hTR : T ⊆ x0 := fun x hx => hsub (by rw [e]; exact Submodule.subset_span hx)
    exact ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB).norm H.F.var hx0 hxc0 hT ⟨g, hgT⟩ hTR e).2 f hf
  have hlt : ∀ f ∈ H.F.π x0, wH0.v f < 1 := fun f hf => by
    refine lt_of_le_of_lt (hle f hf) ?_
    rw [hπ0, S.hw.2]; exact Real.exp_lt_one_iff.2 (by norm_num)
  have hvp : wH0.v (p : H.K) < 1 := by
    have hpp := H.F.pπ x0 hx0
    rw [H.pe] at hpp
    exact hlt _ hpp
  have hvt : ∀ i, wH0.v (algebraMap Λ H.K (t i)) < 1 := fun i => hlt _ (H.boundaryContainsParameters x0 hx0 i)
  obtain ⟨P0, hP0⟩ := hOf H.K O V hU.1 hU.2.1 j H.F H.pe wH0 ⟨hwH0, h10, x0, hx0, hxc0⟩ hvp hvt
  obtain ⟨z0, hz0, hz0ne, -⟩ := hPL hB D hD S c fd XT j hj H ym xm C hSt δ₀ hδ0 hδ1 b0 (a' b0) (ha' b0) S.w
    (hC'C hC'N.2.1) hb0 hCB0 w'0 hw'0 wH0 hwH0 hOE0 O V hU P0 hP0
  have hNV : ∃ a, (∀ i, S.s i / S.s a ∈ ym.η) ∧ ∃ y : ym.η,
      (y : S.KY) = MvPolynomial.aeval S.s (fd.P ⟨j, hj⟩) / S.s a ^ fd.d ∧ ym.ρ y ≠ 0 := by
    refine ⟨b0, fun i => ?_, z0, hz0, hz0ne⟩
    obtain ⟨y, hy, -⟩ := hch0 b0 hb0 x0 hx0 hxc0 i
    rw [← hy]; exact y.2
  obtain ⟨hIdl, hInv, hcov, hgen⟩ := hPF hB S H ym fd.d (fd.P ⟨j, hj⟩) (fd.hom _) hNV
  refine ⟨hIdl, hInv, fun R hR => ?_, C', hC'C, hC'N, A + 1 + m₀, ?_⟩
  · obtain ⟨a, ha⟩ := hcov R hR
    obtain ⟨y, -, hy0, hgenR⟩ := hgen R hR a ha
    exact ⟨_, hy0, hgenR⟩
  intro w₀ hw₀ w' hw' wH hwH hOE
  obtain ⟨hπ, h1, hcen, htr, hch⟩ := hPB hB S c fd XT j H ym xm C hSt w₀ (hC'C hw₀) w' hw' wH hwH hOE
  obtain ⟨b, hb, hCBb⟩ := hCB w₀ hw₀
  have hL := hSt.1.1 (hC'C hw₀)
  obtain ⟨x, hx, hxc⟩ := hcen
  have hchR : ∀ i, ∃ y : ym.η, (y : S.KY) = S.s i / S.s b ∧ ym.ρ y ∈ wH.R := fun i => by
    obtain ⟨y, hy, hyx⟩ := hch b hb x hx hxc i; exact ⟨y, hy, hxc.1 hyx⟩
  refine ⟨hπ, hwH, h1, ⟨x, hx, hxc⟩, ?_, ?_⟩
  · intro g hg
    obtain ⟨y, hy, -, hgenR⟩ := hgen wH.R hwH b hchR
    obtain ⟨hmem, hv0⟩ := form_div_coord_pow_mem_and_toFun_eq_zero fd ym hb htr hchR ⟨j, hj⟩ y hy
    change g ∈ pullbackAlong S.FY.X ym.η ym.ρ (formIdeal S.s fd.d (fd.P ⟨j, hj⟩)) wH.R at hg
    rw [hgenR] at hg
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hg
    change wH.v ((r : H.K) * ym.ρ y) = 0
    rw [wH.mul _ r.2 _ hmem, hv0, mul_zero]
  · intro O' _ _ _ V' hU' P hP
    obtain ⟨z, hz, -, hEll⟩ := hPL hB D hD S c fd XT j hj H ym xm C hSt δ₀ hδ0 hδ1 b (a' b) (ha' b) w₀ (hC'C hw₀)
      hb hCBb w' hw' wH hwH hOE O' V' hU' P hP
    refine ballGrowthGe_of_le (hEll _ (fun R hR hRc => ?_)) ?_
    · obtain ⟨y, hy, -, hgenR⟩ := hgen R hR b hRc
      have : y = z := Subtype.ext (hy.trans hz.symm)
      rw [← this]; exact hgenR
    · rw [hπ, hL.2]
      have hab : a' b ≤ A := Finset.le_sup (f := a') (Finset.mem_univ b)
      have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      have he0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
      have h2 : Real.exp (-1) ^ (A + 1) ≤ Real.exp (-1) ^ (a' b + 1) := pow_le_pow_of_le_one he0 he1 (by omega)
      have h3 : Real.exp (-1) ^ m₀ ≤ δ₀ := by
        rw [← Real.exp_nat_mul]; refine le_of_lt (lt_of_eq_of_lt ?_ hm₀); ring_nf
      rw [pow_add]
      calc Real.exp (-1) ^ (A + 1) * Real.exp (-1) ^ m₀ ≤ Real.exp (-1) ^ (a' b + 1) * δ₀ :=
            mul_le_mul h2 h3 (pow_nonneg he0 _) (pow_nonneg he0 _)
        _ = _ := rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.EquivariantResolutionOfWindows
