import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricRefinementOfBallProperty
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionReduction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.CorankInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOverFieldDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
noncomputable section
open IntermediateField
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BoundedMonomialSums
namespace BackwardStability
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics hiding ExistsStableToricRefinement
namespace HahnEmbedding
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics hiding ExistsStableToricRefinement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility hiding output_of_hasBallProperty
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem backOut_of_hasBallProperty (hB : IsLargeExtension k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hp : p.Prime) (hch : normValuation Ω (p : Ω) < 1)
    (hD : ExistsDynamics (X := X) (Y := Y)) (hS : ExistsSpecializationWithCharts (X := X) (Y := Y)) (hT : ExistsToricRefinementStable (X := X) (Y := Y))
    (hC2 : ExistsMonomialChartOverGaussExtension (X := X) (Y := Y)) (hGaussTuples : GaussTuplesOfGaussBase (X := X) (Y := Y))
    (hGI : ∀ Z : LaterGaussExtension Y, IsGenericParameter Z (identityPoint Z) (baseParam Y)) (hChartPointsExtend : ChartPointsExtendToHenselization k Ω) (hTP : PointsExtendToToricRefinement k Ω) (hStabilityProperties : StabilityProperties k Ω)
    (hP1 : ExistsProductChartSamePi k Ω) (hRankOneValuedFunctionField : IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K)) (hGK : IsGaussTuple (normValuation Ω) K.val a 1)
    (Z : LaterGaussExtension Y) (hOK : Z.HasBallProperty) (j : Fin Z.m) (hj : Z.r j = Y.ru) (J : Set (Fin n)) (A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hA₂ : IsAffineModel (normValuation Ω) K A₂)
    (hC₂A : (X.C₂.R : Set Ω) = localizationAtCenter (normValuation Ω) A₂)
    (hJ : ∀ t ∈ J, ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧
      (∀ f ∈ adjoinParams Y.Q.fieldRange (Fin.append a Y.c), g f = (Y.FF₁ t).g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
      IsStable Z.R₁ (Fin.append a Y.c) g)
    (hΘp : ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧
      (∀ f ∈ adjoinParams Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
      IsStable Z.R₁ (Fin.append a Y.c) g)
    (hTor : ∀ g, IsNormPreservingTorusAction (Set.range fun f : K => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) a g →
      IsStable Z.R₁ a g)
    (Ψ : Finset Ω) (hΨ : ∀ ψ ∈ Ψ, ∃ (μ : Ω) (e₀ : ℤ) (e : Fin Z.m → ℤ), X.C₂.IsMonomial μ ∧ ψ = μ * Y.u ^ e₀ * laurentMonomial Z.b e) :
    Z.HasDescendedChart J A₂ Ψ := by
  classical
  have hw := isGround_of_isLargeExtension hB
  have hMonomialProperties := ValuationCharts.GroundFields.monomialProperties (k := k) (Ω := Ω) (w := normValuation Ω) hw
  obtain ⟨hGa, hGb, -, -, hGac, hGbc, hGv⟩ := hGaussTuples Z hGK
  obtain ⟨C₂', A₂', ⟨hA₂'aff, hA₂'c, hden2, hmono2, hmonov, hν, hle2⟩, hxs, hZ₁, -⟩ :=
    hC2 Z hB ‹_› ‹_› ‹_› hGv A₂ hA₂ hC₂A ∅
  let qx : Fin C₂'.r → Ω := fun i => Z.Qb ⟨C₂'.x i, mem_field_of_mem_ring C₂' (C₂'.x_mem i).1⟩
  have hqx3 : ∀ i, Z.R₁.IsMonomial (qx i) ∧ ‖qx i‖ < 1 ∧ ‖qx i‖ = ‖C₂'.x i‖ := fun i => by
    obtain ⟨γ, e, α, β, hγ, he, he1, hxe⟩ := hxs i
    exact isMonomial_extensionEmbedding_and_norm_lt_one Z _ γ hγ e α β he he1 hxe (normValuation_lt_one_iff.1 (C₂'.x_mem i).2)
  have hqx : ∀ i, Z.R₁.IsMonomial (qx i) ∧ ‖qx i‖ < 1 := fun i => ⟨(hqx3 i).1, (hqx3 i).2.1⟩
  let x0' : adjoinParams (adjoinParams K ![Y.u]) Z.b := ⟨C₂'.x0, mem_field_of_mem_ring C₂' C₂'.x0_mem.1⟩
  have hprodQ : Z.Qb x0' * ∏ i, qx i = algebraMap k Ω C₂'.π := by
    have h : x0' * ∏ i, (⟨C₂'.x i, mem_field_of_mem_ring C₂' (C₂'.x_mem i).1⟩ : adjoinParams (adjoinParams K ![Y.u]) Z.b) =
        algebraMap k _ C₂'.π := Subtype.ext (by push_cast; exact C₂'.prod_eq)
    have := congrArg Z.Qb h
    rwa [map_mul, map_prod, AlgHom.commutes] at this
  have hqne : ∀ i, qx i ≠ 0 := fun i h0 => by
    have := (hqx3 i).2.2; rw [h0, norm_zero] at this
    exact C₂'.valIndep.1 i (norm_eq_zero.1 this.symm)
  have hPq : (∏ i, qx i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hqne i
  have hqx0M : Z.R₁.IsMonomial (Z.Qb x0') := by
    have e1 : Z.Qb x0' = algebraMap k Ω C₂'.π * (∏ i, qx i) ^ (-1 : ℤ) := by
      rw [← hprodQ, zpow_neg_one, mul_inv_cancel_right₀ hPq]
    have hπm : Z.R₁.IsMonomial (algebraMap k Ω C₂'.π) := ⟨C₂'.π, C₂'.pi_ne, 1, Z.R₁.R.one_mem, map_one _, 0, by simp⟩
    rw [e1]; exact hπm.mul ((ValuationChart.IsMonomial.prod _ fun i _ => (hqx i).1).zpow _)
  have hqx0n : ‖Z.Qb x0'‖ < 1 := by
    have hx0n : ‖C₂'.x0‖ < 1 := normValuation_lt_one_iff.1 C₂'.x0_mem.2
    have hP : ‖∏ i, qx i‖ = ‖∏ i, C₂'.x i‖ := by
      rw [norm_prod, norm_prod]; exact Finset.prod_congr rfl fun i _ => (hqx3 i).2.2
    have hPx : ‖∏ i, C₂'.x i‖ ≠ 0 := norm_ne_zero_iff.2 (Finset.prod_ne_zero_iff.2 fun i _ => C₂'.valIndep.1 i)
    have h1 := congrArg norm hprodQ
    have h2 := congrArg norm C₂'.prod_eq
    rw [norm_mul, hP] at h1
    rw [norm_mul] at h2
    have : ‖Z.Qb x0'‖ = ‖C₂'.x0‖ := mul_right_cancel₀ hPx (h1.trans h2.symm)
    rw [this]; exact hx0n
  have hmv1 : ∀ i, Z.R₁.IsMonomial (allVars Z i) := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Z.mono.1
    · exact Z.mono.2 j
  let Ψ₁ : Finset Ω := Finset.univ.image (allVars Z) ∪ Finset.univ.image qx ∪ {Z.Qb x0'}
  have hΨ₁ : ∀ ψ ∈ Ψ₁, Z.R₁.IsMonomial ψ := by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with h | h
    · rcases Finset.mem_union.1 h with h | h
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact hmv1 i
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact (hqx i).1
    · rw [Finset.mem_singleton.1 h]; exact hqx0M
  obtain ⟨R₁', hT1, hSees1⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.exists_isToricRefinement_isAdaptedMonomial hw Z.R₁ Ψ₁ hΨ₁
  have hLE1 := hT1.1
  have hden1 : R₁'.HasMonomialDenominatorsOver (((Z.A₁ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert Y.u (Set.range Z.b))).comap
      ((adjoinParams (adjoinParams K ![Y.u]) Z.b).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Z.Qb)) :=
    hasMonomialDenominatorsOver_trans R₁' hLE1.1 (fun g hg => by
      obtain ⟨m, hm, hmM, hgm⟩ := Z.den.2 g hg
      exact ⟨m, hm, isMonomial_of_isRefinedBy hLE1 hmM, hgm⟩) (Z.den.1.trans hLE1.1.1)
  have hmono1 : R₁'.IsMonomial Y.u ∧ ∀ i, R₁'.IsMonomial (Z.b i) :=
    ⟨isMonomial_of_isRefinedBy hLE1 Z.mono.1, fun i => isMonomial_of_isRefinedBy hLE1 (Z.mono.2 i)⟩
  have habove1 : ∀ f : adjoinParams (adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ X.C₃.R → Z.Qb f ∈ R₁'.R ∧
      (‖(f : Ω)‖ < 1 → R₁'.IsGroundMaximalIdealMultiple (Z.Qb f)) ∧ (X.C₃.IsMonomial f → R₁'.IsMonomial (Z.Qb f)) := fun f hf => by
    obtain ⟨h1, h2, h3⟩ := Z.above f hf
    exact ⟨hLE1.1.1 h1, fun h => ((hMonomialProperties _ Z.R₁).2 R₁' hLE1).1 _ (h2 h), fun h => isMonomial_of_isRefinedBy hLE1 (h3 h)⟩
  have hnu1 : ∀ f : adjoinParams (adjoinParams K ![Y.u]) Z.b, (f : Ω) = ((X.ν₃ : K) : Ω) / Y.u → R₁'.IsGroundMaximalIdealMultiple (Z.Qb f) :=
    fun f hf => ((hMonomialProperties _ Z.R₁).2 R₁' hLE1).1 _ (Z.nu f hf)
  have fixv : ∀ {L : IntermediateField k Ω} {M : ℕ} {v : Fin M → Ω} (Φ : ParameterFamily L v) (g : Ω ≃ₐ[k] Ω),
      (∀ f ∈ adjoinParams L v, g f = Φ.g f) → ∀ i, g (v i) = v i := fun Φ g hg i => by
    rw [hg _ ((le_sup_right : adjoin k (Set.range _) ≤ _) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)), Φ.map_param i]
  have hΘp' : ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧
      (∀ f ∈ adjoinParams Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
      IsStable R₁' (Fin.append a Y.c) g := by
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hΘp
    exact ⟨g, hg1, hg2, hg3, (hStabilityProperties _ Z.R₁ _ _ g hGbc hg1 (fixv Y.Θp g hg2)).2.1 R₁' hT1 hg4⟩
  have hJ' : ∀ t ∈ J, ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧
      (∀ f ∈ adjoinParams Y.Q.fieldRange (Fin.append a Y.c), g f = (Y.FF₁ t).g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
      IsStable R₁' (Fin.append a Y.c) g := by
    intro t ht
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hJ t ht
    exact ⟨g, hg1, hg2, hg3, (hStabilityProperties _ Z.R₁ _ _ g hGbc hg1 (fixv (Y.FF₁ t) g hg2)).2.1 R₁' hT1 hg4⟩
  have hTor' : ∀ g, IsNormPreservingTorusAction (Set.range fun f : K => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) a g →
      IsStable R₁' a g := fun g hg => (hStabilityProperties _ Z.R₁ _ a g hGb hg.1 hg.2.1).2.1 R₁' hT1 (hTor g hg)
  let Z' : LaterGaussExtension Y := withChartOne Z R₁' hden1 hmono1 habove1 hnu1
  have hOK' : Z'.HasBallProperty := ballCondition_withChart hTP hP1 hB Z hGb R₁' hT1 hden1 hmono1 habove1 hnu1 hOK
  obtain ⟨D, hLev, hΘ, hΘi, hCl, hE0, hE1, hGen, hb1, hsm, hti⟩ := hD Z' hB ‹_› ‹_› ‹_› hOK' hGa hGb hΘp'
  have hIFv : ∀ i, R₁'.IsGroundMaximalIdealMultiple (allVars Z i) := fun i =>
    (hSees1 _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))).2.2
      (normValuation_lt_one_iff.2 (norm_variables_lt_one Z i))
  have hIFq : ∀ i (f : adjoinParams (adjoinParams K ![Y.u]) Z.b), (f : Ω) = C₂'.x i → R₁'.IsGroundMaximalIdealMultiple (Z.Qb f) := fun i f hf => by
    have e : f = ⟨C₂'.x i, mem_field_of_mem_ring C₂' (C₂'.x_mem i).1⟩ := Subtype.ext hf
    rw [e]
    exact (hSees1 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))).2.2
      (normValuation_lt_one_iff.2 (hqx i).2)
  have hIFx0 : ∀ f : adjoinParams (adjoinParams K ![Y.u]) Z.b, (f : Ω) = C₂'.x0 → R₁'.IsGroundMaximalIdealMultiple (Z.Qb f) := fun f hf => by
    have e : f = x0' := Subtype.ext hf
    rw [e]
    exact (hSees1 _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))).2.2 (normValuation_lt_one_iff.2 hqx0n)
  obtain ⟨ϑ, A₁', C', -, -, hA₁'aff, -, -, hϑA, hA₂C', hfx0, hfx, hfy, hdenC', hxrat, hballC'⟩ :=
    hS Z' j hj D hLev hΘ hΘi hCl hE0 hE1 hGen hb1 hsm hti hB ‹_› ‹_› ‹_› hIFv hΘp' hGac hGbc hRankOneValuedFunctionField A₂ hA₂ hC₂A
      C₂' A₂' hA₂'aff hA₂'c hden2 hle2 hmono2 hmonov hν hIFq hIFx0 hxs hZ₁
  obtain ⟨C₀, hC₀den, hC₂'LE, hlh, hr, hxr⟩ := ChartHenselizationProperties.chartDescendsAlongEmbedding hw (adjoinParams (adjoinParams K ![Y.u]) Z.b) A₁' A₂' C₂' ϑ C'
    hA₁'aff hA₂'aff hA₂'c hϑA hA₂C' ⟨hfx0, hfx, hfy⟩ hdenC'
    (fun i => by obtain ⟨γ, hγ, e, h1, h2⟩ := hxrat i; exact ⟨γ, hγ, e, h1, NNReal.eq (by simpa using h2)⟩)
  have hBall0 : DomainEqUnitBall Z' D C₀ := domainEqUnitBall_of_localHenselization_eq Z' D C₀ C' hlh hr hxr hballC'
  have hC'0 : C₂'.R ≤ C₀.R := hC₂'LE.1.1
  have hmono20 : ∀ {f}, C₂'.IsMonomial f → C₀.IsMonomial f := fun h => isMonomial_of_isRefinedBy hC₂'LE h
  have hvars0 : ∀ i, allVars Z i ∈ C₀.R := fun i =>
    hC'0 (hden2.1 ((le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) _ ≤ A₂ ⊔ _) (Algebra.subset_adjoin ⟨i, rfl⟩)))
  have hden20 : C₀.HasMonomialDenominatorsOver (A₂ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range (allVars Z))) :=
    hasMonomialDenominatorsOver_trans C₀ hC₀den (fun g hg => by
      have hg' : g ∈ C₂'.R := by show g ∈ (C₂'.R : Set Ω); rw [hA₂'c]; exact le_centerSubalgebra A₂' hg
      obtain ⟨m, hm, hmM, hgm⟩ := hden2.2 g hg'
      exact ⟨m, hm, hmono20 hmM, hgm⟩) (hden2.1.trans hC'0)
  have hmonoC20 : ∀ {f}, X.C₂.IsMonomial f → C₀.IsMonomial f := fun h => hmono20 (isMonomial_of_ring_le hle2 hmono2 h)
  have hone0 : C₀.IsMonomial 1 := isMonomial_of_norm_eq_one C₀ (one_mem _) norm_one
  have hA0C0 : X.C₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range (allVars Z)) ≤ C₀.R :=
    sup_le (fun x hx => hC'0 (hle2 (firstChart_ring_subset_secondChart_ring X hx))) (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hvars0 i))
  have hden0 : C₀.HasMonomialDenominatorsOver (X.C₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range (allVars Z))) :=
    hasMonomialDenominatorsOver_trans C₀ hden20 (exists_isMonomial_mul_mem_of_mem_sup_adjoin C₀ _ A₂ _ (fun g hg => by
        have hg2 : g ∈ X.C₂.R := by show g ∈ (X.C₂.R : Set Ω); rw [hC₂A]; exact le_centerSubalgebra A₂ hg
        obtain ⟨m, hm, hmM, hgm⟩ := (X.h₂ true).le.1.2 g hg2
        exact ⟨m, (le_sup_left : X.C₁.R ≤ _) hm, hmonoC20 hmM, (le_sup_left : X.C₁.R ≤ _) hgm⟩)
      (fun g hg => ⟨1, one_mem _, hone0, by
        rw [mul_one]; exact (le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) _ ≤ X.C₁.R ⊔ _) (Algebra.subset_adjoin hg)⟩)) hA0C0
  have hmono0 : ∀ i, C₀.IsMonomial (X.C₂.x i) := fun i => hmono20 (hmono2 i)
  have hC₂0 : (X.C₂.R : Set Ω) ⊆ C₀.R := fun x hx => hC'0 (hle2 hx)
  obtain ⟨R₀', hTR', hstab⟩ := hT Z' D hLev hΘ hΘi hCl hE0 hE1 hGen hb1 hsm hti hB ‹_› ‹_› ‹_› hGa hp hch J
    hJ' hTor' C₀ _ hBall0 hden0 le_rfl hmono0 hC₂0
  have hmono0' : ∀ {f}, C₀.IsMonomial f → R₀'.IsMonomial f := fun h => isMonomial_of_isRefinedBy hTR'.1 h
  let Ψ₀ : Finset Ω := Ψ ∪ Finset.univ.image (allVars Z)
  have hΨ₀ : ∀ ψ ∈ Ψ₀, R₀'.IsMonomial ψ := by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with h | h
    · obtain ⟨μ, e₀, e, hμ, rfl⟩ := hΨ ψ h
      apply hmono0'
      exact isMonomial_mul C₀ (isMonomial_mul C₀ (hmonoC20 hμ) (isMonomial_zpow C₀ (hmono20 (hmonov 0)) e₀))
        (isMonomial_prod C₀ _ _ fun i _ => isMonomial_zpow C₀ (hmono20 (hmonov i.succ)) (e i))
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact hmono0' (hmono20 (hmonov i))
  obtain ⟨R₀'', hTR'', hSees''⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.exists_isToricRefinement_isAdaptedMonomial hw R₀' Ψ₀ hΨ₀
  have hLE'' := hTR''.1
  have hden' : R₀'.HasMonomialDenominatorsOver (A₂ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range (allVars Z))) :=
    hasMonomialDenominatorsOver_trans R₀' hTR'.1.1 (fun g hg => by
      obtain ⟨m, hm, hmM, hgm⟩ := hden20.2 g hg
      exact ⟨m, hm, hmono0' hmM, hgm⟩) (hden20.1.trans hTR'.1.1.1)
  have hden'' : R₀''.HasMonomialDenominatorsOver (A₂ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range (allVars Z))) :=
    hasMonomialDenominatorsOver_trans R₀'' hLE''.1 (fun g hg => by
      obtain ⟨m, hm, hmM, hgm⟩ := hden'.2 g hg
      exact ⟨m, hm, isMonomial_of_isRefinedBy hLE'' hmM, hgm⟩) (hden'.1.trans hLE''.1.1)
  have h0'' : C₀.R ≤ R₀''.R := hTR'.1.1.1.trans hLE''.1.1
  refine ⟨R₀'', by rw [← range_variables Z]; exact hden'', fun i => isMonomial_of_isRefinedBy hLE'' (hmono0' (hmono0 i)),
    hSees'' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0))),
    fun i => hSees'' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i.succ))),
    fun ψ hψ => hSees'' ψ (Finset.mem_union_left _ hψ), (hstab R₀'' (Or.inr hTR'')).1,
    (hstab R₀'' (Or.inr hTR'')).2, fun π hπ => ?_⟩
  have hres0 : ∀ π', IsInUnitBall (normValuation Ω) R₀''.R R₀''.x π' →
      IsInUnitBall (normValuation Ω) C₀.R C₀.x (π'.comp (Subalgebra.inclusion h0'')) := fun π' hπ' =>
    inBall_comp_inclusion C₀ R₀'' h0'' (fun i => isMonomial_of_isRefinedBy hLE'' (hmono0' (isMonomial_boundaryCoord C₀ i))) π' hπ'
  have hext0 : ∀ π', IsInUnitBall (normValuation Ω) C₀.R C₀.x π' →
      ∃ π'', IsInUnitBall (normValuation Ω) R₀''.R R₀''.x π'' ∧ π''.comp (Subalgebra.inclusion h0'') = π' := fun π' hπ' => by
    obtain ⟨ρ₁, hρ₁, hc₁⟩ := exists_isInUnitBall_comp_inclusion_eq_of_toric hTP C₀ R₀' hTR' hTR'.1.1.1 π' hπ'
    obtain ⟨ρ₂, hρ₂, hc₂⟩ := exists_isInUnitBall_comp_inclusion_eq_of_toric hTP R₀' R₀'' hTR'' hLE''.1.1 ρ₁ hρ₁
    refine ⟨ρ₂, hρ₂, ?_⟩
    rw [← comp_inclusion_comp_inclusion hTR'.1.1.1 hLE''.1.1 ρ₂, hc₂, hc₁]
  have hres1 : ∀ π', IsInUnitBall (normValuation Ω) R₁'.R R₁'.x π' →
      IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x (π'.comp (Subalgebra.inclusion hLE1.1.1)) := fun π' hπ' =>
    inBall_comp_inclusion Z.R₁ R₁' hLE1.1.1 hLE1.2 π' hπ'
  have hext1 : ∀ π', IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π' →
      ∃ π'', IsInUnitBall (normValuation Ω) R₁'.R R₁'.x π'' ∧ π''.comp (Subalgebra.inclusion hLE1.1.1) = π' := fun π' hπ' =>
    exists_isInUnitBall_comp_inclusion_eq_of_toric hTP Z.R₁ R₁' hT1 hLE1.1.1 π' hπ'
  have hax : BallPointCompatible Z' C₀ (π.comp (Subalgebra.inclusion h0'')) :=
    exists_lift_isInUnitBall_of_thetaDynamics hChartPointsExtend hGI Z' D hLev hΘ hCl hE0 hGen hb1 hB hGa hGb C₀ hBall0 hC₂0 hmono0 hvars0 _ (hres0 π hπ)
  have hax' : BallPointCompatible Z' R₀'' π := ballPointCompatible_of_comp_inclusion Z' C₀ R₀'' h0'' hres0 hext0 hvars0 hC₂0 π hax
  exact ballPointCompatible_of_onChart Z R₁' hLE1.1.1 hres1 hext1 R₀'' π hax'

end
end HahnEmbedding
end BackwardStability
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
