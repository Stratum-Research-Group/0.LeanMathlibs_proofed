import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.ChartVariables
import Desingularization.LogResolution.StableChartRefinement.RefinedSecondChart
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LocalHenselization Desingularization.LogResolution.PushedBall.NormValuationBounds
namespace ChartDynamics
namespace UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem of_isAffineModel_of_mapsCenterToHenselization (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (hp : p.Prime) (hch : CharP k p)
    (hD : DynamicsExists (X := X) (Y := Y)) (hS : SpecialisationWithChartsExists (X := X) (Y := Y)) (hT : StableToricRefinementExists (X := X) (Y := Y))
    (hC2 : ExistsRefinedSecondChart (X := X) (Y := Y)) (hGaussTuples : GaussTuplesOfAdjunctions (X := X) (Y := Y))
    (hGI : ∀ Z : GaussExtension Y, IsGenericParam Z (identityPoint Z) (scaledParameters Y)) (hPointsExtend : PointsExtendToHenselization k Ω) (hTP : PointsExtendToToricRefinement k Ω) (hStabilityCriteriaHold : StabilityProperties k Ω)
    (hP1 : ExistsProductChart k Ω) (hRankOneFunctionFieldVal : IsValuedFunctionFieldOverGround κg K) (hGK : IsGaussTuple (normValuation Ω) K.val a 1)
    (Z : GaussExtension Y) (hOK : Z.LiftsCloseMoves) (j : Fin Z.m) (hj : Z.r j = Y.ru) (J : Set (Fin n)) (A₂ : Subalgebra k Ω) (hA₂ : IsAffineModel κg (normValuation Ω) K A₂)
    (hC₂A : (X.C₂.R : Set Ω) = centerLocalization (normValuation Ω) A₂)
    (hJ : ∀ t ∈ J, ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧
      (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = (Y.FF₁ t).g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
      MapsCenterToHenselization Y.pushedGround Z.R₁ (Fin.append a Y.c) g)
    (hΘp : ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧
      (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
      MapsCenterToHenselization Y.pushedGround Z.R₁ (Fin.append a Y.c) g)
    (hTor : ∀ g, IsTorusAction (Set.range fun f : K => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) a g →
      MapsCenterToHenselization Y.pushedGround Z.R₁ a g)
    (Ψ : Finset Ω) (hΨ : ∀ ψ ∈ Ψ, ∃ (μ : Ω) (e₀ : ℤ) (e : Fin Z.m → ℤ), X.C₂.IsMonomial μ ∧ ψ = μ * Y.u ^ e₀ * laurentMonomial Z.b e) :
    Z.HasDescendedChart J A₂ Ψ := by
  classical
  have hw := normValuation_algebraMap_eq_one_of_isLargeHahnField hB
  have hChartMonomialProperties := LocalUniformizationCharts.TrivialOnGroundField.chartMonomialProperties_of_isTrivialOn (k := k) (Ω := Ω) (w := normValuation Ω) hw
  obtain ⟨hGa, hGb, -, -, hGac, hGbc, hGv⟩ := hGaussTuples Z hGK
  obtain ⟨C₂', A₂', ⟨hA₂'aff, hA₂'c, hden2, hmono2, hmonov, hν, hle2⟩, hxs, hZ₁, -⟩ :=
    hC2 Z hB ‹_› ‹_› ‹_› hGv A₂ hA₂ hC₂A ∅
  let qx : Fin C₂'.r → Ω := fun i => Z.Qb ⟨C₂'.x i, mem_of_mem_centerRing C₂' (C₂'.x_mem i).1⟩
  have hqx : ∀ i, Z.R₁.IsMonomial (qx i) ∧ ‖qx i‖ < 1 := fun i => by
    obtain ⟨e, α, β, he, he1, hxe⟩ := hxs i
    exact isMonomial_extendedPoint_and_norm_lt_one Z _ e α β he he1 hxe (normValuation_lt_one_iff.1 (C₂'.x_mem i).2)
  have hmv1 : ∀ i, Z.R₁.IsMonomial (allGaussVars Z i) := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Z.mono.1
    · exact Z.mono.2 j
  let Ψ₁ : Finset Ω := Finset.univ.image (allGaussVars Z) ∪ Finset.univ.image qx
  have hΨ₁ : ∀ ψ ∈ Ψ₁, Z.R₁.IsMonomial ψ := by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with h | h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact hmv1 i
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact (hqx i).1
  obtain ⟨R₁', hLE1, hSees1, -, hx1, hxy1, hW1, hR1⟩ := LocalUniformizationCharts.TrivialOnGroundField.toricRefinement_of_isTrivialOn hw _ Z.R₁ Ψ₁ hΨ₁
  have hT1 : IsToricRefinement Z.R₁ R₁' := ⟨hLE1, hx1, hxy1, hW1, hR1⟩
  have hden1 : R₁'.HasMonomialDenominators (((Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b))).comap
      (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val).map Z.Qb) :=
    hasMonomialDenominators_trans R₁' hLE1.1 (fun g hg => by
      obtain ⟨m, hm, hmM, hgm⟩ := Z.den.2 g hg
      exact ⟨m, hm, isMonomial_of_isDominatedBy hLE1 hmM, hgm⟩) (Z.den.1.trans hLE1.1.1)
  have hmono1 : R₁'.IsMonomial Y.u ∧ ∀ i, R₁'.IsMonomial (Z.b i) :=
    ⟨isMonomial_of_isDominatedBy hLE1 Z.mono.1, fun i => isMonomial_of_isDominatedBy hLE1 (Z.mono.2 i)⟩
  have habove1 : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₃.R → Z.Qb f ∈ R₁'.R ∧
      (‖(f : Ω)‖ < 1 → R₁'.IsMultipleOfFullMonomial (Z.Qb f)) ∧ (X.C₃.IsMonomial f → R₁'.IsMonomial (Z.Qb f)) := fun f hf => by
    obtain ⟨h1, h2, h3⟩ := Z.above f hf
    exact ⟨hLE1.1.1 h1, fun h => ((hChartMonomialProperties _ Z.R₁).2.2.2 R₁' hLE1).1 _ (h2 h), fun h => isMonomial_of_isDominatedBy hLE1 (h3 h)⟩
  have hnu1 : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) = ((X.ν₃ : K) : Ω) / Y.u → R₁'.IsMultipleOfFullMonomial (Z.Qb f) :=
    fun f hf => ((hChartMonomialProperties _ Z.R₁).2.2.2 R₁' hLE1).1 _ (Z.nu f hf)
  have fixv : ∀ {κ' : Subfield Ω} {L : IntermediateField k Ω} {M : ℕ} {v : Fin M → Ω} (Φ : AutomorphismFamily κ' L v) (g : Ω ≃ₐ[k] Ω),
      (∀ f ∈ adjoinTuple L v, g f = Φ.g f) → ∀ i, g (v i) = v i := fun Φ g hg i => by
    rw [hg _ ((le_sup_right : adjoin k (Set.range _) ≤ _) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)), Φ.apply_param_eq i]
  have hΘp' : ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧
      (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
      MapsCenterToHenselization Y.pushedGround R₁' (Fin.append a Y.c) g := by
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hΘp
    exact ⟨g, hg1, hg2, hg3, (hStabilityCriteriaHold _ _ Z.R₁ Z.chart_isCenterOfFiniteType _ _ g hGbc hg1 (fixv Y.Θp g hg2)
      (Y.Θp.isUniformlyNearId_toAlgEquiv.congr fun c hc => hg2 c ((le_sup_left : Y.Q.fieldRange ≤ _) (Y.vff.1.mem_of_mem_ground c hc)))).2.1 R₁' hT1 hg4⟩
  have hJ' : ∀ t ∈ J, ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧
      (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = (Y.FF₁ t).g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
      MapsCenterToHenselization Y.pushedGround R₁' (Fin.append a Y.c) g := by
    intro t ht
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hJ t ht
    exact ⟨g, hg1, hg2, hg3, (hStabilityCriteriaHold _ _ Z.R₁ Z.chart_isCenterOfFiniteType _ _ g hGbc hg1 (fixv (Y.FF₁ t) g hg2)
      ((Y.FF₁ t).isUniformlyNearId_toAlgEquiv.congr fun c hc => hg2 c ((le_sup_left : Y.Q.fieldRange ≤ _) (Y.vff.1.mem_of_mem_ground c hc)))).2.1 R₁' hT1 hg4⟩
  have hTor' : ∀ g, IsTorusAction (Set.range fun f : K => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) a g →
      MapsCenterToHenselization Y.pushedGround R₁' a g := fun g hg => (hStabilityCriteriaHold _ _ Z.R₁ Z.chart_isCenterOfFiniteType _ a g hGb hg.1 hg.2.1 (isUniformlyNearId_of_forall_eq (by
        rintro _ ⟨c, hc, rfl⟩
        exact hg.2.2.1 _ ⟨⟨c, X.mem_of_mem_ground _ hc⟩, rfl⟩))).2.1 R₁' hT1 (hTor g hg)
  let Z' : GaussExtension Y := withFirstChart Z R₁' hden1 hmono1 habove1 hnu1
  have hOK' : Z'.LiftsCloseMoves := liftsCloseMoves_withFirstChart hTP hP1 hB Z hGb R₁' hT1 hden1 hmono1 habove1 hnu1 hOK
  obtain ⟨D, hLev, hΘ, hΘi, hCl, hE0, hE1, hGen, hb1, hsm, hti⟩ := hD Z' hB ‹_› ‹_› ‹_› hOK' hGa hGb hΘp'
  have hIFv : ∀ i, R₁'.IsMultipleOfFullMonomial (allGaussVars Z i) := fun i =>
    (hSees1 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).2.2
      (normValuation_lt_one_iff.2 (norm_variables_lt_one Z i))
  have hIFq : ∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = C₂'.x i → R₁'.IsMultipleOfFullMonomial (Z.Qb f) := fun i f hf => by
    have e : f = ⟨C₂'.x i, mem_of_mem_centerRing C₂' (C₂'.x_mem i).1⟩ := Subtype.ext hf
    rw [e]
    exact (hSees1 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).2.2
      (normValuation_lt_one_iff.2 (hqx i).2)
  obtain ⟨ϑ, A₁', C', -, hϑv, hA₁'aff, -, -, hTh, hϑA, hA₂C', hfull, hdenC', hxrat, hballC'⟩ :=
    hS Z' j hj D hLev hΘ hΘi hCl hE0 hE1 hGen hb1 hsm hti hB ‹_› ‹_› ‹_› hIFv hΘp' hGac hGbc hRankOneFunctionFieldVal A₂ hA₂ hC₂A
      C₂' A₂' hA₂'aff hA₂'c hden2 hle2 hmono2 hmonov hν hIFq hxs hZ₁
  obtain ⟨C₀, hG₀, hC₀den, hC₂'LE, hlh, hr, hxr⟩ := HahnFieldRefinements.chartDescendsAlongEmbedding hw κg (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) A₁' A₂' C₂' ϑ C'
    hTh.1 Z.full_adjoinTuple_gaussVars hTh.2.1 (numMonomialCoords_pos_of_norm_lt_one C' (f := Y.u) ⟨⟨Y.u, (le_sup_left : adjoinTuple K ![Y.u] ≤ _) ((le_sup_right : adjoin k _ ≤ _)
      (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩))⟩, hϑv 0 _ rfl⟩
      (nnnorm_ne_zero_iff.1 (Y.nnnorm_gaussVariable.trans_ne Y.ru_pos.ne')) (norm_variables_lt_one Z 0))
    hTh.2.2 hA₁'aff hA₂'aff hA₂'c hϑA hA₂C' (fun f hf h1 => hfull f hf (normValuation_lt_one_iff.1 h1)) hdenC'
    (fun i => by obtain ⟨e, h1, h2⟩ := hxrat i; exact ⟨e, h1, NNReal.eq (by simpa using h2)⟩)
  have hBall0 : IsUnitBallOfDynamics Z' D C₀ := isUnitBallOfDynamics_of_localHenselization_eq Z' D C₀ C' hG₀ hTh.2.2 hlh hr hxr hballC'
  have hC'0 : C₂'.R ≤ C₀.R := hC₂'LE.1.1
  have hmono20 : ∀ {f}, C₂'.IsMonomial f → C₀.IsMonomial f := fun h => isMonomial_of_isDominatedBy hC₂'LE h
  have hvars0 : ∀ i, allGaussVars Z i ∈ C₀.R := fun i =>
    hC'0 (hden2.1 ((le_sup_right : Algebra.adjoin k _ ≤ A₂ ⊔ _) (Algebra.subset_adjoin ⟨i, rfl⟩)))
  have hden20 : C₀.HasMonomialDenominators (A₂ ⊔ Algebra.adjoin k (Set.range (allGaussVars Z))) :=
    hasMonomialDenominators_trans C₀ hC₀den (fun g hg => by
      have hg' : g ∈ C₂'.R := by show g ∈ (C₂'.R : Set Ω); rw [hA₂'c]; exact le_centerSubalgebra A₂' hg
      obtain ⟨m, hm, hmM, hgm⟩ := hden2.2 g hg'
      exact ⟨m, hm, hmono20 hmM, hgm⟩) (hden2.1.trans hC'0)
  have hmonoC20 : ∀ {f}, X.C₂.IsMonomial f → C₀.IsMonomial f := fun h => hmono20 (isMonomial_of_le_of_isMonomial_monomialCoords hle2 hmono2 h)
  have hone0 : C₀.IsMonomial 1 := isMonomial_of_norm_eq_one C₀ (one_mem _) norm_one
  have hA0C0 : X.C₁.R ⊔ Algebra.adjoin k (Set.range (allGaussVars Z)) ≤ C₀.R :=
    sup_le (fun x hx => hC'0 (hle2 (firstChart_subset_secondChart X hx))) (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hvars0 i))
  have hden0 : C₀.HasMonomialDenominators (X.C₁.R ⊔ Algebra.adjoin k (Set.range (allGaussVars Z))) :=
    hasMonomialDenominators_trans C₀ hden20 (exists_isMonomial_mul_mem_of_mem_sup_adjoin C₀ _ A₂ _ (fun g hg => by
        have hg2 : g ∈ X.C₂.R := by show g ∈ (X.C₂.R : Set Ω); rw [hC₂A]; exact le_centerSubalgebra A₂ hg
        obtain ⟨m, hm, hmM, hgm⟩ := (X.h₂ true).le.1.2 g hg2
        exact ⟨m, (le_sup_left : X.C₁.R ≤ _) hm, hmonoC20 hmM, (le_sup_left : X.C₁.R ≤ _) hgm⟩)
      (fun g hg => ⟨1, one_mem _, hone0, by
        rw [mul_one]; exact (le_sup_right : Algebra.adjoin k _ ≤ X.C₁.R ⊔ _) (Algebra.subset_adjoin hg)⟩)) hA0C0
  have hmono0 : ∀ i, C₀.IsMonomial (X.C₂.x i) := fun i => hmono20 (hmono2 i)
  have hC₂0 : (X.C₂.R : Set Ω) ⊆ C₀.R := fun x hx => hC'0 (hle2 hx)
  obtain ⟨R₀', hTR', hstab⟩ := hT Z' D hLev hΘ hΘi hCl hE0 hE1 hGen hb1 hsm hti hB ‹_› ‹_› ‹_› hGa hp hch J
    hJ' hTor' C₀ _ hBall0 hden0 le_rfl hmono0 hC₂0
  have hmono0' : ∀ {f}, C₀.IsMonomial f → R₀'.IsMonomial f := fun h => isMonomial_of_isDominatedBy hTR'.1 h
  let Ψ₀ : Finset Ω := Ψ ∪ Finset.univ.image (allGaussVars Z)
  have hΨ₀ : ∀ ψ ∈ Ψ₀, R₀'.IsMonomial ψ := by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with h | h
    · obtain ⟨μ, e₀, e, hμ, rfl⟩ := hΨ ψ h
      apply hmono0'
      exact isMonomial_mul C₀ (isMonomial_mul C₀ (hmonoC20 hμ) (isMonomial_zpow C₀ (hmono20 (hmonov 0)) e₀))
        (isMonomial_prod C₀ _ _ fun i _ => isMonomial_zpow C₀ (hmono20 (hmonov i.succ)) (e i))
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact hmono0' (hmono20 (hmonov i))
  obtain ⟨R₀'', hLE'', hSees'', -, hx'', hxy'', hW'', hR''⟩ := LocalUniformizationCharts.TrivialOnGroundField.toricRefinement_of_isTrivialOn hw _ R₀' Ψ₀ hΨ₀
  have hTR'' : IsToricRefinement R₀' R₀'' := ⟨hLE'', hx'', hxy'', hW'', hR''⟩
  have hden' : R₀'.HasMonomialDenominators (A₂ ⊔ Algebra.adjoin k (Set.range (allGaussVars Z))) :=
    hasMonomialDenominators_trans R₀' hTR'.1.1 (fun g hg => by
      obtain ⟨m, hm, hmM, hgm⟩ := hden20.2 g hg
      exact ⟨m, hm, hmono0' hmM, hgm⟩) (hden20.1.trans hTR'.1.1.1)
  have hden'' : R₀''.HasMonomialDenominators (A₂ ⊔ Algebra.adjoin k (Set.range (allGaussVars Z))) :=
    hasMonomialDenominators_trans R₀'' hLE''.1 (fun g hg => by
      obtain ⟨m, hm, hmM, hgm⟩ := hden'.2 g hg
      exact ⟨m, hm, isMonomial_of_isDominatedBy hLE'' hmM, hgm⟩) (hden'.1.trans hLE''.1.1)
  have h0'' : C₀.R ≤ R₀''.R := hTR'.1.1.1.trans hLE''.1.1
  refine ⟨R₀'', by rw [← range_variables Z]; exact hden'', fun i => isMonomial_of_isDominatedBy hLE'' (hmono0' (hmono0 i)),
    hSees'' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0))),
    fun i => hSees'' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i.succ))),
    fun ψ hψ => hSees'' ψ (Finset.mem_union_left _ hψ), (hstab R₀'' (Or.inr hTR'')).1,
    (hstab R₀'' (Or.inr hTR'')).2, fun π hπ => ?_⟩
  have hres0 : ∀ π', IsInUnitBall (normValuation Ω) R₀''.R R₀''.x π' →
      IsInUnitBall (normValuation Ω) C₀.R C₀.x (π'.comp (Subalgebra.inclusion h0'')) := fun π' hπ' =>
    isInUnitBall_comp_inclusion C₀ R₀'' h0'' (fun i => isMonomial_of_isDominatedBy hLE'' (hmono0' (isMonomial_monomialCoords C₀ i))) π' hπ'
  have hext0 : ∀ π', IsInUnitBall (normValuation Ω) C₀.R C₀.x π' →
      ∃ π'', IsInUnitBall (normValuation Ω) R₀''.R R₀''.x π'' ∧ π''.comp (Subalgebra.inclusion h0'') = π' := fun π' hπ' => by
    obtain ⟨ρ₁, hρ₁, hc₁⟩ := exists_inBall_comp_inclusion_eq hTP C₀ R₀' hTR' hTR'.1.1.1 π' hπ'
    obtain ⟨ρ₂, hρ₂, hc₂⟩ := exists_inBall_comp_inclusion_eq hTP R₀' R₀'' hTR'' hLE''.1.1 ρ₁ hρ₁
    refine ⟨ρ₂, hρ₂, ?_⟩
    rw [← comp_inclusion_comp_inclusion hTR'.1.1.1 hLE''.1.1 ρ₂, hc₂, hc₁]
  have hres1 : ∀ π', IsInUnitBall (normValuation Ω) R₁'.R R₁'.x π' →
      IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x (π'.comp (Subalgebra.inclusion hLE1.1.1)) := fun π' hπ' =>
    isInUnitBall_comp_inclusion Z.R₁ R₁' hLE1.1.1 hLE1.2 π' hπ'
  have hext1 : ∀ π', IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π' →
      ∃ π'', IsInUnitBall (normValuation Ω) R₁'.R R₁'.x π'' ∧ π''.comp (Subalgebra.inclusion hLE1.1.1) = π' := fun π' hπ' =>
    exists_inBall_comp_inclusion_eq hTP Z.R₁ R₁' hT1 hLE1.1.1 π' hπ'
  have hax : BallConclusion Z' C₀ (π.comp (Subalgebra.inclusion h0'')) :=
    unitBallMovesCorrespond_of_isUnitBallOfDynamics hPointsExtend hGI Z' D hLev hΘ hCl hE0 hGen hb1 hB hGa hGb C₀ hBall0 hC₂0 hmono0 hvars0 _ (hres0 π hπ)
  have hax' : BallConclusion Z' R₀'' π := ballConclusion_of_comp_inclusion Z' C₀ R₀'' h0'' hres0 hext0 hvars0 hC₂0 π hax
  exact ballConclusion_of_ballConclusionOnChart Z R₁' hLE1.1.1 hres1 hext1 R₀'' π hax'

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall
