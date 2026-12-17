import Foliation.Curves.GlobalStep.LogDerivativesAndStableSubmodules
import Foliation.Curves.GlobalStep.KummerStepLemmas
import Foliation.Curves.GlobalStep.DivisorialValuationTranscendenceData
import Foliation.Curves.GlobalStep.TauIdealsDefinition

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section

section aux
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_of_principal_generator_le [Desingularization.PerfectBaseField k] {A : Subalgebra k K} {J : IdealSheaf k K} {T : K}
    (hJ : ∀ R' ∈ spec A, J R' = spanIn R' {T}) (hJs : ∀ R' ∈ spec A, J R' ⊆ R') : T ∈ A := by
  refine (ChartProperties.subalgebraSpectrumProperties k).mem_local.2 (fun R' hR' => hJs R' hR' ?_)
  rw [hJ R' hR']; exact Seeing.mem_spanIn_singleton_self R' T

theorem valuation_generator_mul_derivation_eq {D : Derivation k K K} {OX : Subalgebra k K} {l l' : K} (hl : IsLocalGeneratorAt k D OX l)
    (hl' : IsLocalGeneratorAt k D OX l') {ν : AddValuation K (WithTop ℤ)} (hν : ∀ x ∈ OX, 0 ≤ ν x) (f : K) :
    ν (l * D f) = ν (l' * D f) := by
  obtain ⟨c, hc, hcl⟩ := hl.2 l' hl'.1
  obtain ⟨c', hc', hcl'⟩ := hl'.2 l hl.1
  apply le_antisymm
  · calc ν (l * D f) ≤ ν c + ν (l * D f) := le_add_of_nonneg_left (hν c hc)
      _ = ν (l' * D f) := by rw [hcl, mul_assoc, AddValuation.map_mul ν c]
  · calc ν (l' * D f) ≤ ν c' + ν (l' * D f) := le_add_of_nonneg_left (hν c' hc')
      _ = ν (l * D f) := by rw [hcl', mul_assoc, AddValuation.map_mul ν c']

end aux

section triv
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}

theorem point_eq_centre_off_chiLocus (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (h4 : BracketPushforwardIntegralClosureBound.{u}) (G : GluingSecondBlowupData D X W β) {R R₀ : Subalgebra k K}
    (hR : R ∈ G.secondBlowupGlued) (hR₀ : R₀ ∈ G.pairData.structureSpace₀) (hd : Dominates R R₀) (hχ : R₀ ∉ G.pairData.chiNonnegPart₀) :
    R₀ ∈ G.pairData.psiLePart 1 ∧ R = R₀ ∧ ∀ e₃ : K, pullback G.centreBlowup G.secondBlowupCentre R = spanIn R {e₃} → IsUnitIn R e₃ := by
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hR'' : R ∈ normalizedBlowup G.centreBlowup G.secondBlowupCentre := by rw [← sig0_eq_nbl hX hF h4 G]; exact hR
  obtain ⟨R₁, hR₁, hd₁⟩ := over_nbl_self _ _ R hR''
  have hne := GluingDivisorData.v₀'_nonempty_of_mem_Sig' G.divisorData hR₁
  have hS := GluingDivisorData.isVariety_Sig' hX hF G.divisorData hne
  have hc3 := GluingDivisorData.isCoherentIdeal_secondBlowupCentre hX hF G.divisorData h4 G.secondMult
  have hN := (ChartProperties.normalizedBlowupChartDescription k).var hS hc3
  have hRloc : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hN.1 hR''
  have hV₀v : IsNormalVariety G.pairData.structureSpace₀ :=
    (ChartProperties.normalVarietyProperties k).openVar K _ _ (GluingDivisorData.isVariety_normalizedBlowup₀ hX hF G.pairData) (GluingDivisorData.isOpenIn_structureSpace₀ G.pairData) ⟨R₀, hR₀⟩

  obtain ⟨R₀', hR₀', hd₀'⟩ := over_nbl_self _ _ R₁ hR₁
  have he : R₀' = R₀ := (ChartProperties.normalVarietyProperties k).dom_eq hV₀v (GluingDivisorData.v₀'_subset_structureSpace₀ G.pairData hR₀') hR₀ hRloc (Seeing.dominates_trans hd₁ hd₀') hd
  subst he
  have hle : R₀' ∈ G.pairData.psiLePart 1 := by
    rcases hR₀' with h | h
    · exact absurd h hχ
    · exact h
  have hR₀S : R₀' ∈ normalizedBlowup G.centreBlowup G.secondBlowupCentre := GluingDivisorData.vle_one_subset_nbl_secondBlowupCentre hX hF G.divisorData h4 G.secondMult hle
  have hRR : R = R₀' := by
    obtain ⟨O, hO, hOR⟩ := (ChartProperties.subalgebraSpectrumProperties k).val_ex hRloc
    exact hN.1.2 R hR'' R₀' hR₀S O hO hOR (Seeing.dominates_trans hOR hd)
  refine ⟨hle, hRR, fun e₃ he₃ => ?_⟩
  have h1 : (1 : K) ∈ G.secondBlowupCentre R₁ := GluingDivisorData.one_mem_secondBlowupCentre_of_over_Vle_one hX hF G.divisorData G.secondMult hR₁ ⟨R₀', hle, hd₀'⟩
  have h1R : (1 : K) ∈ pullback G.centreBlowup G.secondBlowupCentre R := Submodule.subset_span ⟨R₁, hR₁, hd₁, h1⟩
  rw [he₃] at h1R
  exact Seeing.isUnitIn_of_one_mem_spanIn (Seeing.pull_generator_mem hS hc3 hR₁ hRloc hd₁ he₃) h1R

end triv

section valring
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def valuationSubalgebra (ν : AddValuation K (WithTop ℤ)) (hk : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0) : Subalgebra k K where
  carrier := {x | 0 ≤ ν x}
  mul_mem' := by
    intro x y hx hy; simp only [Set.mem_setOf_eq, AddValuation.map_mul] at *; exact add_nonneg hx hy
  one_mem' := by simp
  add_mem' := by
    intro x y hx hy; simp only [Set.mem_setOf_eq] at *; exact le_trans (le_min hx hy) (AddValuation.map_add ν x y)
  zero_mem' := by simp
  algebraMap_mem' := by
    intro c
    show 0 ≤ ν (algebraMap k K c)
    by_cases hc : c = 0
    · rw [hc, map_zero, AddValuation.map_zero]; exact le_top
    · rw [hk c hc]

theorem isNormalizedValuationOf_valuationSubalgebra {ν : AddValuation K (WithTop ℤ)} (hν : IsDivisorial k ν) :
    IsNormalizedValuationOf ν ((valuationSubalgebra ν hν.1 : Subalgebra k K) : Set K) := ⟨rfl, hν.2.1⟩

theorem centre_on_base_eq [Desingularization.PerfectBaseField k] {D : Derivation k K K} {X W₀ : Model k K} (hXv : IsNormalVariety X)
    (hW₀ : IsPrincipalizingBlowupModel D X W₀) {R₀ OX : Subalgebra k K} (hR₀ : R₀ ∈ W₀) {ν : AddValuation K (WithTop ℤ)}
    {E : Subalgebra k K} (hν : IsNormalizedValuationOf ν (E : Set K)) (hνR₀ : ValuationDominates ν (R₀ : Set K))
    (hOX : OX ∈ X) (hνOX : ValuationDominates ν (OX : Set K)) : Dominates R₀ OX := by
  obtain ⟨OX', hOX', hd'⟩ := exists_centre_of_isPrincipalizingBlowupModel hW₀ hR₀
  have hEloc : IsLocalSubalgebra E := ((ChartProperties.subalgebraSpectrumProperties k).val (mem_or_inv_mem_of_isNormalizedValuationOf hν)).1
  have h1 := dominates_of_valuationDominates hν hνOX
  have h2 := Seeing.dominates_trans (dominates_of_valuationDominates hν hνR₀) hd'
  have := (ChartProperties.normalVarietyProperties k).dom_eq hXv hOX hOX' hEloc h1 h2
  subst this; exact hd'

end valring

section setup
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}

theorem isPreGood_chiNonnegPart₀ (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingSecondBlowupData D X W β) :
    IsPreGood D X G.pairData.normalizedBlowup₀ G.pairData.chiNonnegPart₀ :=
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  GluingBlowupData.isPreGood_of_subset G.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1 (GluingDivisorData.isOpenIn_chiNonnegPart₀ hX hF G.pairData) (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ G.pairData)

theorem valuationChartData_facts (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (h4 : BracketPushforwardIntegralClosureBound.{u}) (G : GluingSecondBlowupData D X W β)
    {ν : AddValuation K (WithTop ℤ)} {R R₀ : Subalgebra k K} (hcfg : IsCentredConfig G ν R R₀)
    {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (d : ValuationChartData G ν R₀ L) :
    (∀ x ∈ d.chart.A', d.chart.δ x ∈ d.chart.A') ∧ d.tauRoot ∈ d.chart.A' ∧ d.tauRoot ≠ 0 ∧ d.chart.δ d.tauRoot / d.tauRoot ∈ d.chart.A' ∧
    d.zLocusEquation ∈ d.chart.A' ∧ d.zLocusEquation ≠ 0 ∧ d.chart.δ d.zLocusEquation / d.zLocusEquation ∈ d.chart.A' ∧ 0 < d.μ d.zLocusEquation ∧
    (∀ x ∈ d.firstTauIdeal, d.tauRoot * d.chart.δ x ∈ d.firstTauIdeal) ∧ (∀ x ∈ d.secondTauIdeal, d.tauRoot * d.chart.δ x ∈ d.secondTauIdeal) ∧
    ∃ e e' : L, d.IsLeastValuePair e e' := by
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hRS, hνR, hRZ, hχ, hd⟩ := hcfg
  set ch := d.chart with hch
  have hV := isPreGood_chiNonnegPart₀ hX hF G
  have hW₀ := isPrincipalizingBlowupModel_normalizedBlowup₀ hX hF h4 G
  have hL1 := rootScaledDerivationPreservesKummerNormalisation k K D X G.pairData.normalizedBlowup₀ G.pairData.chiNonnegPart₀ hX.1 hX.2.2.1 hW₀ hV ch.A ch.isChart ch.spec_subset ch.l ch.isGeneratorAt ch.m ch.G
    ch.m_pos ch.isDeltaLocalEquation ch.r ch.T ch.T_ne_zero ch.T_isUnit_off_nonGoodLocus L ch.g ch.t ch.g_pow ch.t_pow ch.adjoin_eq_top ch.δ ch.δ_eq ch.A' ch.A'_eq
  have hδA : ∀ x ∈ ch.A', ch.δ x ∈ ch.A' := hL1.1
  have hV₀v : IsNormalVariety G.pairData.structureSpace₀ :=
    (ChartProperties.normalVarietyProperties k).openVar K _ _ (GluingDivisorData.isVariety_normalizedBlowup₀ hX hF G.pairData) (GluingDivisorData.isOpenIn_structureSpace₀ G.pairData) ⟨R₀, GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ G.pairData hχ⟩
  have hspecV₀ : ∀ R' ∈ spec ch.A, R' ∈ G.pairData.structureSpace₀ := fun R' h => GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ G.pairData (ch.spec_subset h)
  have hmemA' : ∀ x, x ∈ ch.A' ↔ IsIntegral ch.A x := fun x => by rw [← SetLike.mem_coe, ch.A'_eq]; rfl
  have hintK : ∀ a ∈ ch.A, algebraMap K L a ∈ ch.A' := fun a ha =>
    (hmemA' _).2 (isIntegral_algebraMap (R := ch.A) (A := L) (x := ⟨a, ha⟩))

  have hT0A : ch.T d.tauIndex ∈ ch.A := mem_of_principal_generator_le d.hτ (fun R' h => Seeing.isCoherentIdeal_subset hV₀v (GluingDivisorData.isCoherentIdeal_Iτ G.divisorData) (hspecV₀ R' h))
  have hT1A : ch.T d.boundaryIndex ∈ ch.A := mem_of_principal_generator_le d.boundaryIdeal_eq (fun R' h => Seeing.isCoherentIdeal_subset hV₀v (GluingDivisorData.isCoherentIdeal_Ib G.divisorData) (hspecV₀ R' h))
  have hlog : ∀ i, ch.T i ∈ ch.A → ch.δ (algebraMap K L (ch.T i)) / algebraMap K L (ch.T i) ∈ ch.A' :=
    fun i hi => logDeriv_mem_integralClosure_of_isUnitIn_off_preimageNonGoodLocus hX hW₀ hV ch (ch.T_ne_zero i) hi (fun R' h hn => d.isUnitIn_off_preimageNonGoodLocus R' h hn i)

  have htA : d.tauRoot ∈ ch.A' := by
    rw [hmemA']
    refine IsIntegral.of_pow ch.m_pos ?_
    show IsIntegral ch.A (ch.t d.tauIndex ^ ch.m)
    rw [ch.t_pow]; exact isIntegral_algebraMap (R := ch.A) (A := L) (x := ⟨_, hT0A⟩)
  have ht0 : d.tauRoot ≠ 0 := by
    intro h
    have := ch.t_pow d.tauIndex
    rw [show ch.t d.tauIndex = d.tauRoot from rfl, h, zero_pow ch.m_pos.ne'] at this
    exact ch.T_ne_zero d.tauIndex ((map_eq_zero (algebraMap K L)).1 this.symm)
  have hδt : ch.δ d.tauRoot / d.tauRoot ∈ ch.A' :=
    logDeriv_root_mem ch ch.m_pos (ch.t_pow d.tauIndex) ht0 (hlog d.tauIndex hT0A)

  have hfπA : d.zLocusEquation ∈ ch.A' := hintK _ d.hπA
  have hfπ0 : d.zLocusEquation ≠ 0 := (map_ne_zero _).2 (ch.T_ne_zero d.iπ)
  have hδfπ : ch.δ d.zLocusEquation / d.zLocusEquation ∈ ch.A' := hlog d.iπ d.hπA
  have hνR₀ : ValuationDominates ν (R₀ : Set K) := valuationDominates_of_dominates_down hνR hd
  have hfπpos : 0 < d.μ d.zLocusEquation := by
    have hT := d.hπ
    have hv := (hνR₀ _ hT.1).2.2 (by
      by_contra hn
      simp only [IsNonunitIn, not_or, not_not] at hn
      exact hT.2 ⟨hT.1, hn.1, hn.2⟩)
    show 0 < d.μ (algebraMap K L (ch.T d.iπ))
    rw [d.restrict_eq_nsmul]
    obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero d.ramificationIndex_pos.ne'
    rw [hn', succ_nsmul]
    exact lt_of_lt_of_le hv (le_add_of_nonneg_left (nsmul_nonneg hv.le _))

  set θ : Derivation k L L := d.tauRoot • ch.δ with hθ
  have hθx : ∀ x, θ x = d.tauRoot * ch.δ x := fun x => rfl
  have hθA : ∀ x ∈ ch.A', θ x ∈ ch.A' := fun x hx => by rw [hθx]; exact Subalgebra.mul_mem _ htA (hδA x hx)
  have hu : ch.δ d.tauRoot = d.tauRoot * (ch.δ d.tauRoot / d.tauRoot) := by field_simp
  have hspan : ∀ {r : ℕ} (f : Fin r → L), ∀ x ∈ Submodule.span ch.A' (tauBracketGenerators ch.δ d.tauRoot f),
      θ x ∈ Submodule.span ch.A' (tauBracketGenerators ch.δ d.tauRoot f) := fun f x hx => by
    rw [hθx]; exact span_tauBracketGenerators_tDerivation_stable ch.δ ch.A' hδA htA hδt hu f x hx
  have hsingle : ∀ p : ℕ, ∀ x ∈ Submodule.span ch.A' {algebraMap K L (ch.T d.boundaryIndex) ^ p},
      θ x ∈ Submodule.span ch.A' {algebraMap K L (ch.T d.boundaryIndex) ^ p} := by
    intro p
    refine derivation_stable_span_singleton ch.A' θ hθA (c := d.tauRoot * ((p : L) * (ch.δ (algebraMap K L (ch.T d.boundaryIndex)) /
      algebraMap K L (ch.T d.boundaryIndex)))) (Subalgebra.mul_mem _ htA (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ p)
      (hlog d.boundaryIndex hT1A))) ?_
    have hT0 : algebraMap K L (ch.T d.boundaryIndex) ≠ 0 := (map_ne_zero _).2 (ch.T_ne_zero d.boundaryIndex)
    rw [hθx]
    rcases p with _ | p
    · simp
    · rw [Derivation.leibniz_pow]; simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      field_simp; push_cast; ring
  have hI1 : ∀ x ∈ d.firstTauIdeal, d.tauRoot * ch.δ x ∈ d.firstTauIdeal := by
    intro x hx
    rw [← hθx]
    have h1 := derivation_stable_pow ch.A' θ hθA (hspan (fun i => algebraMap K L (d.firstGens i))) G.divisorData.tauMult
    have h2 := hsingle 1
    simp only [pow_one] at h2
    exact derivation_stable_sup ch.A' θ h1 h2 x hx
  have hI2 : ∀ x ∈ d.secondTauIdeal, d.tauRoot * ch.δ x ∈ d.secondTauIdeal := by
    intro x hx
    rw [← hθx]
    exact derivation_stable_sup ch.A' θ (derivation_stable_pow ch.A' θ hθA (hspan (fun i => algebraMap K L (d.secondGens i))) G.divisorData.tauMult)
      (hsingle G.divisorData.twistExp) x hx

  have hle1 : ∀ (P : Submodule ch.A' L), P ≤ 1 → ∀ x ∈ P, 0 ≤ d.μ x := by
    intro P hP x hx
    obtain ⟨a, ha⟩ := Submodule.mem_one.1 (hP hx)
    rw [← ha]; exact d.nonneg_on_integralClosure _ a.2
  have hgen1 : ∀ {r : ℕ} (f : Fin r → K), (∀ i, f i ∈ ch.A) →
      Submodule.span ch.A' (tauBracketGenerators ch.δ d.tauRoot (fun i => algebraMap K L (f i))) ≤ 1 := by
    intro r f hfA
    rw [Submodule.span_le]
    intro x hx
    have hf : ∀ i, algebraMap K L (f i) ∈ ch.A' := fun i => hintK _ (hfA i)
    exact Submodule.mem_one.2 ⟨⟨x, tauBracketGenerators_subset ch.δ ch.A' hδA htA _ hf hx⟩, rfl⟩
  have hpow1 : ∀ (P : Submodule ch.A' L), P ≤ 1 → ∀ n : ℕ, P ^ n ≤ 1 := by
    intro P hP n
    induction n with
    | zero => rw [pow_zero]
    | succ n ih => rw [pow_succ]; exact le_trans (mul_le_mul' ih hP) (le_of_eq (one_mul 1))
  have hsing1 : ∀ p : ℕ, Submodule.span ch.A' {algebraMap K L (ch.T d.boundaryIndex) ^ p} ≤ 1 := by
    intro p
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.mem_one.2 ⟨⟨_, Subalgebra.pow_mem _ (hintK _ hT1A) p⟩, rfl⟩
  have hfA : ∀ i, d.firstGens i ∈ ch.A := fun i => d.firstGens_generate.1 ⟨i, rfl⟩
  have hfA' : ∀ i, d.secondGens i ∈ ch.A := fun i => d.secondGens_generate.1 ⟨i, rfl⟩
  have hI1le : ∀ x ∈ d.firstTauIdeal, 0 ≤ d.μ x := by
    refine hle1 _ (sup_le (hpow1 _ (hgen1 d.firstGens hfA) _) ?_)
    simpa using hsing1 1
  have hI2le : ∀ x ∈ d.secondTauIdeal, 0 ≤ d.μ x :=
    hle1 _ (sup_le (hpow1 _ (hgen1 d.secondGens hfA') _) (hsing1 G.divisorData.twistExp))
  have hT1ne : algebraMap K L (ch.T d.boundaryIndex) ≠ 0 := (map_ne_zero _).2 (ch.T_ne_zero d.boundaryIndex)
  have hmem1 : algebraMap K L (ch.T d.boundaryIndex) ∈ d.firstTauIdeal :=
    Submodule.mem_sup_right (Submodule.subset_span rfl)
  have hmem2 : algebraMap K L (ch.T d.boundaryIndex) ^ G.divisorData.twistExp ∈ d.secondTauIdeal :=
    Submodule.mem_sup_right (Submodule.subset_span rfl)
  obtain ⟨e, he, he0, hemin⟩ := exists_least_valuation_mem d.μ d.firstTauIdeal hI1le ⟨_, hmem1, hT1ne⟩
  obtain ⟨e', he', he0', hemin'⟩ := exists_least_valuation_mem d.μ d.secondTauIdeal hI2le ⟨_, hmem2, pow_ne_zero _ hT1ne⟩
  exact ⟨hδA, htA, ht0, hδt, hfπA, hfπ0, hδfπ, hfπpos, hI1, hI2, e, e', he, he', he0, he0', hemin, hemin'⟩

end setup

end

end Foliation.Curves.GlobalStep
