import Foliation.Curves.GlobalStep.OrderUpperBoundAssembly
import Foliation.Curves.GlobalStep.IntegralClosureInclusion
import Foliation.Curves.GlobalStep.IdealExtensionToModel

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels GlobalStep

universe u

section

section gen
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem le_valuation_of_mem_spanIn (ν : AddValuation F (WithTop ℤ)) {B : Subalgebra k F} (hB : ∀ b ∈ B, 0 ≤ ν b) {S : Set F}
    {b : WithTop ℤ} (hS : ∀ s ∈ S, b ≤ ν s) : ∀ x ∈ spanIn B S, b ≤ ν x := by
  intro x hx
  refine Submodule.span_induction (p := fun x _ => b ≤ ν x) hS ?_ ?_ ?_ hx
  · rw [AddValuation.map_zero]; exact le_top
  · intro x y _ _ hx hy; exact le_trans (le_min hx hy) (AddValuation.map_add ν _ _)
  · intro r x _ hx
    rw [Subalgebra.smul_def, smul_eq_mul, AddValuation.map_mul]
    exact le_trans hx (le_add_of_nonneg_left (hB r r.2))

theorem valuation_le_of_mem_spanIn_singleton_of_nonneg (ν : AddValuation F (WithTop ℤ)) {B : Subalgebra k F} (hB : ∀ b ∈ B, 0 ≤ ν b) {e x : F}
    (hx : x ∈ spanIn B {e}) : ν e ≤ ν x :=
  le_valuation_of_mem_spanIn ν hB (by rintro s rfl; exact le_rfl) x hx

end gen

section span
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem exists_ideal_pow_preimage_of_mem_span_pow (A' : Subalgebra k L) (G : Set L) (hG : G ⊆ A') :
    ∀ n : ℕ, ∀ p ∈ (Submodule.span A' G) ^ n,
      ∃ y ∈ (Ideal.span {x : A' | (x : L) ∈ G}) ^ n, (y : L) = p := by
  have h1 : ∀ x ∈ Submodule.span A' G, ∃ y ∈ Ideal.span {x : A' | (x : L) ∈ G}, (y : L) = x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem g hg => exact ⟨⟨g, hG hg⟩, Ideal.subset_span hg, rfl⟩
    | zero => exact ⟨0, Ideal.zero_mem _, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy; exact ⟨a + b, Ideal.add_mem _ ha hb, rfl⟩
    | smul r x _ hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨r * a, Ideal.mul_mem_left _ r ha, by rw [Subalgebra.smul_def, smul_eq_mul]; rfl⟩
  intro n
  induction n with
  | zero =>
    intro p hp
    rw [pow_zero] at hp
    obtain ⟨a, rfl⟩ := Submodule.mem_one.1 hp
    exact ⟨a, by rw [pow_zero, Ideal.one_eq_top]; trivial, rfl⟩
  | succ n ih =>
    intro p hp
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on (C := fun p => ∃ y ∈ (Ideal.span {x : A' | (x : L) ∈ G}) ^ (n + 1),
      (y : L) = p) hp (fun x hx z hz => ?_) (fun x y hx hy => ?_)
    · obtain ⟨y1, hy1, rfl⟩ := ih x hx
      obtain ⟨y2, hy2, rfl⟩ := h1 z hz
      exact ⟨y1 * y2, by rw [pow_succ]; exact Ideal.mul_mem_mul hy1 hy2, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, Ideal.add_mem _ ha hb, rfl⟩

end span

section valc
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}

theorem valuation_generator_tauBracket_sup_eq_min (G : GluingSecondBlowupData D X W β) {ν : AddValuation K (WithTop ℤ)} {R₀ : Subalgebra k K}
    {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (d : ValuationChartData G ν R₀ L)
    (hνR₀ : ValuationDominates ν (R₀ : Set K)) (hδA : ∀ x ∈ d.chart.A', d.chart.δ x ∈ d.chart.A') (htA : d.tauRoot ∈ d.chart.A')
    {base aX : IdealSheaf k K} {r : ℕ} (fX : Fin r → K) (hGen : IsGeneratedOn d.chart.A base (Set.range fX))
    (hBr : IsTwistedBracketPower D X G.pairData.normalizedBlowup₀ G.pairData.chiNonnegPart₀ G.divisorData.tauMult base G.divisorData.Iτ aX)
    {J : IdealSheaf k K} {βel : K} (hJ : J R₀ = spanIn R₀ {βel}) {e : L}
    (he : e ∈ ((Submodule.span d.chart.A' (tauBracketGenerators d.chart.δ d.tauRoot (fun i => algebraMap K L (fX i)))) ^ G.divisorData.tauMult ⊔
      Submodule.span d.chart.A' {algebraMap K L βel} : Submodule d.chart.A' L)) (he0 : e ≠ 0)
    (hemin : ∀ x ∈ ((Submodule.span d.chart.A' (tauBracketGenerators d.chart.δ d.tauRoot (fun i => algebraMap K L (fX i)))) ^ G.divisorData.tauMult ⊔
      Submodule.span d.chart.A' {algebraMap K L βel} : Submodule d.chart.A' L), d.μ e ≤ d.μ x)
    (hIpos : ∀ x ∈ ((Submodule.span d.chart.A' (tauBracketGenerators d.chart.δ d.tauRoot (fun i => algebraMap K L (fX i)))) ^ G.divisorData.tauMult ⊔
      Submodule.span d.chart.A' {algebraMap K L βel} : Submodule d.chart.A' L), 0 ≤ d.μ x)
    {R₁ : Subalgebra k K} (hR₀R₁ : R₀ ≤ R₁) (hνR₁ : ∀ x ∈ R₁, 0 ≤ ν x) {ec : K} (hec0 : ec ≠ 0)
    (hec : spanIn R₁ (addIdeal aX J R₀) = spanIn R₁ {ec}) :
    d.μ (algebraMap K L ec) = d.μ e := by
  set ch := d.chart
  let ν' : AddValuation K (WithTop ℤ) := d.μ.comap (algebraMap K L)
  have hν' : ∀ x, ν' x = d.μ (algebraMap K L x) := fun x => rfl
  have hpos : ∀ x, 0 ≤ ν x → 0 ≤ ν' x := fun x hx => by
    rw [hν', d.restrict_eq_nsmul]; exact nsmul_nonneg hx _
  have hR₀0 : ∀ x ∈ R₀, 0 ≤ ν' x := fun x hx => hpos x (hνR₀ x hx).1
  have hR₁0 : ∀ x ∈ R₁, 0 ≤ ν' x := fun x hx => hpos x (hνR₁ x hx)
  set I : Submodule ch.A' L := (Submodule.span ch.A' (tauBracketGenerators ch.δ d.tauRoot (fun i => algebraMap K L (fX i)))) ^ G.divisorData.tauMult ⊔
      Submodule.span ch.A' {algebraMap K L βel}
  obtain ⟨Av, hAv⟩ := exists_int_valuation_eq' d.μ he0
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hAv0 : (0 : ℤ) ≤ Av := by
    have := hIpos e he
    rw [hAv] at this; exact WithTop.coe_le_coe.1 this
  have hmemI : ∀ x, x ∈ I → d.μ e ≤ d.μ x := hemin
  have hbr := hBr.2.2 L ch d.chart_index_eq d.tauIndex d.hτ r fX hGen
  have hβI : algebraMap K L βel ∈ I := Submodule.mem_sup_right (Submodule.subset_span rfl)
  have hβJ : βel ∈ J R₀ := by rw [hJ]; exact Seeing.mem_spanIn_singleton_self R₀ βel

  have hLB : ∀ y ∈ addIdeal aX J R₀, (Av : WithTop ℤ) ≤ ν' y := by
    apply le_valuation_of_mem_spanIn ν' hR₀0
    rintro s (hs | hs)
    · rw [hbr.1 R₀ d.mem_spec_chart] at hs
      refine le_val_of_mem_icl ν' hR₀0 hAv0 ?_ s hs
      apply le_valuation_of_mem_spanIn ν' hR₀0
      rintro x ⟨j, i, hx⟩
      rw [hν', hx, ← hAv, d.chart_index_eq]
      refine hmemI _ (Submodule.mem_sup_left (Submodule.pow_mem_pow _ (Submodule.subset_span ?_) _))
      exact mem_tauBracketGenerators ch.δ d.tauRoot (fun i => algebraMap K L (fX i)) j i
    · rw [hJ] at hs
      refine le_trans ?_ (valuation_le_of_mem_spanIn_singleton_of_nonneg ν' hR₀0 hs)
      rw [hν', ← hAv]; exact hmemI _ hβI

  have hb : (Av : WithTop ℤ) ≤ ν' ec := by
    refine le_valuation_of_mem_spanIn ν' hR₁0 hLB ec ?_
    rw [hec]; exact Seeing.mem_spanIn_singleton_self R₁ ec

  have hec0' : algebraMap K L ec ≠ 0 := (map_ne_zero _).2 hec0
  obtain ⟨Ec, hEc⟩ := exists_int_valuation_eq' d.μ hec0'
  have hEc0 : (0 : ℤ) ≤ Ec := by
    have h := le_trans (WithTop.coe_le_coe.2 hAv0) hb; rw [hν', hEc] at h; exact WithTop.coe_le_coe.1 h
  have hUB : ∀ y ∈ addIdeal aX J R₀, (Ec : WithTop ℤ) ≤ ν' y := by
    intro y hy
    have hy1 : y ∈ spanIn R₁ {ec} := by rw [← hec]; exact Submodule.subset_span hy
    rw [← hEc]; exact valuation_le_of_mem_spanIn_singleton_of_nonneg ν' hR₁0 hy1
  have hgenA : tauBracketGenerators ch.δ d.tauRoot (fun i => algebraMap K L (fX i)) ⊆ ch.A' :=
    tauBracketGenerators_subset ch.δ ch.A' hδA htA _ (fun i => by
      have hi : fX i ∈ ch.A := hGen.1 ⟨i, rfl⟩
      rw [← SetLike.mem_coe, ch.A'_eq]; exact isIntegral_algebraMap (R := ch.A) (A := L) (x := ⟨_, hi⟩))
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 he
  have hq' : (Ec : WithTop ℤ) ≤ d.μ q := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hq
    rw [Subalgebra.smul_def, smul_eq_mul, AddValuation.map_mul]
    refine le_trans ?_ (le_add_of_nonneg_left (d.nonneg_on_integralClosure _ a.2))
    rw [← hν']; exact hUB _ (Submodule.subset_span (Or.inr hβJ))
  have hp' : (Ec : WithTop ℤ) ≤ d.μ p := by
    obtain ⟨y, hy, rfl⟩ := exists_ideal_pow_preimage_of_mem_span_pow ch.A' _ hgenA G.divisorData.tauMult p hp
    have hSame := hbr.2
    unfold PowSameIntegralClosure at hSame
    have hJeq : Ideal.span {x : ch.A' | (x : L) ∈ tauBracketGenerators ch.δ d.tauRoot (fun i => algebraMap K L (fX i))} =
        ch.twistedDerivativeIdeal fX d.tauIndex := rfl
    rw [hJeq] at hy
    have hyi : (y : L) ∈ Desingularization.LogRegularModels.integralClosureIdeal ch.A' (idealCarrier (ch.extendIdeal aX)) := by
      rw [← hSame]; exact (ChartProperties.integralClosureAxioms k).span.2.2.1 (Submodule.subset_span ⟨y, hy, rfl⟩)
    refine le_val_of_mem_icl d.μ d.nonneg_on_integralClosure hEc0 ?_ _ hyi
    rintro _ ⟨z, hz, rfl⟩
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, hf, hxf⟩ := hx
      rw [hxf, ← hν']; exact hUB f (Submodule.subset_span (Or.inl (hf.2 R₀ d.mem_spec_chart)))
    | zero => simp
    | add x y _ _ hx hy => rw [Subalgebra.coe_add]; exact le_trans (le_min hx hy) (AddValuation.map_add _ _ _)
    | smul a x _ hx =>
      rw [smul_eq_mul, Subalgebra.coe_mul, AddValuation.map_mul]
      exact le_trans hx (le_add_of_nonneg_left (d.nonneg_on_integralClosure _ a.2))
  have hc : (Ec : WithTop ℤ) ≤ d.μ e := by
    rw [← hpq]; exact le_trans (le_min hp' hq') (AddValuation.map_add _ _ _)
  have hb' : (Av : WithTop ℤ) ≤ Ec := by rw [hν', hEc] at hb; exact hb
  have hc' : (Ec : WithTop ℤ) ≤ Av := by rw [hAv] at hc; exact hc
  rw [hEc, hAv]; exact le_antisymm hc' hb'

end valc

section valst
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}

theorem valuation_nonneg_on_tauIdeals (G : GluingSecondBlowupData D X W β) {ν : AddValuation K (WithTop ℤ)} {R₀ : Subalgebra k K}
    {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (d : ValuationChartData G ν R₀ L)
    (hδA : ∀ x ∈ d.chart.A', d.chart.δ x ∈ d.chart.A') (htA : d.tauRoot ∈ d.chart.A') {r : ℕ} (fX : Fin r → K)
    (hfA : ∀ i, fX i ∈ d.chart.A) {βel : L} (hβ : βel ∈ d.chart.A') (p : ℕ) :
    ∀ x ∈ ((Submodule.span d.chart.A' (tauBracketGenerators d.chart.δ d.tauRoot (fun i => algebraMap K L (fX i)))) ^ p ⊔
      Submodule.span d.chart.A' {βel} : Submodule d.chart.A' L), 0 ≤ d.μ x := by
  set ch := d.chart
  have hle1 : ∀ (P : Submodule ch.A' L), P ≤ 1 → ∀ x ∈ P, 0 ≤ d.μ x := by
    intro P hP x hx
    obtain ⟨a, ha⟩ := Submodule.mem_one.1 (hP hx)
    rw [← ha]; exact d.nonneg_on_integralClosure _ a.2
  have hpow1 : ∀ (P : Submodule ch.A' L), P ≤ 1 → ∀ n : ℕ, P ^ n ≤ 1 := by
    intro P hP n
    induction n with
    | zero => rw [pow_zero]
    | succ n ih => rw [pow_succ]; exact le_trans (mul_le_mul' ih hP) (le_of_eq (one_mul 1))
  have hgen1 : Submodule.span ch.A' (tauBracketGenerators ch.δ d.tauRoot (fun i => algebraMap K L (fX i))) ≤ 1 := by
    rw [Submodule.span_le]
    intro x hx
    have hf : ∀ i, algebraMap K L (fX i) ∈ ch.A' := fun i => by
      rw [← SetLike.mem_coe, ch.A'_eq]; exact isIntegral_algebraMap (R := ch.A) (A := L) (x := ⟨_, hfA i⟩)
    exact Submodule.mem_one.2 ⟨⟨x, tauBracketGenerators_subset ch.δ ch.A' hδA htA _ hf hx⟩, rfl⟩
  have hsing : Submodule.span ch.A' {βel} ≤ 1 := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.mem_one.2 ⟨⟨_, hβ⟩, rfl⟩
  exact hle1 _ (sup_le (hpow1 _ hgen1 _) hsing)

theorem generatorValueOfBlowupCentre : GeneratorValueOfBlowupCentre.{u} := by
  intro k K _ _ _ _ D X W β hX hF G ν hν R R₀ hcfg e₃ he₃0 he₃ L _ _ _ _ d e e' hmins T Av Apv hT hAv hApv
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have h4 := bracketPushforwardIntegralClosureBound.{u}
  obtain ⟨hδA, htA, ht0, -, -, -, -, -, -, -, -⟩ := valuationChartData_facts hX hF h4 G hcfg d
  obtain ⟨hRS, hνR, hRZ, hχ, hd⟩ := hcfg
  obtain ⟨he, he', he0, he0', hemin, hemin'⟩ := hmins
  set ch := d.chart
  have hR'' : R ∈ normalizedBlowup G.centreBlowup G.secondBlowupCentre := by rw [← sig0_eq_nbl hX hF h4 G]; exact hRS
  obtain ⟨R₁, hR₁, hd₁⟩ := over_nbl_self _ _ R hR''
  have hne := GluingDivisorData.v₀'_nonempty_of_mem_Sig' G.divisorData hR₁
  have hS := GluingDivisorData.isVariety_Sig' hX hF G.divisorData hne
  have hc3 := GluingDivisorData.isCoherentIdeal_secondBlowupCentre hX hF G.divisorData h4 G.secondMult
  have hN := (ChartProperties.normalizedBlowupChartDescription k).var hS hc3
  have hRloc : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hN.1 hR''
  have hV₀v : IsNormalVariety G.pairData.structureSpace₀ :=
    (ChartProperties.normalVarietyProperties k).openVar K _ _ (GluingDivisorData.isVariety_normalizedBlowup₀ hX hF G.pairData) (GluingDivisorData.isOpenIn_structureSpace₀ G.pairData) ⟨R₀, GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ G.pairData hχ⟩
  have hV₀'v := GluingDivisorData.isVariety_V₀' hX hF G.divisorData hne
  obtain ⟨R₀', hR₀', hd₀'⟩ := over_nbl_self _ _ R₁ hR₁
  have hR₀V : R₀ ∈ G.pairData.structureSpace₀ := GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ G.pairData hχ
  have heq : R₀' = R₀ := (ChartProperties.normalVarietyProperties k).dom_eq hV₀v (GluingDivisorData.v₀'_subset_structureSpace₀ G.pairData hR₀') hR₀V hRloc (Seeing.dominates_trans hd₁ hd₀') hd
  subst heq
  have hR₁loc : IsLocalSubalgebra R₁ := Seeing.isLocalSubalgebra_of_mem_isVariety hS hR₁
  have hνR₁ : ∀ x ∈ R₁, 0 ≤ ν x := fun x hx => (valuationDominates_of_dominates_down hνR hd₁ x hx).1
  have hνR₀ : ValuationDominates ν (R₀' : Set K) := valuationDominates_of_dominates_down hνR hd

  obtain ⟨e₁, e₂, h1, h2, he1, he2⟩ := GluingDivisorData.exists_generators_firstCentreIdeal_secondCentreIdeal_of_mem_Sig' hX hF G.divisorData hR₁
  have hext : ∀ c : IdealSheaf k K, extendByUnitIdeal G.divisorData.blowupData.pairData.chiNonnegPart₀ c R₀' = c R₀' := fun c => if_pos hχ
  have hec1 : spanIn R₁ (addIdeal G.divisorData.tauBracket G.divisorData.bIdeal R₀') = spanIn R₁ {e₁} := by
    rw [← he1, Seeing.pull_eq_spanIn hV₀'v _ hR₀' hR₁loc hd₀', hext]; rfl
  have hec2 : spanIn R₁ (addIdeal G.divisorData.twistedTauBracket (powIdeal G.divisorData.bIdeal G.divisorData.twistExp) R₀') = spanIn R₁ {e₂} := by
    rw [← he2, Seeing.pull_eq_spanIn hV₀'v _ hR₀' hR₁loc hd₀', hext]; rfl
  have hfA : ∀ i, d.firstGens i ∈ ch.A := fun i => d.firstGens_generate.1 ⟨i, rfl⟩
  have hfA' : ∀ i, d.secondGens i ∈ ch.A := fun i => d.secondGens_generate.1 ⟨i, rfl⟩
  have hT1A : ch.T d.boundaryIndex ∈ ch.A := mem_of_principal_generator_le d.boundaryIdeal_eq (fun R' h => Seeing.isCoherentIdeal_subset hV₀v (GluingDivisorData.isCoherentIdeal_Ib G.divisorData)
    (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ G.pairData (ch.spec_subset h)))
  have hT1A' : algebraMap K L (ch.T d.boundaryIndex) ∈ ch.A' := by
    rw [← SetLike.mem_coe, ch.A'_eq]; exact isIntegral_algebraMap (R := ch.A) (A := L) (x := ⟨_, hT1A⟩)
  have hv1 : d.μ (algebraMap K L e₁) = d.μ e :=
    valuation_generator_tauBracket_sup_eq_min G d hνR₀ hδA htA d.firstGens d.firstGens_generate G.divisorData.isTwistedBracketPower_centre (d.boundaryIdeal_eq R₀' d.mem_spec_chart) he he0 hemin
      (valuation_nonneg_on_tauIdeals G d hδA htA d.firstGens hfA hT1A' G.divisorData.tauMult) hd₀'.1 hνR₁ h1 hec1
  have hI2eq : ∀ x, x ∈ d.secondTauIdeal ↔ x ∈ ((Submodule.span ch.A' (tauBracketGenerators ch.δ d.tauRoot
      (fun i => algebraMap K L (d.secondGens i)))) ^ G.divisorData.tauMult ⊔ Submodule.span ch.A' {algebraMap K L (ch.T d.boundaryIndex ^ G.divisorData.twistExp)} :
      Submodule ch.A' L) := by
    intro x; rw [map_pow]; rfl
  have hv2 : d.μ (algebraMap K L e₂) = d.μ e' :=
    valuation_generator_tauBracket_sup_eq_min G d hνR₀ hδA htA d.secondGens d.secondGens_generate G.divisorData.isTwistedBracketPower_twisted (IdealExtension.powIdeal_eq_spanIn_pow (d.boundaryIdeal_eq R₀' d.mem_spec_chart) G.divisorData.twistExp)
      ((hI2eq e').1 he') he0' (fun x hx => hemin' x ((hI2eq x).2 hx))
      (valuation_nonneg_on_tauIdeals G d hδA htA d.secondGens hfA' (βel := algebraMap K L (ch.T d.boundaryIndex ^ G.divisorData.twistExp))
        (by rw [map_pow]; exact Subalgebra.pow_mem _ hT1A' _) G.divisorData.tauMult) hd₀'.1 hνR₁ h2 hec2
  let ν' : AddValuation K (WithTop ℤ) := d.μ.comap (algebraMap K L)
  have hν' : ∀ x, ν' x = d.μ (algebraMap K L x) := fun x => rfl
  have hpos : ∀ x, 0 ≤ ν x → 0 ≤ ν' x := fun x hx => by rw [hν', d.restrict_eq_nsmul]; exact nsmul_nonneg hx _
  have hR0 : ∀ x ∈ R, 0 ≤ ν' x := fun x hx => hpos x (hνR x hx).1
  have hR₁0 : ∀ x ∈ R₁, 0 ≤ ν' x := fun x hx => hpos x (hνR₁ x hx)
  rw [hAv] at hv1; rw [hApv] at hv2

  have hq2 : ν' (e₂ / e₁ ^ G.divisorData.twistExp) = ((Apv - G.divisorData.twistExp * Av : ℤ) : WithTop ℤ) := by
    rw [hν', map_div₀, map_pow, div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, AddValuation.map_pow,
      hv1, hv2, nsmul_intCast_eq_mul, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, sub_eq_add_neg]
  have hHn : 0 ≤ Apv - G.divisorData.twistExp * Av := by
    have h := hR₁0 _ (GluingDivisorData.div_pow_mem_of_mem_Sig' hX hF G.divisorData h4 hR₁ h1 he1 he2)
    rw [hq2] at h; exact WithTop.coe_le_coe.1 h
  refine ⟨hHn, ?_⟩

  have hm := G.divisorData.isTauAndBIdeals.1
  have hk1 : G.secondMult / G.divisorData.tauMult * G.divisorData.tauMult = G.secondMult := Nat.div_mul_cancel (dvd_trans (dvd_mul_right _ _) G.isSecondBlowupMultiple.2)
  have hk2 : G.secondMult / (G.divisorData.tauMult * G.divisorData.deltaDiffMult) * (G.divisorData.tauMult * G.divisorData.deltaDiffMult) = G.secondMult := Nat.div_mul_cancel G.isSecondBlowupMultiple.2
  set k1 := G.secondMult / G.divisorData.tauMult
  set k2 := G.secondMult / (G.divisorData.tauMult * G.divisorData.deltaDiffMult)
  set x₃ := ch.T d.tauIndex ^ k1
  set y₃ := (e₂ / e₁ ^ G.divisorData.twistExp) ^ k2
  have hOτ : G.divisorData.tauPowIdeal G.secondMult R₁ = spanIn R₁ {x₃} := by
    show pullback G.pairData.structureSpace₀ (powIdeal G.divisorData.Iτ k1) R₁ = _
    rw [Seeing.pull_eq_spanIn hV₀v _ hR₀V hR₁loc hd₀', IdealExtension.powIdeal_eq_spanIn_pow (d.hτ R₀' d.mem_spec_chart), Seeing.spanIn_spanIn_of_le hd₀'.1]
  have hOmH : G.divisorData.defectIdeal G.secondMult R₁ = spanIn R₁ {y₃} := GluingDivisorData.defectIdeal_eq_spanIn G.divisorData G.secondMult h1 he1 he2
  have hc3R : pullback G.centreBlowup G.secondBlowupCentre R = spanIn R (G.divisorData.secondBlowupCentre G.secondMult R₁) := Seeing.pull_eq_spanIn hS _ hR₁ hRloc hd₁
  have hc3 : G.divisorData.secondBlowupCentre G.secondMult R₁ = spanIn R₁ (G.divisorData.tauPowIdeal G.secondMult R₁ ∪ G.divisorData.defectIdeal G.secondMult R₁) := rfl
  have hLB : ∀ z ∈ G.divisorData.secondBlowupCentre G.secondMult R₁, min (ν' x₃) (ν' y₃) ≤ ν' z := by
    rw [hc3]
    apply le_valuation_of_mem_spanIn ν' hR₁0
    rintro z (hz | hz)
    · rw [hOτ] at hz; exact le_trans (min_le_left _ _) (valuation_le_of_mem_spanIn_singleton_of_nonneg ν' hR₁0 hz)
    · rw [hOmH] at hz; exact le_trans (min_le_right _ _) (valuation_le_of_mem_spanIn_singleton_of_nonneg ν' hR₁0 hz)
  have he3ge : min (ν' x₃) (ν' y₃) ≤ ν' e₃ := by
    refine le_valuation_of_mem_spanIn ν' hR0 hLB e₃ ?_
    rw [← hc3R, he₃]; exact Seeing.mem_spanIn_singleton_self R e₃
  have hmem3 : ∀ z ∈ G.divisorData.secondBlowupCentre G.secondMult R₁, ν' e₃ ≤ ν' z := by
    intro z hz
    have : z ∈ spanIn R {e₃} := by rw [← he₃, hc3R]; exact Submodule.subset_span hz
    exact valuation_le_of_mem_spanIn_singleton_of_nonneg ν' hR0 this
  have hx3 : ν' e₃ ≤ ν' x₃ := hmem3 _ (by
    rw [hc3]; exact Submodule.subset_span (Or.inl (by rw [hOτ]; exact Seeing.mem_spanIn_singleton_self R₁ x₃)))
  have hy3 : ν' e₃ ≤ ν' y₃ := hmem3 _ (by
    rw [hc3]; exact Submodule.subset_span (Or.inr (by rw [hOmH]; exact Seeing.mem_spanIn_singleton_self R₁ y₃)))
  have he3 : ν' e₃ = min (ν' x₃) (ν' y₃) := le_antisymm (le_min hx3 hy3) he3ge

  have hT0 : d.μ (algebraMap K L (ch.T d.tauIndex)) = ((G.divisorData.tauMult * T : ℤ) : WithTop ℤ) := by
    rw [← ch.t_pow d.tauIndex, AddValuation.map_pow, show ch.t d.tauIndex = d.tauRoot from rfl, hT, d.chart_index_eq, nsmul_intCast_eq_mul]
  have hxv : ν' x₃ = ((k1 * (G.divisorData.tauMult * T) : ℤ) : WithTop ℤ) := by
    rw [hν', map_pow, AddValuation.map_pow, hT0, nsmul_intCast_eq_mul]
  have hyv : ν' y₃ = ((k2 * (Apv - G.divisorData.twistExp * Av) : ℤ) : WithTop ℤ) := by
    rw [show ν' y₃ = k2 • ν' (e₂ / e₁ ^ G.divisorData.twistExp) from AddValuation.map_pow _ _ _, hq2, nsmul_intCast_eq_mul]
  rw [← hν', he3, hxv, hyv, ← WithTop.coe_min, nsmul_intCast_eq_mul, WithTop.coe_inj]
  have hk1z : (k1 : ℤ) * G.divisorData.tauMult = G.secondMult := by exact_mod_cast hk1
  have hk2z : (k2 : ℤ) * ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) = G.secondMult := by exact_mod_cast hk2
  have hNN0 : (0 : ℤ) ≤ ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) := by positivity
  rw [mul_min_of_nonneg _ _ hNN0]
  have hm'0 : (0 : ℤ) ≤ G.secondMult := by positivity
  rw [mul_min_of_nonneg _ _ hm'0]
  congr 1
  · rw [← hk1z]; push_cast; ring
  · rw [← hk2z]; ring

end valst

end

end Foliation.Curves.GlobalStep
