import Foliation.AllRanks.Global.Assembly.SeparatednessFromSpread
import Foliation.AllRanks.Global.Assembly.KummerChartsSpread
import Foliation.AllRanks.Global.Assembly.SeparatedWithinKummerChartProof
import Foliation.AllRanks.Global.Assembly.StableAffineCover
import Foliation.AllRanks.Global.Assembly.OverlapLiftFormallyEtale

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep
open scoped Pointwise

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

open Assembly

theorem overlap_lifts_conjugate (R : Hironaka.ResolutionRule.{u}) (hR : Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R) (P : PrincipalizationRule.{u})
    (hP : IsGoodPrincipalizationRule P)
    (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (L : IntermediateField k E) (_hKL : K ≤ L) (hKum : IsKummerRadicalExtension K L)
    (D : Subalgebra k E) (hD : D.FG) (hDi : IsIntegrallyClosed D) (hDK : IsAutomorphismStable K D) (hDL : D ≤ L.toSubalgebra)
    (f : D) (hf : f ≠ 0) (hσ : ∀ σ : E ≃ₐ[K] E, ∃ u ∈ D, σ (f : E) = u * f)
    (O₁ : Subalgebra k E) (hO₁ : O₁ ∈ principalizedResolutionLocalRings R P k D hD f)
    (O₂ : Subalgebra k E) (hO₂ : O₂ ∈ principalizedResolutionLocalRings R P k D hD f)
    (V : ValuationSubring K) (hV : IsValuationRingOver k V)
    (hd₁ : RingDominates (interSubfield K O₁ : Set K) (V : Set K)) (hd₂ : RingDominates (interSubfield K O₂ : Set K) (V : Set K)) :
    ∃ σ : E ≃ₐ[K] E, ∀ y : E, y ∈ O₁ ↔ σ y ∈ O₂ := by
  classical
  obtain ⟨n, C, r, x, hC, hmemC, -⟩ := resolvedLocalRingsSmoothStableCover_holds R hR P hP k E K hK D hD hDi hDK f hf hσ

  have hinL : ∀ O ∈ principalizedResolutionLocalRings R P k D hD f, ∀ z ∈ O, z ∈ L := by
    intro O hO z hz
    obtain ⟨a, ha, b, hb, -, rfl⟩ :=
      resolvedLocalRingsInFractionField R hR P hP k E K hK D hD hDi hDK f hf hσ O hO z hz
    exact L.div_mem (hDL ha) (hDL hb)

  have hW : ∀ O ∈ principalizedResolutionLocalRings R P k D hD f, RingDominates (interSubfield K O : Set K) (V : Set K) →
      ∃ W : ValuationSubring E, (∀ a : K, (a : E) ∈ W ↔ a ∈ V) ∧ RingDominates (O : Set E) (W : Set E) := by
    intro O hO hdom
    obtain ⟨q, Q, hQ, hOQ⟩ := (hmemC O).1 hO
    haveI := hQ
    have hCO : ∀ c ∈ C q, c ∈ O := fun c hc => by
      have : c ∈ (O : Set E) := by
        rw [hOQ]
        exact ⟨⟨c, hc⟩, 1, fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h), by simp⟩
      exact this
    exact exists_extension_with_domination K hK L hKum (C q) (fun c hc => hinL O hO c (hCO c hc)) (hC q).2.2.2.1
      Q O hOQ V hdom
  obtain ⟨W₁, hW₁, hdW₁⟩ := hW O₁ hO₁ hd₁
  obtain ⟨W₂, hW₂, hdW₂⟩ := hW O₂ hO₂ hd₂
  obtain ⟨σ, hσW⟩ := exists_aut_conj_valuationSubring_kummer K hK L hKum W₁ W₂ (fun a => (hW₁ a).trans (hW₂ a).symm)

  have hLst : ∀ τ : E ≃ₐ[K] E, ∀ z ∈ L, τ z ∈ L := by
    obtain ⟨t, h, e, -, -, hL⟩ := hKum
    intro τ z hz
    rw [hL] at hz ⊢
    exact kummerField_map_le_of_algEquiv K h e τ z hz

  let τ : E ≃ₐ[k] E := (σ.symm).restrictScalars k
  have hτD : D.map τ.toAlgHom = D := by
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact hDK σ.symm y hy
    · intro y hy
      refine ⟨σ y, hDK σ y hy, ?_⟩
      show σ.symm (σ y) = y
      exact σ.symm_apply_apply y
  have hO₃ : O₂.map τ.toAlgHom ∈ principalizedResolutionLocalRings R P k D hD f :=
    resolvedLocalRingsAutStable R hR P hP k E K hK D hD hDi hDK f hf hσ τ hτD (hσ σ.symm) O₂ hO₂
  have hmem₃ : ∀ y : E, y ∈ O₂.map τ.toAlgHom ↔ σ y ∈ O₂ := by
    intro y
    rw [Subalgebra.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      show σ (σ.symm z) ∈ O₂
      rw [AlgEquiv.apply_symm_apply]
      exact hz
    · intro hy
      exact ⟨σ y, hy, σ.symm_apply_apply y⟩
  have hL₃ : ∀ y ∈ O₂.map τ.toAlgHom, y ∈ L := by
    intro y hy
    have h1 := hLst σ.symm _ (hinL O₂ hO₂ _ ((hmem₃ y).1 hy))
    rwa [AlgEquiv.symm_apply_apply] at h1

  have hdW₃ : RingDominates ((O₂.map τ.toAlgHom : Subalgebra k E) : Set E) (W₁ : Set E) := by
    refine ⟨fun y hy => (hσW y (hL₃ y hy)).1 (hdW₂.1 ((hmem₃ y).1 hy)), fun y hy => ?_⟩
    have hyL := hL₃ y hy
    have e1 : IsNonunitIn ((O₂.map τ.toAlgHom : Subalgebra k E) : Set E) y ↔
        IsNonunitIn (O₂ : Set E) (σ y) := by
      unfold IsNonunitIn
      rw [SetLike.mem_coe, SetLike.mem_coe, hmem₃, map_inv₀, map_eq_zero_iff _ σ.injective]
    have e2 : IsNonunitIn (W₂ : Set E) (σ y) ↔ IsNonunitIn (W₁ : Set E) y := by
      unfold IsNonunitIn
      rw [map_eq_zero_iff _ σ.injective, SetLike.mem_coe, SetLike.mem_coe, ← map_inv₀,
        hσW _ (L.inv_mem hyL)]
    rw [e1, hdW₂.2 (σ y) ((hmem₃ y).1 hy), e2]
  have hW₁k : ∀ c : k, algebraMap k E c ∈ W₁ := by
    intro c
    have h1 := (hW₁ (algebraMap k K c)).2 (hV c)
    rwa [IsScalarTower.algebraMap_apply k K E c]

  have heq : O₁ = O₂.map τ.toAlgHom :=
    resolvedLocalRingsSeparated R hR P hP k E K hK D hD hDi hDK f hf hσ W₁ hW₁k O₁ hO₁ _ hO₃ hdW₁ hdW₃
  refine ⟨σ, fun y => ?_⟩
  rw [heq]
  exact hmem₃ y

def CommonKummerRefinement (R : Hironaka.ResolutionRule.{u}) (P : PrincipalizationRule.{u})
    (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (O O' : Subalgebra k E) : Prop :=
  ∃ (D2 : Subalgebra k E) (hD2 : D2.FG) (f2 : D2), IsIntegrallyClosed D2 ∧ IsAutomorphismStable K D2 ∧ f2 ≠ 0 ∧
    (∀ σ : E ≃ₐ[K] E, ∃ u ∈ D2, σ (f2 : E) = u * f2) ∧
    ∃ O₁ ∈ principalizedResolutionLocalRings R P k D2 hD2 f2, ∃ O₂ ∈ principalizedResolutionLocalRings R P k D2 hD2 f2,
      ∃ (h₁ : O ≤ O₁) (h₂ : O' ≤ O₂),
        (Subalgebra.inclusion h₁).toRingHom.FormallyEtale ∧ (Subalgebra.inclusion h₂).toRingHom.FormallyEtale ∧
        RingDominates (O : Set E) (O₁ : Set E) ∧ RingDominates (O' : Set E) (O₂ : Set E) ∧
        ∃ σ : E ≃ₐ[K] E, ∀ y : E, y ∈ O₁ ↔ σ y ∈ O₂

theorem dominates_of_trace_of_fractions {k E : Type u} [Field k] [Field E] [Algebra k E] (Dd Oa Ob : Subalgebra k E) (hab : Oa ≤ Ob)
    (hfrac : ∀ z ∈ Oa, ∃ a ∈ Dd, ∃ b ∈ Dd, b ≠ 0 ∧ z = a / b)
    (hba : ∀ x ∈ Dd, ∀ y ∈ Dd, y ≠ 0 → x / y ∈ Ob → x / y ∈ Oa) :
    RingDominates (Oa : Set E) (Ob : Set E) := by
  refine ⟨fun z hz => hab hz, fun z hz => ?_⟩
  by_cases hz0 : z = 0
  · exact ⟨fun _ => Or.inl hz0, fun _ => Or.inl hz0⟩
  have key : z⁻¹ ∈ Oa ↔ z⁻¹ ∈ Ob := by
    refine ⟨fun h => hab h, fun h => ?_⟩
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hfrac z hz
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hz0 (zero_div b)
    rw [inv_div] at h ⊢
    exact hba b hb a ha ha0 h
  unfold IsNonunitIn
  simp only [hz0, false_or, SetLike.mem_coe]
  exact not_congr key

theorem commonKummerRefinement_of_valuationRing (R : Hironaka.ResolutionRule.{u}) (hR : Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R) (P : PrincipalizationRule.{u})
    (hP : IsGoodPrincipalizationRule P)
    (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E) (hKE : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (sX s1 : ℕ) (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K)
    (A1 : Fin s1 → Subalgebra k K) (hA1 : IsCompleteModel k A1)
    (A : Subalgebra k K) (f : K) (L : IntermediateField k E) (hTC : IsGoodKummerChart K F AX π A1 A f L)
    (A' : Subalgebra k K) (f' : K) (L' : IntermediateField k E) (hTC' : IsGoodKummerChart K F AX π A1 A' f' L')
    (hKC : KummerChartsCompatible K A L A' L')
    (hD : (integralClosureInField K A L).FG) (hf : ((f : K) : E) ∈ integralClosureInField K A L)
    (hD' : (integralClosureInField K A' L').FG) (hf' : ((f' : K) : E) ∈ integralClosureInField K A' L')
    (O : Subalgebra k E) (hO : O ∈ principalizedResolutionLocalRings R P k (integralClosureInField K A L) hD ⟨_, hf⟩)
    (O' : Subalgebra k E) (hO' : O' ∈ principalizedResolutionLocalRings R P k (integralClosureInField K A' L') hD' ⟨_, hf'⟩)
    (V : ValuationSubring K) (hVk : IsValuationRingOver k V)
    (hdV : RingDominates (interSubfield K O : Set K) (V : Set K)) (hdV' : RingDominates (interSubfield K O' : Set K) (V : Set K)) :
    CommonKummerRefinement R P k E K O O' := by
  classical
  have hfK : f ≠ 0 := hTC.2.2.2.1
  have hfK' : f' ≠ 0 := hTC'.2.2.2.1
  have hf0 : (⟨_, hf⟩ : integralClosureInField K A L) ≠ 0 := fun h => hfK (Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))
  have hf0' : (⟨_, hf'⟩ : integralClosureInField K A' L') ≠ 0 := fun h => hfK' (Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))
  haveI := specResolutionSeq_isIntegral R hR.1 k (integralClosureInField K A L) hD
  haveI := principalizationOfResolvedSpec_isIntegral R hR.1 P k (integralClosureInField K A L) hD ⟨_, hf⟩ hf0 hP
  haveI := specResolutionSeq_isIntegral R hR.1 k (integralClosureInField K A' L') hD'
  haveI := principalizationOfResolvedSpec_isIntegral R hR.1 P k (integralClosureInField K A' L') hD' ⟨_, hf'⟩ hf0' hP
  have hKL : K ≤ L := hTC.2.2.2.2.2.1
  have hKL' : K ≤ L' := hTC'.2.2.2.2.2.1
  have hDO := base_le_of_mem_principalizedResolutionLocalRings R hR.1 P k (integralClosureInField K A L) hD ⟨_, hf⟩ hf0 hP O hO
  have hDO' := base_le_of_mem_principalizedResolutionLocalRings R hR.1 P k (integralClosureInField K A' L') hD' ⟨_, hf'⟩ hf0' hP O' hO'
  have hAO : ∀ x : A, (x : K) ∈ interSubfield K O := fun x => hDO (coe_mem_integralClosureInField K A L hKL x)
  have hAO' : ∀ x : A', (x : K) ∈ interSubfield K O' := fun x => hDO' (coe_mem_integralClosureInField K A' L' hKL' x)

  obtain ⟨p, hp, hpV⟩ := exists_prime_dominated_by_valuationSubring A V hVk (fun x => hdV.1 (hAO x))
  obtain ⟨p', hp', hpV'⟩ := exists_prime_dominated_by_valuationSubring A' V hVk (fun x => hdV'.1 (hAO' x))
  have hc : Desingularization.LogRegularModels.localizationAt A p ∈ spec A := ⟨p, hp, rfl⟩
  have hc' : Desingularization.LogRegularModels.localizationAt A' p' ∈ spec A' := ⟨p', hp', rfl⟩
  have hcc : Desingularization.LogRegularModels.localizationAt A p = Desingularization.LogRegularModels.localizationAt A' p' :=
    hA1.2.1 V hVk _ _ (hTC.2.1 hc) (hTC'.2.1 hc') hpV hpV'
  have hc'' : Desingularization.LogRegularModels.localizationAt A p ∈ spec A' := hcc ▸ hc'

  obtain ⟨a, ha, a', ha', hua, hua', hB⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.exists_away_eq_away_of_mem_spec k hTC.1 hTC'.1 hc hc''
  obtain ⟨-, hBsp⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isChart_away_and_spec_away_eq k hTC.1 ha hua.2.1
  obtain ⟨-, hBsp'⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isChart_away_and_spec_away_eq k hTC'.1 ha' hua'.2.1
  have hsB : ∀ Rr ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away A a), Rr ∈ spec A ∧ Rr ∈ spec A' := by
    intro Rr hRr
    have h1 := hRr
    rw [hBsp] at h1
    have h2 : Rr ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away A' a') := hB ▸ hRr
    rw [hBsp'] at h2
    exact ⟨h1.1, h2.1⟩

  have hspB : ∀ Rr ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away A a), spanIn Rr {f} = spanIn Rr {f'} := by
    intro Rr hRr
    rw [← hTC.2.2.2.2.1 Rr (hsB Rr hRr).1, ← hTC'.2.2.2.2.1 Rr (hsB Rr hRr).2]
  have huB : f' / f ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A a :=
    mem_of_forall_localizationAt _ _ (fun q hq => div_mem_of_spanIn hfK (hspB _ ⟨q, hq, rfl⟩))
  have hu'B : f / f' ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A a :=
    mem_of_forall_localizationAt _ _ (fun q hq => div_mem_of_spanIn hfK' (hspB _ ⟨q, hq, rfl⟩).symm)

  obtain ⟨hD₂fg, hD₂ic, hD₂st, h₁, h₂, het₁, het₂⟩ := kummerChartsSpread k E K hKE A A' L L' hTC.1 hTC'.1
    hKL hKL' hTC.2.2.2.2.2.2.1 hTC'.2.2.2.2.2.2.1 hD hD' hKC a a' ha ha' hua.2.1 hua'.2.1 hB

  have hunit : ∀ Oo : Subalgebra k E, RingDominates (interSubfield K Oo : Set K) (V : Set K) →
      ∀ z : K, z ∈ interSubfield K Oo → z ≠ 0 → z⁻¹ ∈ Desingularization.LogRegularModels.localizationAt A p → z⁻¹ ∈ interSubfield K Oo := by
    intro Oo hdO z hzO hz0 hzi
    have hnV : ¬ IsNonunitIn (V : Set K) z := by
      simp only [IsNonunitIn, not_or, not_not]
      exact ⟨hz0, hpV.1 hzi⟩
    have hnO : ¬ IsNonunitIn (interSubfield K Oo : Set K) z := fun h => hnV ((hdO.2 z hzO).1 h)
    simp only [IsNonunitIn, not_or, not_not] at hnO
    exact hnO.2
  have haO : a⁻¹ ∈ interSubfield K O := hunit O hdV a (hAO ⟨a, ha⟩) hua.2.1 hua.2.2
  have haO' : a'⁻¹ ∈ interSubfield K O' := hunit O' hdV' a' (hAO' ⟨a', ha'⟩) hua'.2.1 hua'.2.2
  have hawayle : ∀ (Aa : Subalgebra k K) (z : K) (Oo : Subalgebra k E), (∀ y : Aa, (y : K) ∈ interSubfield K Oo) →
      z⁻¹ ∈ interSubfield K Oo → Desingularization.SemistableReduction.BirationalAlgebra.away Aa z ≤ interSubfield K Oo := by
    intro Aa z Oo hA hz
    apply Algebra.adjoin_le
    rintro y (hy | hy)
    · exact hA ⟨y, hy⟩
    · rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact hz
  have hBO : Desingularization.SemistableReduction.BirationalAlgebra.away A a ≤ interSubfield K O := hawayle A a O hAO haO
  have hBO' : Desingularization.SemistableReduction.BirationalAlgebra.away A a ≤ interSubfield K O' := by
    rw [hB]
    exact hawayle A' a' O' hAO' haO'

  have hKL₂ : K ≤ L ⊔ L' := hKL.trans le_sup_left
  have haD : ((a : K) : E) ∈ integralClosureInField K A L := coe_mem_integralClosureInField K A L hKL ⟨a, ha⟩
  have haD' : ((a' : K) : E) ∈ integralClosureInField K A' L' := coe_mem_integralClosureInField K A' L' hKL' ⟨a', ha'⟩
  have haE : ((a : K) : E) ≠ 0 := fun h => hua.2.1 (Subtype.ext h)
  have haE' : ((a' : K) : E) ≠ 0 := fun h => hua'.2.1 (Subtype.ext h)
  obtain ⟨-, hle₀, het₀⟩ := awaySubalgebra_fg_etale (integralClosureInField K A L) hD ((a : K) : E) haD haE
  obtain ⟨-, hle₀', het₀'⟩ := awaySubalgebra_fg_etale (integralClosureInField K A' L') hD' ((a' : K) : E) haD' haE'
  have hleD : integralClosureInField K A L ≤ integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L') := hle₀.trans h₁
  have hleD' : integralClosureInField K A' L' ≤ integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L') := hle₀'.trans h₂
  have hetD : (Subalgebra.inclusion hleD).toRingHom.Etale := by
    have e : (Subalgebra.inclusion hleD).toRingHom =
        (Subalgebra.inclusion h₁).toRingHom.comp (Subalgebra.inclusion hle₀).toRingHom :=
      RingHom.ext fun _ => rfl
    rw [e]
    exact RingHom.Etale.stableUnderComposition _ _ het₀ het₁
  have hetD' : (Subalgebra.inclusion hleD').toRingHom.Etale := by
    have e : (Subalgebra.inclusion hleD').toRingHom =
        (Subalgebra.inclusion h₂).toRingHom.comp (Subalgebra.inclusion hle₀').toRingHom :=
      RingHom.ext fun _ => rfl
    rw [e]
    exact RingHom.Etale.stableUnderComposition _ _ het₀' het₂

  have hcen : ∀ Oo : Subalgebra k E, IsLocalRing Oo → Desingularization.SemistableReduction.BirationalAlgebra.away A a ≤ interSubfield K Oo →
      ∃ Q : Ideal (integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L')), Q.IsPrime ∧
        ∀ s : integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L'), (s : E) ∈ Oo →
          (s ∈ Q ↔ IsNonunitIn (Oo : Set E) (s : E)) := by
    intro Oo hloc hBOo
    obtain ⟨W, -, hOW⟩ := Curves.GaloisCharts.exists_valuationSubring_dominates Oo hloc
    have hDW : ∀ s : integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L'), (s : E) ∈ W := by
      intro s
      refine Curves.GaloisCharts.mem_valuationSubring_of_isIntegral (R := mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A a)) W (fun r => ?_) _ s.2.1
      obtain ⟨c, hc, hce⟩ := Subalgebra.mem_map.1 r.2
      have hr : algebraMap (mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A a)) E r = ((c : K) : E) := by
        show (r : E) = (c : E)
        exact hce.symm
      rw [hr]
      exact hOW.1 (hBOo hc)
    obtain ⟨Q, hQ, hQc⟩ := exists_centre_valuationSubring _ W hDW
    exact ⟨Q, hQ, fun s hs => (hQc s).trans (hOW.2 _ hs).symm⟩
  have hfD : Subalgebra.inclusion hleD ⟨_, hf⟩ ≠ 0 := fun h =>
    hfK (Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))
  have hfD' : Subalgebra.inclusion hleD' ⟨_, hf'⟩ ≠ 0 := fun h =>
    hfK' (Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))
  haveI := specResolutionSeq_isIntegral R hR.1 k (integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L')) hD₂fg
  haveI := principalizationOfResolvedSpec_isIntegral R hR.1 P k _ hD₂fg _ hfD hP
  haveI := principalizationOfResolvedSpec_isIntegral R hR.1 P k _ hD₂fg _ hfD' hP
  haveI : IsLocalRing O := (isRegularLocalRing_of_mem_principalizedResolutionLocalRings R hR.1 P k (integralClosureInField K A L) hD ⟨_, hf⟩ hf0 hP O hO).toIsLocalRing
  haveI : IsLocalRing O' :=
    (isRegularLocalRing_of_mem_principalizedResolutionLocalRings R hR.1 P k (integralClosureInField K A' L') hD' ⟨_, hf'⟩ hf0' hP O' hO').toIsLocalRing
  obtain ⟨Q₁, hQ₁, hQ₁c⟩ := hcen O inferInstance hBO
  obtain ⟨Q₂, hQ₂, hQ₂c⟩ := hcen O' inferInstance hBO'

  obtain ⟨O₁, hO₁, hOO₁, hfe₁, htr₁⟩ := exists_formallyEtale_lift_member R hR P hP k (integralClosureInField K A L) _ hD hD₂fg hleD
    ⟨_, hf⟩ hf0 hfD hetD O hO Q₁ hQ₁ (fun d => hQ₁c _ (hDO d.2))
  obtain ⟨O₂, hO₂, hOO₂, hfe₂, htr₂⟩ := exists_formallyEtale_lift_member R hR P hP k (integralClosureInField K A' L') _ hD' hD₂fg hleD'
    ⟨_, hf'⟩ hf0' hfD' hetD' O' hO' Q₂ hQ₂ (fun d => hQ₂c _ (hDO' d.2))

  have hdom₁ : RingDominates (O : Set E) (O₁ : Set E) :=
    dominates_of_trace_of_fractions (integralClosureInField K A L) O O₁ hOO₁
      (exists_div_of_mem_principalizedResolutionLocalRings R hR.1 P k (integralClosureInField K A L) hD ⟨_, hf⟩ hf0 hP O hO) htr₁
  have hdom₂ : RingDominates (O' : Set E) (O₂ : Set E) :=
    dominates_of_trace_of_fractions (integralClosureInField K A' L') O' O₂ hOO₂
      (exists_div_of_mem_principalizedResolutionLocalRings R hR.1 P k (integralClosureInField K A' L') hD' ⟨_, hf'⟩ hf0' hP O' hO') htr₂

  have htr : ∀ (Aa : Subalgebra k K) (Dd : Subalgebra k E) (Oa Ob : Subalgebra k E), IsAffineChart Aa →
      (∀ z : Aa, ((z : K) : E) ∈ Dd) → Oa ≤ Ob →
      (∀ x ∈ Dd, ∀ y ∈ Dd, y ≠ 0 → x / y ∈ Ob → x / y ∈ Oa) → interSubfield K Oa = interSubfield K Ob := by
    intro Aa Dd Oa Ob hAa hAD hab hba
    ext z
    refine ⟨fun hz => hab hz, fun hz => ?_⟩
    obtain ⟨x, hx, y, hy, hy0, rfl⟩ := hAa.2.1 z
    have hy0' : ((y : K) : E) ≠ 0 := fun h => hy0 (Subtype.ext h)
    have hz' : (((x / y : K)) : E) ∈ Ob := hz
    rw [IntermediateField.coe_div] at hz'
    show (((x / y : K)) : E) ∈ Oa
    rw [IntermediateField.coe_div]
    exact hba _ (hAD ⟨x, hx⟩) _ (hAD ⟨y, hy⟩) hy0' hz'
  have hr₁ : interSubfield K O = interSubfield K O₁ :=
    htr A (integralClosureInField K A L) O O₁ hTC.1 (coe_mem_integralClosureInField K A L hKL) hOO₁ htr₁
  have hr₂ : interSubfield K O' = interSubfield K O₂ :=
    htr A' (integralClosureInField K A' L') O' O₂ hTC'.1 (coe_mem_integralClosureInField K A' L' hKL') hOO₂ htr₂

  have hBD : ∀ z ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A a, ((z : K) : E) ∈ integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L') :=
    fun z hz => coe_mem_integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L') hKL₂ ⟨z, hz⟩
  have hfE : ((f : K) : E) ≠ 0 := fun h => hfK (Subtype.ext h)
  have hfE' : ((f' : K) : E) ≠ 0 := fun h => hfK' (Subtype.ext h)
  have hM : principalizedResolutionLocalRings R P k (integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L')) hD₂fg
        (Subalgebra.inclusion hleD' ⟨_, hf'⟩) =
      principalizedResolutionLocalRings R P k (integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L')) hD₂fg (Subalgebra.inclusion hleD ⟨_, hf⟩) := by
    apply principalizedResolutionLocalRings_congr
    · refine ⟨⟨_, hBD _ huB⟩, Subtype.ext ?_⟩
      show ((f' : K) : E) = ((f : K) : E) * (((f' / f : K)) : E)
      rw [IntermediateField.coe_div]
      field_simp
    · refine ⟨⟨_, hBD _ hu'B⟩, Subtype.ext ?_⟩
      show ((f : K) : E) = ((f' : K) : E) * (((f / f' : K)) : E)
      rw [IntermediateField.coe_div]
      field_simp
  rw [hM] at hO₂
  have hfix : ∀ σ : E ≃ₐ[K] E, ∃ u ∈ integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L'),
      σ ((Subalgebra.inclusion hleD ⟨_, hf⟩ : integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L')) : E) =
        u * (Subalgebra.inclusion hleD ⟨_, hf⟩ : integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L')) :=
    fun σ => ⟨1, Subalgebra.one_mem _, by rw [one_mul]; exact σ.commutes f⟩

  obtain ⟨σ, hσ⟩ := overlap_lifts_conjugate R hR P hP k E K hKE (L ⊔ L') hKL₂ (isKummerRadicalExtension_sup hTC.2.2.2.2.2.2.1 hTC'.2.2.2.2.2.2.1)
    (integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L')) hD₂fg hD₂ic hD₂st inf_le_right
    (Subalgebra.inclusion hleD ⟨_, hf⟩) hfD hfix O₁ hO₁ O₂ hO₂ V hVk (hr₁ ▸ hdV) (hr₂ ▸ hdV')
  exact ⟨_, hD₂fg, _, hD₂ic, hD₂st, hfD, hfix, O₁, hO₁, O₂, hO₂, hOO₁, hOO₂, hfe₁, hfe₂, hdom₁, hdom₂, σ, hσ⟩

theorem commonKummerRefinement_of_same_trace (R : Hironaka.ResolutionRule.{u}) (hR : Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R) (P : PrincipalizationRule.{u})
    (hP : IsGoodPrincipalizationRule P)
    (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E) (hKE : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (sX s1 : ℕ) (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K)
    (A1 : Fin s1 → Subalgebra k K) (hA1 : IsCompleteModel k A1)
    (A : Subalgebra k K) (f : K) (L : IntermediateField k E) (hTC : IsGoodKummerChart K F AX π A1 A f L)
    (A' : Subalgebra k K) (f' : K) (L' : IntermediateField k E) (hTC' : IsGoodKummerChart K F AX π A1 A' f' L')
    (hKC : KummerChartsCompatible K A L A' L')
    (hD : (integralClosureInField K A L).FG) (hf : ((f : K) : E) ∈ integralClosureInField K A L)
    (hD' : (integralClosureInField K A' L').FG) (hf' : ((f' : K) : E) ∈ integralClosureInField K A' L')
    (O : Subalgebra k E) (hO : O ∈ principalizedResolutionLocalRings R P k (integralClosureInField K A L) hD ⟨_, hf⟩)
    (O' : Subalgebra k E) (hO' : O' ∈ principalizedResolutionLocalRings R P k (integralClosureInField K A' L') hD' ⟨_, hf'⟩)
    (hres : interSubfield K O = interSubfield K O') :
    CommonKummerRefinement R P k E K O O' := by
  have hfK : f ≠ 0 := hTC.2.2.2.1
  have hf0 : (⟨_, hf⟩ : integralClosureInField K A L) ≠ 0 := fun h => hfK (Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))
  haveI := specResolutionSeq_isIntegral R hR.1 k (integralClosureInField K A L) hD
  haveI := principalizationOfResolvedSpec_isIntegral R hR.1 P k (integralClosureInField K A L) hD ⟨_, hf⟩ hf0 hP
  haveI : IsLocalRing O := (isRegularLocalRing_of_mem_principalizedResolutionLocalRings R hR.1 P k (integralClosureInField K A L) hD ⟨_, hf⟩ hf0 hP O hO).toIsLocalRing

  obtain ⟨W, hWk, hOW⟩ := Curves.GaloisCharts.exists_valuationSubring_dominates O inferInstance
  let V : ValuationSubring K := W.comap (algebraMap K E)
  have hVk : IsValuationRingOver k V := by
    intro c
    have h1 := hWk c
    rw [IsScalarTower.algebraMap_apply k K E c] at h1
    exact h1
  have hdV : RingDominates (interSubfield K O : Set K) (V : Set K) := by
    refine ⟨fun x hx => hOW.1 hx, fun x hx => ?_⟩
    have h := hOW.2 (x : E) hx
    have hz : (x : E) = 0 ↔ x = 0 := ⟨fun h0 => Subtype.ext h0, fun h0 => by rw [h0]; rfl⟩
    have h1 : x⁻¹ ∈ (interSubfield K O : Set K) ↔ (x : E)⁻¹ ∈ (O : Set E) := by
      rw [← IntermediateField.coe_inv]
      exact Iff.rfl
    have h2 : x⁻¹ ∈ (V : Set K) ↔ (x : E)⁻¹ ∈ (W : Set E) := by
      rw [← IntermediateField.coe_inv]
      exact Iff.rfl
    unfold IsNonunitIn at h ⊢
    rw [h1, h2, ← hz]
    exact h
  have hdV' : RingDominates (interSubfield K O' : Set K) (V : Set K) := by
    rw [← hres]
    exact hdV
  exact commonKummerRefinement_of_valuationRing R hR P hP k E K hKE F sX s1 AX π A1 hA1 A f L hTC A' f' L' hTC' hKC hD hf hD' hf'
    O hO O' hO' V hVk hdV hdV'

end Foliation.AllRanks.Global.Assembly
