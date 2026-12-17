import Foliation.Curves.GlobalStep.ColonIdeals
import Foliation.Curves.GlobalStep.LocalEquationUnits

namespace Foliation.Curves.GlobalStep.GluingBlowupData
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

theorem mem_spanIn_pair {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {x a b : K} :
    x ∈ spanIn R {a, b} ↔ ∃ r ∈ R, ∃ r' ∈ R, x = r * a + r' * b := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_pair]
  constructor
  · rintro ⟨r, r', rfl⟩
    exact ⟨r, r.2, r', r'.2, by simp only [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨r, hr, r', hr', rfl⟩
    exact ⟨⟨r, hr⟩, ⟨r', hr'⟩, by simp only [Subalgebra.smul_def, smul_eq_mul]⟩

theorem spanIn_subset_spanIn_singleton {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {S : Set K} {g : K}
    (h : ∀ x ∈ S, x ∈ spanIn R {g}) : spanIn R S ⊆ spanIn R {g} := by
  unfold spanIn
  intro y hy
  rw [SetLike.mem_coe] at hy ⊢
  exact Submodule.span_le.2 (fun x hx => h x hx) hy

theorem spanIn_singleton_eq_of_mem {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {x y : K}
    (h1 : x ∈ spanIn R {y}) (h2 : y ∈ spanIn R {x}) : spanIn R {x} = spanIn R {y} :=
  le_antisymm (GluingBlowupData.spanIn_subset_spanIn_singleton (fun z hz => (Set.mem_singleton_iff.1 hz) ▸ h1))
    (GluingBlowupData.spanIn_subset_spanIn_singleton (fun z hz => (Set.mem_singleton_iff.1 hz) ▸ h2))

theorem isUnitIn_div_of_isDeltaLocalEquation {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K}
    {X W : Model k K} (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) {m : ℕ} (hm : 0 < m) {R : Subalgebra k K}
    (hRW : R ∈ W) {g g' : K} (hg : IsDeltaLocalEquation D X W m R g) (hg' : IsDeltaLocalEquation D X W m R g') : IsUnitIn R (g / g') := by
  obtain ⟨h1, h2⟩ := isDeltaLocalEquation_ratio_isUnit hX hW hm hRW hg hg'
  exact ⟨h1, div_ne_zero hg.1 hg'.1, by rw [inv_div]; exact h2⟩

theorem exists_colonIdeal_datum {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K}
    {X W : Model k K} {β : IdealSheaf k K} (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingBlowupData D X W β) :
    ∃ (N : ℕ) (Ih : IdealSheaf k K), G.IsDeltaDiffIdeal N Ih := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hWv : IsNormalVariety W := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  have hJ₀ := G.pairData.isFrameSupportedIdeal_isStructure₀.1
  have hJ₁ := G.pairData.isFrameSupportedIdeal_isStructure₁.1
  have hWJB : IsFrameSupportedIdeal W β (mulIdeal G.pairData.modelIdeal₀ G.pairData.modelIdeal₁) := FrameOfVariety.isFrameSupportedIdeal_mulIdeal hWv hJ₀ hJ₁
  obtain ⟨hWJv, hWJm⟩ := isFrameBlowupModel_isVariety_modif hWv (⟨_, hWJB, rfl⟩ : IsFrameBlowupModel W β G.pairData.normalizedBlowupMul)
  obtain ⟨hW₀v, hW₀m⟩ := isFrameBlowupModel_isVariety_modif hWv (⟨_, hJ₀, rfl⟩ : IsFrameBlowupModel W β G.pairData.normalizedBlowup₀)
  obtain ⟨hW₁v, -⟩ := isFrameBlowupModel_isVariety_modif hWv (⟨_, hJ₁, rfl⟩ : IsFrameBlowupModel W β G.pairData.normalizedBlowup₁)
  have hW₀M : IsPrincipalizingBlowupModel D X G.pairData.normalizedBlowup₀ := (FrameOfVariety.bModelIsModelDominatesBoth k K D X W β hX hF _ hJ₀).1.1
  have hW₁M : IsPrincipalizingBlowupModel D X G.pairData.normalizedBlowup₁ := (FrameOfVariety.bModelIsModelDominatesBoth k K D X W β hX hF _ hJ₁).1.1
  obtain ⟨hB01, hO01, -, hrel⟩ := G.mergeBlowupPreGoodInModel
  obtain ⟨J01, hJ01, hW01eq⟩ := hB01
  have hW01M : IsPrincipalizingBlowupModel D X G.mergeModel := hW01eq ▸ (FrameOfVariety.bModelIsModelDominatesBoth k K D X W β hX hF _ hJ01).1.1
  have hP₀o : IsOpenSubspace G.pairData.preimageChiNonnegPart₀ G.pairData.normalizedBlowupMul := G.preimageOpenAndAgreeOverB.1
  have hsame := G.preimageOpenAndAgreeOverB.2.2
  obtain ⟨hmmI, -, hmmoff⟩ := G.mergeIdealCosuppOverB
  obtain ⟨hm₀, heq₀, heq₁⟩ := G.isDeltaCartierMultiple
  by_cases hne : G.pairData.preimageChiNonnegPart₀.Nonempty
  swap
  · have he : G.pairData.preimageChiNonnegPart₀ = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    have hV01e : G.mergeBlowup = ∅ := by
      show normalizedBlowup G.pairData.preimageChiNonnegPart₀ (G.pairData.mergeIdeal G.cartierMult G.betaExp) = ∅
      rw [he]
      ext R'
      simp only [normalizedBlowup, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨R, hR, -⟩
      exact hR
    refine ⟨G.cartierMult, fun R => (R : Set K), hm₀, isCoherentIdeal_of_eq_empty hV01e _, ?_, ?_⟩
    · intro R hR; rw [hV01e] at hR; exact hR.elim
    · intro R hR; rw [hV01e] at hR; exact hR.elim
  have hP₀v : IsNormalVariety G.pairData.preimageChiNonnegPart₀ := isVariety_of_isOpenIn hWJv hP₀o hne
  have hnv := (ChartProperties.normalizedBlowupChartDescription k).var hP₀v hmmI
  have hV01v : IsNormalVariety G.mergeBlowup := hnv.1
  have hOvP : LiesOver G.mergeBlowup G.pairData.preimageChiNonnegPart₀ := hnv.2.1.1
  have hP₀W : LiesOver G.pairData.preimageChiNonnegPart₀ W := fun R hR => hWJm.1 R hR.1
  have hOvW : LiesOver G.mergeBlowup W := over_trans hOvP hP₀W
  have hpb := ((ChartProperties.idealSheafAxioms k).pull_idl hWv (isOpenIn_self hV01v) hOvW hβ).1
  have hI₁ : IsCoherentIdeal G.mergeBlowup (powIdeal (pullback W β) G.betaExp) := ((ChartProperties.idealSheafAxioms k).ops hpb hpb).2.2.1 G.betaExp
  have hI₂ : IsCoherentIdeal G.mergeBlowup (pullback G.pairData.preimageChiNonnegPart₀ (G.pairData.mergeIdeal G.cartierMult G.betaExp)) :=
    ((ChartProperties.idealSheafAxioms k).pull_idl hP₀v (isOpenIn_self hV01v) hOvP hmmI).1

  have key : ∀ R ∈ G.mergeBlowup, ∃ RP ∈ G.pairData.preimageChiNonnegPart₀, Dominates R RP ∧ ∃ R₀ ∈ G.pairData.structureSpace₀, Dominates RP R₀ ∧
      ∃ RW ∈ W, Dominates R₀ RW ∧ ∃ b : K, b ≠ 0 ∧ b ∈ RP ∧ b ∈ R ∧ pullback W β RP = spanIn RP {b} ∧
        pullback W β R = spanIn R {b} := by
    intro R hR
    obtain ⟨RP, hRP, -, -, -, -, -, -, hdRP⟩ := id hR
    obtain ⟨-, R₀, hR₀χ, hdP0⟩ := id hRP
    have hR₀ : R₀ ∈ G.pairData.structureSpace₀ := posPart_subset _ _ _ hR₀χ
    have hR₀W₀ : R₀ ∈ G.pairData.normalizedBlowup₀ := G.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1.1.1 hR₀
    obtain ⟨RW, hRW, hd0W⟩ := hW₀m.1 R₀ hR₀W₀
    obtain ⟨b, hb⟩ := (G.pairData.seeβ₀.2 R₀ hR₀).1
    have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hR
    have hRPl : IsLocalSubalgebra RP := Seeing.isLocalSubalgebra_of_mem_isVariety hP₀v hRP
    have hR₀l : IsLocalSubalgebra R₀ := Seeing.isLocalSubalgebra_of_mem_isVariety hW₀v hR₀W₀
    have hbP : pullback W β RP = spanIn RP {b} := pull_principal_of_dominates hWv β hRW hR₀l hRPl hd0W hdP0 hb
    have hbR : pullback W β R = spanIn R {b} :=
      pull_principal_of_dominates hWv β hRW hR₀l hRl hd0W (Seeing.dominates_trans hdRP hdP0) hb
    refine ⟨RP, hRP, hdRP, R₀, hR₀, hdP0, RW, hRW, hd0W, b,
      pull_generator_ne_zero hWv hβ hRW (Seeing.dominates_trans hdRP (Seeing.dominates_trans hdP0 hd0W)) hbR,
      pull_generator_mem hWv hβ hRW hRPl (Seeing.dominates_trans hdP0 hd0W) hbP,
      pull_generator_mem hWv hβ hRW hRl (Seeing.dominates_trans hdRP (Seeing.dominates_trans hdP0 hd0W)) hbR, hbP, hbR⟩

  have tmem : ∀ R ∈ G.mergeBlowup, ∀ RP ∈ G.pairData.preimageChiNonnegPart₀, Dominates R RP → ∀ R₀ ∈ G.pairData.structureSpace₀, Dominates RP R₀ → ∀ b : K,
      b ∈ RP → pullback W β RP = spanIn RP {b} → b ^ G.betaExp ∈ G.pairData.mergeIdeal G.cartierMult G.betaExp RP := by
    intro R _ RP hRP _ R₀ hR₀ hdP0 b hbRP hbP
    unfold GluingPairData.mergeIdeal
    by_cases hRP1 : RP ∈ G.pairData.preimageChiNonnegPart₁
    · rw [if_pos hRP1]
      obtain ⟨-, R₁, hR₁χ, hdP1⟩ := hRP1
      have hR₁ : R₁ ∈ G.pairData.structureSpace₁ := posPart_subset _ _ _ hR₁χ
      obtain ⟨G₀, hG₀⟩ := heq₀ R₀ hR₀
      obtain ⟨G₁, hG₁⟩ := heq₁ R₁ hR₁
      apply Submodule.subset_span
      refine ⟨b ^ G.betaExp, ?_, R₀, hR₀, hdP0, R₁, hR₁, hdP1, G₀, G₁, hG₀, hG₁, Or.inl rfl⟩
      rw [IdealExtension.powIdeal_eq_spanIn_pow hbP]
      exact mem_spanIn_singleton_self RP _
    · rw [if_neg hRP1]
      exact RP.pow_mem hbRP _

  have hpt : ∀ R ∈ G.mergeBlowup, ∃ t s : K, t ≠ 0 ∧ s ≠ 0 ∧ powIdeal (pullback W β) G.betaExp R = spanIn R {t} ∧
      pullback G.pairData.preimageChiNonnegPart₀ (G.pairData.mergeIdeal G.cartierMult G.betaExp) R = spanIn R {s} ∧ t / s ∈ R := by
    intro R hR
    obtain ⟨RP, hRP, hdRP, R₀, hR₀, hdP0, RW, hRW, hd0W, b, hb0, hbRP, hbRm, hbP, hbR⟩ := key R hR
    have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hR
    obtain ⟨s, hs⟩ := hnv.2.2.1 R hR
    have hs0 : s ≠ 0 := pull_generator_ne_zero hP₀v hmmI hRP hdRP hs
    have ht : b ^ G.betaExp ∈ pullback G.pairData.preimageChiNonnegPart₀ (G.pairData.mergeIdeal G.cartierMult G.betaExp) R := by
      rw [pull_eq_spanIn hP₀v _ hRP hRl hdRP]
      exact Submodule.subset_span (tmem R hR RP hRP hdRP R₀ hR₀ hdP0 b hbRP hbP)
    rw [hs, mem_spanIn_singleton] at ht
    obtain ⟨r, hr, hrt⟩ := ht
    refine ⟨b ^ G.betaExp, s, pow_ne_zero _ hb0, hs0, IdealExtension.powIdeal_eq_spanIn_pow hbR G.betaExp, hs, ?_⟩
    rw [hrt, mul_div_assoc, div_self hs0, mul_one]
    exact hr
  refine ⟨G.cartierMult, colonIdeal (powIdeal (pullback W β) G.betaExp) (pullback G.pairData.preimageChiNonnegPart₀ (G.pairData.mergeIdeal G.cartierMult G.betaExp)), hm₀,
    isCoherentIdeal_colonIdeal hV01v hI₁ hI₂ hpt, ?_, ?_⟩
  ·
    intro R hR x hx
    obtain ⟨t, s, ht0, hs0, h1, h2, hts⟩ := hpt R hR
    have hsR : s ∈ R := isCoherentIdeal_subset hV01v hI₂ hR (h2 ▸ mem_spanIn_singleton_self R s)
    refine ⟨isCoherentIdeal_subset hV01v hpb hR hx, G.betaExp, ?_⟩
    rw [colonIdeal_eq_spanIn_div hs0 h1 h2, Seeing.spanIn_spanIn_of_le le_rfl]
    have : x ^ G.betaExp ∈ powIdeal (pullback W β) G.betaExp R := Submodule.pow_mem_pow _ (Submodule.subset_span hx) _
    rw [h1, mem_spanIn_singleton] at this
    obtain ⟨r, hr, hrx⟩ := this
    rw [mem_spanIn_singleton]
    refine ⟨r * s, R.mul_mem hr hsR, ?_⟩
    rw [hrx]
    field_simp
  ·
    intro R hR
    obtain ⟨RP, hRP, hdRP, R₀, hR₀, hdP0, RW, hRW, hd0W, b, hb0, hbRP, hbRm, hbP, hbR⟩ := key R hR
    have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hR
    have hRPl : IsLocalSubalgebra RP := Seeing.isLocalSubalgebra_of_mem_isVariety hP₀v hRP
    obtain ⟨s, h2⟩ := hnv.2.2.1 R hR
    have hs0 : s ≠ 0 := pull_generator_ne_zero hP₀v hmmI hRP hdRP h2
    have h1 : powIdeal (pullback W β) G.betaExp R = spanIn R {b ^ G.betaExp} := IdealExtension.powIdeal_eq_spanIn_pow hbR G.betaExp
    have ht0 : b ^ G.betaExp ≠ 0 := pow_ne_zero _ hb0
    refine ⟨b ^ G.betaExp / s, colonIdeal_eq_spanIn_div hs0 h1 h2, ?_⟩
    intro R₀' hR₀' hdR0' g₀ g₀₁ hg₀ hg₀₁
    have hR₀W₀ : R₀ ∈ G.pairData.normalizedBlowup₀ := G.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1.1.1 hR₀
    have hR₀'W₀ : R₀' ∈ G.pairData.normalizedBlowup₀ := G.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1.1.1 hR₀'
    have hR0eq : R₀' = R₀ := (ChartProperties.normalVarietyProperties k).dom_eq hW₀v hR₀'W₀ hR₀W₀ hRl hdR0' (Seeing.dominates_trans hdRP hdP0)
    subst hR0eq
    have hRW01 : R ∈ G.mergeModel := hO01.1 hR
    have hg₀0 : g₀ ≠ 0 := hg₀.1
    have hg₀₁0 : g₀₁ ≠ 0 := hg₀₁.1
    have hexp : (b ^ G.betaExp / s) ^ G.cartierMult * g₀₁ ^ G.cartierMult / g₀ ^ G.cartierMult =
        (b ^ G.betaExp * g₀₁ / (s * g₀)) ^ G.cartierMult := by
      rw [div_pow, div_pow, mul_pow, mul_pow]
      field_simp
    rw [hexp]
    apply GluingBlowupData.isUnitIn_pow
    have hsR : s ∈ R := pull_generator_mem hP₀v hmmI hRP hRl hdRP h2
    have htI : b ^ G.betaExp ∈ pullback G.pairData.preimageChiNonnegPart₀ (G.pairData.mergeIdeal G.cartierMult G.betaExp) R := by
      rw [pull_eq_spanIn hP₀v _ hRP hRl hdRP]
      exact Submodule.subset_span (tmem R hR RP hRP hdRP R₀' hR₀' hdP0 b hbRP hbP)
    have hts_mem : b ^ G.betaExp ∈ spanIn R {s} := h2 ▸ htI
    by_cases hoff : (1 : K) ∈ pullback W β R
    ·
      have hbU : IsUnitIn R b := isUnitIn_of_one_mem_spanIn hbRm (hbR ▸ hoff)
      have hsU : IsUnitIn R s := by
        have h1W : (1 : K) ∈ β RW := one_mem_of_one_mem_pull hWv hβ hRW hRl (Seeing.dominates_trans hdRP (Seeing.dominates_trans hdP0 hd0W)) hoff
        have hnob : ¬ LiesOverB W β RP := fun hob => hob (Submodule.subset_span ⟨RW, hRW, Seeing.dominates_trans hdP0 hd0W, h1W⟩)
        have hmm := hmmoff RP hRP hnob
        have h1s : (1 : K) ∈ spanIn R {s} := by
          rw [← h2, pull_eq_spanIn hP₀v _ hRP hRl hdRP, hmm]
          exact Submodule.subset_span RP.one_mem
        exact isUnitIn_of_one_mem_spanIn hsR h1s
      have hg01 : IsDeltaLocalEquation D X G.mergeModel G.cartierMult R g₀ := ((hrel R hR R₀' hR₀' hdR0' g₀ hg₀).1 (fun h => h hoff))
      have hu := isUnitIn_div_of_isDeltaLocalEquation hX hW01M hm₀ hRW01 hg₀₁ hg01
      have : b ^ G.betaExp * g₀₁ / (s * g₀) = b ^ G.betaExp * s⁻¹ * (g₀₁ / g₀) := by field_simp
      rw [this]
      exact isUnitIn_mul (isUnitIn_mul (GluingBlowupData.isUnitIn_pow hbU _) (isUnitIn_inv hsU)) hu
    ·
      have hobP : LiesOverB W β RP := by
        intro hP
        apply hoff
        rw [pull_eq_spanIn_of_dominates hWv β hRW hRPl hRl (Seeing.dominates_trans hdP0 hd0W) hdRP]
        exact Submodule.subset_span hP
      have hRP1 : RP ∈ G.pairData.preimageChiNonnegPart₁ := (hsame RP hRP.1 hobP).1 hRP
      have hRP1' := hRP1
      obtain ⟨-, R₁, hR₁χ, hdP1⟩ := hRP1'
      have hR₁ : R₁ ∈ G.pairData.structureSpace₁ := posPart_subset _ _ _ hR₁χ
      have hR₁W₁ : R₁ ∈ G.pairData.normalizedBlowup₁ := G.pairData.isFrameSupportedIdeal_isStructure₁.2.2.1.1.1 hR₁
      obtain ⟨G₁, hG₁⟩ := heq₁ R₁ hR₁
      have hG₁0 : G₁ ≠ 0 := hG₁.1
      set t := b ^ G.betaExp with ht_def
      set u := t * (G₁ / g₀) with hu_def
      have hmmP : G.pairData.mergeIdeal G.cartierMult G.betaExp RP = deltaComparisonIdeal D X W β G.pairData.modelIdeal₀ G.pairData.modelIdeal₁ G.pairData.structureSpace₀ G.pairData.structureSpace₁ G.cartierMult G.betaExp RP := by
        unfold GluingPairData.mergeIdeal; rw [if_pos hRP1]
      have htP : powIdeal (pullback W β) G.betaExp RP = spanIn RP {t} := IdealExtension.powIdeal_eq_spanIn_pow hbP G.betaExp
      have huI : u ∈ spanIn R {s} := by
        rw [← h2, pull_eq_spanIn hP₀v _ hRP hRl hdRP, hmmP]
        apply Submodule.subset_span
        apply Submodule.subset_span
        exact ⟨t, htP ▸ mem_spanIn_singleton_self RP t, R₀', hR₀', hdP0, R₁, hR₁, hdP1, g₀, G₁, hg₀, hG₁, Or.inr rfl⟩
      have hsI : s ∈ spanIn R {t, u} := by
        have hs' : s ∈ pullback G.pairData.preimageChiNonnegPart₀ (G.pairData.mergeIdeal G.cartierMult G.betaExp) R := h2 ▸ mem_spanIn_singleton_self R s
        rw [pull_eq_spanIn hP₀v _ hRP hRl hdRP, hmmP] at hs'
        unfold deltaComparisonIdeal at hs'
        rw [Seeing.spanIn_spanIn_of_le hdRP.1] at hs'
        unfold spanIn at hs' ⊢
        rw [SetLike.mem_coe] at hs' ⊢
        refine Submodule.span_le.2 ?_ hs'
        rintro x ⟨b', hb', R₀'', hR₀'', hd0'', R₁'', hR₁'', hd1'', G₀', G₁', hG₀', hG₁', hx⟩
        have e0 : R₀'' = R₀' := (ChartProperties.normalVarietyProperties k).dom_eq hW₀v (G.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1.1.1 hR₀'') hR₀W₀ hRPl hd0'' hdP0
        have e1 : R₁'' = R₁ := (ChartProperties.normalVarietyProperties k).dom_eq hW₁v (G.pairData.isFrameSupportedIdeal_isStructure₁.2.2.1.1.1 hR₁'') hR₁W₁ hRPl hd1'' hdP1
        subst e0 e1
        rw [htP, mem_spanIn_singleton] at hb'
        obtain ⟨r, hr, rfl⟩ := hb'
        have hrR : r ∈ R := hdRP.1 hr
        have hspan := (mem_spanIn_pair (R := R) (a := t) (b := u) (x := x))
        rw [SetLike.mem_coe]
        show x ∈ spanIn R {t, u}
        rw [mem_spanIn_pair]
        rcases hx with rfl | rfl
        · exact ⟨r, hrR, 0, R.zero_mem, by ring⟩
        · have q0 := (isDeltaLocalEquation_ratio_isUnit hX hW₀M hm₀ hR₀W₀ hg₀ hG₀').1
          have q1 := (isDeltaLocalEquation_ratio_isUnit hX hW₁M hm₀ hR₁W₁ hG₁' hG₁).1
          have hG₀'0 : G₀' ≠ 0 := hG₀'.1
          refine ⟨0, R.zero_mem, r * (G₁' / G₁) * (g₀ / G₀'),
            R.mul_mem (R.mul_mem hrR (hdRP.1 (hdP1.1 q1))) (hdRP.1 (hdP0.1 q0)), ?_⟩
          rw [hu_def]
          field_simp
          ring
      obtain ⟨hor, hc1, hc2⟩ := (hrel R hR R₀' hR₀' hdR0' g₀ hg₀).2 R₁ hR₁ (Seeing.dominates_trans hdRP hdP1) G₁ hG₁
      rcases hor with hq | hq
      ·
        have hsT : s ∈ spanIn R {t} := by
          rw [mem_spanIn_pair] at hsI
          obtain ⟨r, hr, r', hr', hrs⟩ := hsI
          rw [mem_spanIn_singleton]
          exact ⟨r + r' * (G₁ / g₀), R.add_mem hr (R.mul_mem hr' hq), by rw [hrs, hu_def]; ring⟩
        have hu1 : IsUnitIn R (t / s) := isUnitIn_div_of_spanIn_eq hs0 (spanIn_singleton_eq_of_mem hts_mem hsT)
        have hu2 := isUnitIn_div_of_isDeltaLocalEquation hX hW01M hm₀ hRW01 hg₀₁ (hc1 hq)
        have : t * g₀₁ / (s * g₀) = t / s * (g₀₁ / g₀) := by field_simp
        rw [this]
        exact isUnitIn_mul hu1 hu2
      ·
        have hu0 : u ≠ 0 := mul_ne_zero ht0 (div_ne_zero hG₁0 hg₀0)
        have hsU' : s ∈ spanIn R {u} := by
          rw [mem_spanIn_pair] at hsI
          obtain ⟨r, hr, r', hr', hrs⟩ := hsI
          rw [mem_spanIn_singleton]
          refine ⟨r * (g₀ / G₁) + r', R.add_mem (R.mul_mem hr hq) hr', ?_⟩
          rw [hrs, hu_def]
          field_simp
        have hu1 : IsUnitIn R (u / s) := isUnitIn_div_of_spanIn_eq hs0 (spanIn_singleton_eq_of_mem huI hsU')
        have hu2 := isUnitIn_div_of_isDeltaLocalEquation hX hW01M hm₀ hRW01 hg₀₁ (hc2 hq)
        have : t * g₀₁ / (s * g₀) = u / s * (g₀₁ / G₁) := by rw [hu_def]; field_simp
        rw [this]
        exact isUnitIn_mul hu1 hu2

end Foliation.Curves.GlobalStep.GluingBlowupData

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

theorem deltaDifferenceEffectiveQCartier : DeltaDifferenceEffectiveQCartier.{u} := by
  intro k K _ _ _ _ D X W β hX hF G
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  refine ⟨GluingBlowupData.exists_colonIdeal_datum hX hF G, ?_⟩
  intro N Ih hD3 w _
  obtain ⟨-, hO01, -, -⟩ := G.mergeBlowupPreGoodInModel
  have hsub : ∀ R ∈ G.mergeBlowup, Ih R ⊆ R := fun R hR => ((ChartProperties.idealSheafAxioms k).at_pt (Seeing.isOpenIn_self_of_isOpenIn hO01) hD3.2.1 hR).1
  have hle : idealNorm G.mergeBlowup Ih w.pt ≤ 1 := by
    unfold idealNorm
    apply Real.sSup_le _ zero_le_one
    rintro t ⟨R, hR, hc, f, hf, rfl⟩
    exact (hc.2 f (hsub R hR hf)).1
  unfold GluingBlowupData.deltaDiffVal negLogIdealNorm
  apply div_nonneg _ (Nat.cast_nonneg _)
  rw [neg_nonneg]
  exact Real.log_nonpos (GluingBlowupData.inorm_nonneg _ _ _) hle

end Foliation.Curves.GlobalStep
