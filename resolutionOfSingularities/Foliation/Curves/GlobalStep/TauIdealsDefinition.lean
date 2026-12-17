import Foliation.Curves.GlobalStep.PositivePartIdeal
import Foliation.Curves.GlobalStep.UnionOfPreGoodOpens

namespace Foliation.Curves.GlobalStep.GluingBlowupData
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

theorem isCoherentIdeal_of_subset {k K : Type u} [Field k] [Field K] [Algebra k K] {V W : Model k K} {J : IdealSheaf k K}
    (h : IsCoherentIdeal W J) (hVW : V ⊆ W) : IsCoherentIdeal V J :=
  fun A hA hAV => h A hA (hAV.trans hVW)

theorem isPreGood_of_subset {k K : Type u} [Field k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V V' : Model k K}
    (h : IsPreGood D X W V) (hV' : IsOpenSubspace V' W) (hsub : V' ⊆ V) : IsPreGood D X W V' := by
  obtain ⟨-, m, hm, heq, hL⟩ := h
  exact ⟨hV', m, hm, fun R hR => heq R (hsub hR), fun μ hμ R hR => hL μ hμ R (hsub hR)⟩

theorem num_toNat_eq_mul_den {q : ℚ} (hq : 0 < q) : ((q.num.toNat : ℕ) : ℝ) = (q : ℝ) * q.den := by
  have hnum : (0 : ℤ) < q.num := Rat.num_pos.2 hq
  have h1 : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg hnum.le
  have h2 : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
    have := Rat.mul_den_eq_num q
    exact_mod_cast this
  rw [h2]
  exact_mod_cast h1

end Foliation.Curves.GlobalStep.GluingBlowupData

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

theorem truncatedFunctionBracketIdealsExist_of_derivationBracketIdealsExist (hL5 : DerivationBracketIdealsExist.{u}) : TruncatedFunctionBracketIdealsExist.{u} := by
  intro k K _ _ _ _ D X W β hX hF G N Ih C M C₁ hD3 hC hM hC₁
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hWv : IsNormalVariety W := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  have hJ₀ := G.pairData.isFrameSupportedIdeal_isStructure₀.1
  have hW₀B : IsFrameBlowupModel W β G.pairData.normalizedBlowup₀ := ⟨G.pairData.modelIdeal₀, hJ₀, rfl⟩
  obtain ⟨hW₀v, hW₀m⟩ := isFrameBlowupModel_isVariety_modif hWv hW₀B
  have hW₀M : IsPrincipalizingBlowupModel D X G.pairData.normalizedBlowup₀ := (FrameOfVariety.bModelIsModelDominatesBoth k K D X W β hX hF _ hJ₀).1.1
  have hPG₀ : IsPreGood D X G.pairData.normalizedBlowup₀ G.pairData.structureSpace₀ := G.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1
  have hV₀o : IsOpenSubspace G.pairData.structureSpace₀ G.pairData.normalizedBlowup₀ := hPG₀.1
  have hVχo : IsOpenSubspace G.pairData.chiNonnegPart₀ G.pairData.normalizedBlowup₀ := GluingBlowupData.isOpenIn_posPart hWv hW₀v hW₀m.1 hV₀o G.pairData.seeχ₀.1
  have hVχsub : G.pairData.chiNonnegPart₀ ⊆ G.pairData.structureSpace₀ := GluingBlowupData.posPart_subset _ _ _
  obtain ⟨hq1, hq2, -⟩ := used_values_mem_psiThresholds
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨hm₀, heq₀, -⟩ := G.isDeltaCartierMultiple
    have hs2 := G.pairData.seeψ₀ 2 hq2
    have hs1 := G.pairData.seeψ₀ 1 hq1
    have hN2 : 0 < (G.pairData.pψ 2).N := hs2.1.1.2.2
    have hN1 : 0 < (G.pairData.pψ 1).N := hs1.1.1.2.2
    set N₂ := (G.pairData.pψ 2).N
    set N₁ := (G.pairData.pψ 1).N
    set c := C.num.toNat
    set c₁ := C₁.num.toNat
    set n := N₂ * C.den * N₁ * C₁.den with hn
    set m := n * G.cartierMult with hm
    set kτ := G.cartierMult * C₁.den * N₁ * c
    set kb := G.cartierMult * C.den * N₂ * c₁
    have hnpos : 0 < n := by positivity
    have hkτ : (kτ : ℝ) * N₂ = m * C := by
      have := GluingBlowupData.num_toNat_eq_mul_den hC.1
      simp only [kτ, m, n]
      push_cast
      rw [this]
      ring
    have hkb : (kb : ℝ) * N₁ = m * C₁ := by
      have := GluingBlowupData.num_toNat_eq_mul_den hC₁.1
      simp only [kb, m, n]
      push_cast
      rw [this]
      ring
    obtain ⟨hτI, hτP, hτC, hτw⟩ := GluingBlowupData.maxZeroIdeal_spec hX hF hW₀B hV₀o hs2 (G.pairData.ψ_N 2 hq2) kτ
    obtain ⟨hbI, hbP, hbC, hbw⟩ := GluingBlowupData.maxZeroIdeal_spec hX hF hW₀B hV₀o hs1 (G.pairData.ψ_N 1 hq1) kb
    have hfn2 := G.pairData.ψ_fn 2 hq2
    have hfn1 := G.pairData.ψ_fn 1 hq1
    refine ⟨m, GluingBlowupData.maxZeroIdeal W (G.pairData.pψ 2) (G.pairData.pψm 2) kτ, GluingBlowupData.maxZeroIdeal W (G.pairData.pψ 1) (G.pairData.pψm 1) kb,
      Nat.mul_pos hnpos hm₀, Dvd.intro_left n rfl, ?_, hτI, hτP, hτC, ?_, hbI, hbP, hbC, ?_⟩
    · intro R hR
      obtain ⟨g, hg⟩ := heq₀ R hR
      exact ⟨g ^ n, isDeltaLocalEquation_pow_index_mul hm₀ hg⟩
    · intro w hw
      rw [hτw w hw, hfn2]
      push_cast
      rw [hkτ]; ring
    · intro w hw
      rw [hbw w hw, hfn1]
      push_cast
      rw [hkb]; ring
  ·
    intro m Iτ Ib hD4
    obtain ⟨hm, -, heqm, hτI, hτP, hτC, -⟩ := hD4
    by_cases hne : G.pairData.chiNonnegPart₀.Nonempty
    swap
    · have he : G.pairData.chiNonnegPart₀ = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
      refine ⟨fun R => (R : Set K), fun R => (R : Set K), ⟨GluingBlowupData.isCoherentIdeal_of_eq_empty he _, ?_, ?_⟩, ⟨GluingBlowupData.isCoherentIdeal_of_eq_empty he _, ?_, ?_⟩⟩
      · intro R hR; rw [he] at hR; exact hR.elim
      · intro L _ _ _ _ ch hchm i₀ _ r' f _
        exfalso
        obtain ⟨R, hR⟩ := GluingBlowupData.spec_nonempty_of_isChart ch.isChart
        have := ch.spec_subset hR
        rw [he] at this
        exact this
      · intro R hR; rw [he] at hR; exact hR.elim
      · intro L _ _ _ _ ch hchm i₀ _ r' f _
        exfalso
        obtain ⟨R, hR⟩ := GluingBlowupData.spec_nonempty_of_isChart ch.isChart
        have := ch.spec_subset hR
        rw [he] at this
        exact this
    have hVχv : IsNormalVariety G.pairData.chiNonnegPart₀ := GluingBlowupData.isVariety_of_isOpenIn hW₀v hVχo hne
    have hVχW : LiesOver G.pairData.chiNonnegPart₀ W := fun R hR => hW₀m.1 R (hVχo.1 hR)
    have hPGχ : IsPreGood D X G.pairData.normalizedBlowup₀ G.pairData.chiNonnegPart₀ := GluingBlowupData.isPreGood_of_subset hPG₀ hVχo hVχsub
    have heqχ : ∀ R ∈ G.pairData.chiNonnegPart₀, ∃ g : K, IsDeltaLocalEquation D X G.pairData.normalizedBlowup₀ m R g := fun R hR => heqm R (hVχsub hR)
    obtain ⟨haI, hacos, -, -⟩ := G.mergeBlowupIsNormalizedBlowupOfChiPart
    have haZ : IsCosupportedInNonGoodLocus D X G.pairData.chiNonnegPart₀ G.mergeCentre := isCosupportedInNonGoodLocus_of_isCosupportedIn_pull hX hF hVχv hVχW haI hacos
    obtain ⟨-, haPI, -, -, haPc⟩ := hM
    have haPZ : IsCosupportedInNonGoodLocus D X G.pairData.chiNonnegPart₀ (G.twistedPowIdeal Ih M) := isCosupportedInNonGoodLocus_of_isCosupportedIn_pull hX hF hVχv hVχW haPI haPc
    have hτZ : IsCosupportedInNonGoodLocus D X G.pairData.chiNonnegPart₀ Iτ :=
      isCosupportedInNonGoodLocus_of_isCosupportedIn_pull hX hF hVχv hVχW (GluingBlowupData.isCoherentIdeal_of_subset hτI hVχsub) (fun R hR => hτC R (hVχsub hR))
    have hτP' : ∀ R ∈ G.pairData.chiNonnegPart₀, IsPrincipalAt Iτ R := fun R hR => hτP R (hVχsub hR)
    obtain ⟨aT, haT⟩ := (hL5 k K D X G.pairData.normalizedBlowup₀ G.pairData.chiNonnegPart₀ hX hW₀M hPGχ m hm heqχ G.mergeCentre haZ).2.2 Iτ hτZ hτP'
    obtain ⟨aTp, haTp⟩ := (hL5 k K D X G.pairData.normalizedBlowup₀ G.pairData.chiNonnegPart₀ hX hW₀M hPGχ m hm heqχ _ haPZ).2.2 Iτ hτZ hτP'
    exact ⟨aT, aTp, haT, haTp⟩

end Foliation.Curves.GlobalStep
