import Foliation.Curves.Local.Derivations.LocalDerivationStatements

namespace Foliation.Curves.Local.Derivations

universe u

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem mem_maximalIdeal_iff_norm_lt_one_of_isDominatedLocalSubring {A : Subalgebra k Ω} (hA : IsDominatedLocalSubring A) [IsLocalRing A]
    (a : A) : a ∈ IsLocalRing.maximalIdeal A ↔ ‖(a : Ω)‖ < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hnu
    rcases lt_or_eq_of_le (hA.1 a a.2) with h1 | h1
    · exact h1
    · exfalso
      apply hnu
      have hne : (a : Ω) ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      have hinv : (a : Ω)⁻¹ ∈ A := hA.2 a a.2 h1
      refine ⟨⟨a, ⟨(a : Ω)⁻¹, hinv⟩, ?_, ?_⟩, rfl⟩
      · apply Subtype.ext
        show (a : Ω) * (a : Ω)⁻¹ = 1
        exact mul_inv_cancel₀ hne
      · apply Subtype.ext
        show (a : Ω)⁻¹ * (a : Ω) = 1
        exact inv_mul_cancel₀ hne
  · rintro h1 ⟨w, rfl⟩
    have h2 : ((w : A) : Ω) * (((w⁻¹ : Aˣ) : A) : Ω) = 1 := by
      have := congrArg Subtype.val w.mul_inv
      exact this
    have h3 := congrArg norm h2
    rw [norm_mul, norm_one] at h3
    have hb := hA.1 _ (((w⁻¹ : Aˣ) : A)).2
    have hb0 := norm_nonneg (((w⁻¹ : Aˣ) : A) : Ω)
    have ha0 := norm_nonneg ((w : A) : Ω)
    nlinarith

theorem idealSpanNormLtOne_eq_maximalIdeal {A : Subalgebra k Ω} (hA : IsDominatedLocalSubring A) [IsLocalRing A] :
    idealSpanNormLtOne A = IsLocalRing.maximalIdeal A := by
  unfold idealSpanNormLtOne
  have hs : {a : A | ‖(a : Ω)‖ < 1} = (IsLocalRing.maximalIdeal A : Set A) := by
    ext a
    exact (mem_maximalIdeal_iff_norm_lt_one_of_isDominatedLocalSubring hA a).symm
  rw [hs, Ideal.span_eq]

theorem derivation_iterate_eq_of_agree {A : Subalgebra k Ω} {L : IntermediateField k Ω} (θ : Derivation k L L)
    (V : Derivation k A A)
    (hV : ∀ (s : A) (s' : L), (s : Ω) = s' → ((V s : A) : Ω) = ((θ s' : L) : Ω)) (n : ℕ) :
    ∀ (s : A) (s' : L), (s : Ω) = s' → (((⇑V)^[n] s : A) : Ω) = (((⇑θ)^[n] s' : L) : Ω) := by
  induction n with
  | zero => intro s s' h; exact h
  | succ n ih =>
    intro s s' h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih _ _ (hV s s' h)

theorem chartGoodAndLambdaIffRestriction (K : IntermediateField k Ω) (F : MonomialFrame K) (h : IsStandardFramedSetup K F)
    (hL7 : ChartRingsRegularHenselisation K F) : ChartGoodAndLambdaIffRestriction K F := by
  intro T hT c hc _ θ V hV
  obtain ⟨hsub, hHens, -⟩ := (hL7 T hT c hc).2 T.numBlocks le_rfl
  have hdom : IsDominatedLocalSubring (c.stageRing T.numBlocks) := hHens.1
  have hmem : ∀ a : c.stageRing T.numBlocks, a ∈ IsLocalRing.maximalIdeal (c.stageRing T.numBlocks) ↔ ‖(a : Ω)‖ < 1 :=
    mem_maximalIdeal_iff_norm_lt_one_of_isDominatedLocalSubring hdom
  have hmI : idealSpanNormLtOne (c.stageRing T.numBlocks) = IsLocalRing.maximalIdeal (c.stageRing T.numBlocks) := idealSpanNormLtOne_eq_maximalIdeal hdom
  have hinL : ∀ a : c.stageRing T.numBlocks, (a : Ω) ∈ T.stageField F T.numBlocks := fun a => (hsub a.2).1
  have hmaxI : ∀ a : Ω, a ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) ↔ a ∈ c.stageRing T.numBlocks ∧ ‖a‖ < 1 := fun _ => Iff.rfl
  have hmsq : ∀ z : Ω, z ∈ idealSpanNormLtOneSq (c.stageRing T.numBlocks) ↔
      ∃ a : c.stageRing T.numBlocks, (a : Ω) = z ∧ a ∈ idealSpanNormLtOne (c.stageRing T.numBlocks) ^ 2 := fun _ => Iff.rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro (⟨s, hs⟩ | hn)
    · left
      refine ⟨⟨s, hinL s⟩, s.2, ?_⟩
      rw [← hV s ⟨s, hinL s⟩ rfl]
      rwa [hmem] at hs
    · right
      intro n
      obtain ⟨z, hz, hzn⟩ := hn n
      refine ⟨⟨z, hinL z⟩, (hmaxI _).2 ⟨z.2, (hmem z).1 hz⟩, ?_⟩
      intro hq
      obtain ⟨a, ha, ha2⟩ := (hmsq _).1 hq
      apply hzn
      rw [← derivation_iterate_eq_of_agree θ V hV n z ⟨z, hinL z⟩ rfl] at ha
      have hae : a = (⇑V)^[n] z := Subtype.ext ha
      rw [← hae, ← hmI]
      exact ha2
  · rintro (⟨s', hs'R, hs'⟩ | hn)
    · left
      refine ⟨⟨s', hs'R⟩, ?_⟩
      rw [hmem, hV ⟨s', hs'R⟩ s' rfl]
      exact hs'
    · right
      intro n
      obtain ⟨s', hs'm, hn'⟩ := hn n
      obtain ⟨hs'R, hs'1⟩ := (hmaxI _).1 hs'm
      refine ⟨⟨s', hs'R⟩, (hmem _).2 hs'1, ?_⟩
      intro h2
      apply hn'
      refine (hmsq _).2 ⟨(⇑V)^[n] ⟨s', hs'R⟩, derivation_iterate_eq_of_agree θ V hV n _ s' rfl, ?_⟩
      rw [hmI]
      exact h2
  · intro x hx
    constructor
    · intro hlam
      refine ⟨fun s hs => ?_, fun i s hs => ?_⟩
      · rw [← hV ⟨s, hs⟩ s rfl]
        exact (V ⟨s, hs⟩).2
      · have hxs : ((x i : c.stageRing T.numBlocks) : Ω) = s := (hx i).trans hs.symm
        obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 (hlam i)
        refine ⟨(g : Ω), g.2, ?_⟩
        rw [← hV (x i) s hxs, ← hg, Subalgebra.coe_mul, hx i, mul_comm]
    · intro hlam i
      obtain ⟨g, hgR, hg⟩ := hlam.2 i ⟨(x i : Ω), hinL (x i)⟩ (hx i)
      rw [Ideal.mem_span_singleton']
      refine ⟨⟨g, hgR⟩, Subtype.ext ?_⟩
      rw [Subalgebra.coe_mul, hV (x i) ⟨_, hinL (x i)⟩ rfl, hg, hx i, mul_comm]

end

end Foliation.Curves.Local.Derivations
