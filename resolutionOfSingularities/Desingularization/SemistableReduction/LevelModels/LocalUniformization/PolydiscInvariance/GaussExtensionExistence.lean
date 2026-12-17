import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussNormOfPolynomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.AlgebraMapSupport
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem gaussNorm_zero {ι : Type} (c : ι → ℝ) (w : SeminormPoint vk K) : gaussNorm c w (0 : MvPolynomial ι K) = 0 :=
  le_antisymm ((gaussNorm_le_iff c w 0).2 ⟨le_rfl, fun d => by simp [toFun_zero]⟩) (gaussNorm_nonneg c w 0)

theorem coeffsIn_one {ι : Type} {S : Subalgebra vk.integer K} : CoeffsIn S (1 : MvPolynomial ι K) := by
  have := coeffsIn_C (ι := ι) S.one_mem; rwa [map_one] at this

section
variable {ι : Type} (i : K →ₐ[k] K') (v : ι → K') (c : ι → ℝ) (η : SeminormPoint vk K)

noncomputable abbrev evalHom : MvPolynomial ι K →+* K' := MvPolynomial.eval₂Hom (i : K →+* K') v

def gaussLocalizationSet : Set K' := {x | ∃ P Q : MvPolynomial ι K, CoeffsIn η.R P ∧ CoeffsIn η.R Q ∧ gaussNorm c η Q ≠ 0 ∧ x = evalHom i v P / evalHom i v Q}

variable {i v c η}

theorem evalHom_ne_zero_of_gaussNorm_ne_zero (hV : IsPurelyTranscendentalBy i v) {Q : MvPolynomial ι K} (h : gaussNorm c η Q ≠ 0) : evalHom i v Q ≠ 0 := by
  intro h0; apply h
  have : Q = 0 := eval₂Hom_injective_of_isPurelyTranscendentalBy i v hV (by rw [h0, map_zero])
  rw [this, gaussNorm_zero]

theorem gaussNorm_div_eq_of_evalHom_div_eq (hWeightedBoundProperties : WeightedBoundProperties vk) [Finite ι] (hV : IsPurelyTranscendentalBy i v) (hc : ∀ a, 0 ≤ c a) {P Q P' Q' : MvPolynomial ι K}
    (hP : CoeffsIn η.R P) (hQ : CoeffsIn η.R Q) (hP' : CoeffsIn η.R P') (hQ' : CoeffsIn η.R Q') (h : gaussNorm c η Q ≠ 0)
    (h' : gaussNorm c η Q' ≠ 0) (he : evalHom i v P / evalHom i v Q = evalHom i v P' / evalHom i v Q') :
    gaussNorm c η P / gaussNorm c η Q = gaussNorm c η P' / gaussNorm c η Q' := by
  rw [div_eq_div_iff (evalHom_ne_zero_of_gaussNorm_ne_zero hV h) (evalHom_ne_zero_of_gaussNorm_ne_zero hV h'), ← map_mul, ← map_mul] at he
  have := eval₂Hom_injective_of_isPurelyTranscendentalBy i v hV he
  rw [div_eq_div_iff h h', ← gaussNorm_mul c η hWeightedBoundProperties hc hP hQ', ← gaussNorm_mul c η hWeightedBoundProperties hc hP' hQ, this]

theorem evalHom_mem_gaussLocalizationSet {P : MvPolynomial ι K} (hP : CoeffsIn η.R P) : evalHom i v P ∈ gaussLocalizationSet i v c η :=
  ⟨P, 1, hP, coeffsIn_one, by rw [gaussNorm_one]; exact one_ne_zero, by rw [map_one, div_one]⟩

def gaussLocalization (hWeightedBoundProperties : WeightedBoundProperties vk) [Finite ι] (hV : IsPurelyTranscendentalBy i v) (hc : ∀ a, 0 ≤ c a) : Subalgebra vk.integer K' where
  carrier := gaussLocalizationSet i v c η
  mul_mem' := by
    rintro _ _ ⟨P, Q, hP, hQ, h, rfl⟩ ⟨P', Q', hP', hQ', h', rfl⟩
    refine ⟨P * P', Q * Q', coeffsIn_mul hP hP', coeffsIn_mul hQ hQ', ?_, ?_⟩
    · rw [gaussNorm_mul c η hWeightedBoundProperties hc hQ hQ']; exact mul_ne_zero h h'
    · rw [map_mul, map_mul, div_mul_div_comm]
  add_mem' := by
    rintro _ _ ⟨P, Q, hP, hQ, h, rfl⟩ ⟨P', Q', hP', hQ', h', rfl⟩
    refine ⟨P * Q' + Q * P', Q * Q', coeffsIn_add (coeffsIn_mul hP hQ') (coeffsIn_mul hQ hP'), coeffsIn_mul hQ hQ', ?_, ?_⟩
    · rw [gaussNorm_mul c η hWeightedBoundProperties hc hQ hQ']; exact mul_ne_zero h h'
    · rw [div_add_div _ _ (evalHom_ne_zero_of_gaussNorm_ne_zero hV h) (evalHom_ne_zero_of_gaussNorm_ne_zero hV h'), map_add, map_mul, map_mul, map_mul]
  algebraMap_mem' := fun r => by
    have := evalHom_mem_gaussLocalizationSet (i := i) (v := v) (c := c) (coeffsIn_C (ι := ι) (η.R.algebraMap_mem r))
    simpa using this

noncomputable def gaussValuation (i : K →ₐ[k] K') (v : ι → K') (c : ι → ℝ) (η : SeminormPoint vk K) (x : K') : ℝ := by
  classical
  exact if h : x ∈ gaussLocalizationSet i v c η then gaussNorm c η h.choose / gaussNorm c η h.choose_spec.choose else 0

theorem gaussValuation_div_evalHom (hWeightedBoundProperties : WeightedBoundProperties vk) [Finite ι] (hV : IsPurelyTranscendentalBy i v) (hc : ∀ a, 0 ≤ c a) {P Q : MvPolynomial ι K}
    (hP : CoeffsIn η.R P) (hQ : CoeffsIn η.R Q) (h : gaussNorm c η Q ≠ 0) :
    gaussValuation i v c η (evalHom i v P / evalHom i v Q) = gaussNorm c η P / gaussNorm c η Q := by
  have hx : evalHom i v P / evalHom i v Q ∈ gaussLocalizationSet i v c η := ⟨P, Q, hP, hQ, h, rfl⟩
  unfold gaussValuation; rw [dif_pos hx]
  obtain ⟨h1, h2, h3, h4⟩ := hx.choose_spec.choose_spec
  exact gaussNorm_div_eq_of_evalHom_div_eq hWeightedBoundProperties hV hc h1 h2 hP hQ h3 h h4.symm

theorem gaussValuation_evalHom (hWeightedBoundProperties : WeightedBoundProperties vk) [Finite ι] (hV : IsPurelyTranscendentalBy i v) (hc : ∀ a, 0 ≤ c a) {P : MvPolynomial ι K}
    (hP : CoeffsIn η.R P) : gaussValuation i v c η (evalHom i v P) = gaussNorm c η P := by
  have := gaussValuation_div_evalHom hWeightedBoundProperties hV hc hP coeffsIn_one (by rw [gaussNorm_one]; exact one_ne_zero) (i := i) (v := v)
  rwa [map_one, div_one, gaussNorm_one, div_one] at this

theorem gaussNorm_pos {P : MvPolynomial ι K} (h : gaussNorm c η P ≠ 0) : 0 < gaussNorm c η P :=
  lt_of_le_of_ne (gaussNorm_nonneg c η P) (Ne.symm h)

noncomputable def gaussExtension (hWeightedBoundProperties : WeightedBoundProperties vk) [Finite ι] (hV : IsPurelyTranscendentalBy i v) (hc : ∀ a, 0 ≤ c a) : SeminormPoint vk K' where
  R := gaussLocalization (η := η) hWeightedBoundProperties hV hc
  v := gaussValuation i v c η
  junk := fun x hx => by unfold gaussValuation; rw [dif_neg (show x ∉ gaussLocalizationSet i v c η from hx)]
  nonneg := fun x => by
    unfold gaussValuation; split_ifs
    · exact div_nonneg (gaussNorm_nonneg _ _ _) (gaussNorm_nonneg _ _ _)
    · exact le_rfl
  one := by
    have := gaussValuation_evalHom hWeightedBoundProperties hV hc (coeffsIn_one (S := η.R)) (i := i) (v := v) (c := c) (ι := ι)
    rwa [map_one, gaussNorm_one] at this
  mul := fun x hx y hy => by
    obtain ⟨P, Q, hP, hQ, h, rfl⟩ : x ∈ gaussLocalizationSet i v c η := hx
    obtain ⟨P', Q', hP', hQ', h', rfl⟩ : y ∈ gaussLocalizationSet i v c η := hy
    have hne : gaussNorm c η (Q * Q') ≠ 0 := by rw [gaussNorm_mul c η hWeightedBoundProperties hc hQ hQ']; exact mul_ne_zero h h'
    rw [div_mul_div_comm, ← map_mul, ← map_mul, gaussValuation_div_evalHom hWeightedBoundProperties hV hc (coeffsIn_mul hP hP') (coeffsIn_mul hQ hQ') hne,
      gaussValuation_div_evalHom hWeightedBoundProperties hV hc hP hQ h, gaussValuation_div_evalHom hWeightedBoundProperties hV hc hP' hQ' h', gaussNorm_mul c η hWeightedBoundProperties hc hP hP',
      gaussNorm_mul c η hWeightedBoundProperties hc hQ hQ', mul_div_mul_comm]
  add := fun x hx y hy => by
    obtain ⟨P, Q, hP, hQ, h, rfl⟩ : x ∈ gaussLocalizationSet i v c η := hx
    obtain ⟨P', Q', hP', hQ', h', rfl⟩ : y ∈ gaussLocalizationSet i v c η := hy
    have hne : gaussNorm c η (Q * Q') ≠ 0 := by rw [gaussNorm_mul c η hWeightedBoundProperties hc hQ hQ']; exact mul_ne_zero h h'
    rw [div_add_div _ _ (evalHom_ne_zero_of_gaussNorm_ne_zero hV h) (evalHom_ne_zero_of_gaussNorm_ne_zero hV h'), ← map_mul, ← map_mul, ← map_mul, ← map_add,
      gaussValuation_div_evalHom hWeightedBoundProperties hV hc (coeffsIn_add (coeffsIn_mul hP hQ') (coeffsIn_mul hQ hP')) (coeffsIn_mul hQ hQ') hne,
      gaussValuation_div_evalHom hWeightedBoundProperties hV hc hP hQ h, gaussValuation_div_evalHom hWeightedBoundProperties hV hc hP' hQ' h', gaussNorm_mul c η hWeightedBoundProperties hc hQ hQ']
    have hq := gaussNorm_pos h
    have hq' := gaussNorm_pos h'
    rw [div_le_iff₀ (mul_pos hq hq')]
    refine (gaussNorm_add_le c η hc (coeffsIn_mul hP hQ') (coeffsIn_mul hQ hP')).trans ?_
    rw [gaussNorm_mul c η hWeightedBoundProperties hc hP hQ', gaussNorm_mul c η hWeightedBoundProperties hc hQ hP', max_mul_of_nonneg _ _ (mul_pos hq hq').le]
    apply max_le_max
    · apply le_of_eq; field_simp
    · apply le_of_eq; field_simp
  triv := by
    have key : ∀ r : k, gaussValuation i v c η (algebraMap k K' r) = η.v (algebraMap k K r) := fun r => by
      have e : algebraMap k K' r = evalHom i v (MvPolynomial.C (algebraMap k K r)) := by simp
      rw [e, gaussValuation_evalHom hWeightedBoundProperties hV hc (coeffsIn_C (η.algebraMap_mem_support r)), gaussNorm_C]
    rcases η.triv with ht | ht
    · left; intro r; rw [key, ht]
    · right; intro r hr; rw [key, ht r hr]
  supp := fun x hx => by
    obtain ⟨P, Q, hP, hQ, h, rfl⟩ : x ∈ gaussLocalizationSet i v c η := hx
    rw [gaussValuation_div_evalHom hWeightedBoundProperties hV hc hP hQ h]
    constructor
    · intro h0 hU
      have hP0 : gaussNorm c η P = 0 := by
        rcases div_eq_zero_iff.mp h0 with h0 | h0
        · exact h0
        · exact absurd h0 h
      obtain ⟨P', Q', hP', hQ', h', he⟩ : (evalHom i v P / evalHom i v Q)⁻¹ ∈ gaussLocalizationSet i v c η := hU.2.2
      have hmul : evalHom i v (P * P') / evalHom i v (Q * Q') = evalHom i v 1 / evalHom i v 1 := by
        rw [map_mul, map_mul, ← div_mul_div_comm, ← he, mul_inv_cancel₀ hU.2.1, map_one, div_one]
      have hne : gaussNorm c η (Q * Q') ≠ 0 := by rw [gaussNorm_mul c η hWeightedBoundProperties hc hQ hQ']; exact mul_ne_zero h h'
      have := gaussNorm_div_eq_of_evalHom_div_eq hWeightedBoundProperties hV hc (coeffsIn_mul hP hP') (coeffsIn_mul hQ hQ') coeffsIn_one coeffsIn_one hne
        (by rw [gaussNorm_one]; exact one_ne_zero) hmul
      rw [gaussNorm_mul c η hWeightedBoundProperties hc hP hP', hP0, zero_mul, zero_div, gaussNorm_one, div_one] at this
      exact zero_ne_one this
    · intro hnU
      by_contra h0
      have hP0 : gaussNorm c η P ≠ 0 := fun e => h0 (by rw [e, zero_div])
      apply hnU
      refine ⟨⟨P, Q, hP, hQ, h, rfl⟩, div_ne_zero (evalHom_ne_zero_of_gaussNorm_ne_zero hV hP0) (evalHom_ne_zero_of_gaussNorm_ne_zero hV h), ?_⟩
      rw [inv_div]; exact ⟨Q, P, hQ, hP, hP0, rfl⟩

theorem isGaussExtension_gaussExtension (hWeightedBoundProperties : WeightedBoundProperties vk) [Finite ι] (hV : IsPurelyTranscendentalBy i v) (hc : ∀ a, 0 ≤ c a) :
    IsGaussExtension i v c η (gaussExtension (η := η) hWeightedBoundProperties hV hc) := by
  have hR : ∀ f, f ∈ η.R ↔ i f ∈ gaussLocalizationSet i v c η := by
    intro f; constructor
    · intro hf; have := evalHom_mem_gaussLocalizationSet (i := i) (v := v) (c := c) (coeffsIn_C (ι := ι) hf); simpa using this
    · rintro ⟨P, Q, hP, hQ, h, he⟩
      have h1 : evalHom i v (MvPolynomial.C f * Q) = evalHom i v P := by
        rw [map_mul, MvPolynomial.eval₂Hom_C]
        show i f * evalHom i v Q = evalHom i v P
        rw [he, div_mul_cancel₀ _ (evalHom_ne_zero_of_gaussNorm_ne_zero hV h)]
      have h2 := eval₂Hom_injective_of_isPurelyTranscendentalBy i v hV h1
      obtain ⟨d, hd⟩ := exists_gaussNorm_eq c η hc Q
      have hqd : η.v (Q.coeff d) ≠ 0 := by intro e; apply h; rw [hd, e, zero_mul]
      have hu := isUnitIn_of_toFun_ne_zero η (hQ d) hqd
      have h3 : f * Q.coeff d = P.coeff d := by rw [← h2, MvPolynomial.coeff_C_mul]
      have : f = P.coeff d * (Q.coeff d)⁻¹ := by rw [← h3, mul_inv_cancel_right₀ hu.2.1]
      rw [this]; exact η.R.mul_mem (hP d) hu.2.2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · ext f; rw [Subalgebra.mem_comap]; exact hR f
  · intro f
    by_cases hf : f ∈ η.R
    · show η.v f = gaussValuation i v c η (i f)
      have : i f = evalHom i v (MvPolynomial.C f) := by simp
      rw [this, gaussValuation_evalHom hWeightedBoundProperties hV hc (coeffsIn_C hf), gaussNorm_C]
    · rw [η.junk f hf]; show 0 = gaussValuation i v c η (i f); unfold gaussValuation; rw [dif_neg (fun h => hf ((hR f).2 h))]
  · refine Algebra.adjoin_le ?_
    rintro _ (⟨f, hf, rfl⟩ | ⟨a, rfl⟩)
    · exact (hR f).1 hf
    · have e : v a = evalHom i v (MvPolynomial.X a) := by simp
      rw [e]; exact evalHom_mem_gaussLocalizationSet (coeffsIn_X a)
  · intro x hx
    obtain ⟨P, Q, hP, hQ, h, rfl⟩ : x ∈ gaussLocalizationSet i v c η := hx
    refine ⟨evalHom i v P, eval₂_mem_adjoin_of_coeffsIn i v hP, evalHom i v Q, eval₂_mem_adjoin_of_coeffsIn i v hQ, ?_, rfl⟩
    refine isUnitIn_of_toFun_ne_zero (gaussExtension (η := η) hWeightedBoundProperties hV hc) (evalHom_mem_gaussLocalizationSet hQ) ?_
    show gaussValuation i v c η (evalHom i v Q) ≠ 0
    rw [gaussValuation_evalHom hWeightedBoundProperties hV hc hQ]; exact h
  · intro a; show gaussValuation i v c η (v a) = c a
    have : v a = evalHom i v (MvPolynomial.X a) := by simp
    rw [this, gaussValuation_evalHom hWeightedBoundProperties hV hc (coeffsIn_X a), gaussNorm_X c η hc a]
  · intro P hP d
    show _ ≤ gaussValuation i v c η (evalHom i v P)
    rw [gaussValuation_evalHom hWeightedBoundProperties hV hc hP]
    exact le_gaussNorm c η P d

end

theorem existsUnique_isGaussExtension (hWeightedBoundProperties : WeightedBoundProperties vk) {ι : Type} [Finite ι] (i : K →ₐ[k] K') (v : ι → K') (c : ι → ℝ)
    (η : SeminormPoint vk K) (hV : IsPurelyTranscendentalBy i v) (hc : ∀ a, 0 < c a) : ∃! η', IsGaussExtension i v c η η' :=
  ⟨_, isGaussExtension_gaussExtension hWeightedBoundProperties hV (fun a => (hc a).le), fun _ h₂ => eq_of_isGaussExtension h₂ (isGaussExtension_gaussExtension hWeightedBoundProperties hV (fun a => (hc a).le))⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties
