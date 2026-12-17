import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerLevelSets
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
  {𝒜 : ValuationAtlas k K v} {e : ℕ}

noncomputable def evalZero (R : Subring K) : MvPolynomial (Fin e) R →+* R := eval₂Hom (RingHom.id R) 0

theorem comp_evalZero (R : Subring K) (π : R →+* F) : π.comp (evalZero (e := e) R) = evalPoint π 0 := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalZero, evalPoint]
  · intro l; simp [evalZero, evalPoint]

theorem evalZero_mem_ltOneIdeal (R : Subring K) (hR : R ≤ v.integer) : ∀ x ∈ extendedMaximalIdeal v R e, evalZero R x ∈ ltOneIdeal v R hR := by
  intro x hx
  have : extendedMaximalIdeal v R e ≤ (ltOneIdeal v R hR).comap (evalZero R) := by
    rw [extendedMaximalIdeal, Ideal.span_le]
    rintro _ ⟨r, hr, rfl⟩
    show evalZero R (C r) ∈ ltOneIdeal v R hR
    simpa [evalZero, mem_ltOneIdeal_iff] using hr
  exact this hx

theorem isAdmissiblePoint_ltOneIdeal_of_mem_centredPoints {j : 𝒜.ι} {π : 𝒜.R j →+* F} (hπ : π ∈ 𝒜.centredPoints F j) : IsAdmissiblePoint (ltOneIdeal v (𝒜.R j) (𝒜.R_le j)) π :=
  ⟨fun r => (hπ.2.1 r).1, fun r hr => (hπ.2.1 r).2 hr⟩

theorem letterExtension_apply_eq_of_act_eq (hL : ContainsGaussPoints k v F) {i j : 𝒜.ι} {ℓ : EntireLetter k v F e} {ν : 𝒜.R j}
    {T : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → (𝒜.R i →+* F)} (hT : IsLetterExtension 𝒜 ℓ i j ν T)
    (hij : 𝒜.R i ≤ 𝒜.R j) (f : 𝒜.R i)
    (hf : ∀ P s, IsIsometricPoint v P → (∀ l, ‖s l‖ ≤ 1) → ℓ.act P s (f : K) = P f)
    {π : 𝒜.R j →+* F} (hπ : π ∈ 𝒜.centredPoints F j) {s : Fin e → F} (hs : ∀ l, ‖π ν * s l‖ ≤ 1) :
    T (evalPoint π fun l => π ν * s l) f = π (Subring.inclusion hij f) := by
  obtain ⟨⟨τ, hτ1, -, hτ3⟩, -, hact⟩ := hT
  obtain ⟨c, hc⟩ := hτ3 f
  have hF₁ : IsHenselianFunctionWithResidue (extendedMaximalIdeal v (𝒜.R j) e) (fun π' => T π' f) (C c) := hτ1 f (C c) hc.symm
  have hR := henselianFunction_properties.2.1 (MvPolynomial (Fin e) (𝒜.R j)) F (extendedMaximalIdeal v (𝒜.R j) e)
  have hF₂ : IsHenselianFunctionWithResidue (extendedMaximalIdeal v (𝒜.R j) e) (fun π' => π' (C (Subring.inclusion hij f))) (C (Subring.inclusion hij f)) :=
    hR.1 _
  obtain ⟨⟨P, hP⟩, hL2⟩ := hL
  obtain ⟨s₀, hs₀⟩ := hL2 P hP e
  have hPf : T (evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s₀ l) f = P (f : K) := by
    have := congrArg (fun g : 𝒜.R i →+* F => g f) (hact P s₀ hP hs₀.1)
    rw [this]; exact hf P s₀ hP hs₀.1
  by_cases hν : (ν : K) = 0
  · have hν' : ν = 0 := Subtype.ext hν
    have hπν : π ν = 0 := by rw [hν', map_zero]
    simp only [hπν, zero_mul]
    have hG₁ := henselianFunction_comp (evalZero (e := e) (𝒜.R j)) (evalZero_mem_ltOneIdeal (𝒜.R j) (𝒜.R_le j)) hF₁
    have hG₂ := (henselianFunction_properties.2.1 (𝒜.R j) F (ltOneIdeal v (𝒜.R j) (𝒜.R_le j))).1 (Subring.inclusion hij f)
    have key := eq_of_henselian_eq_at_point 𝒜 j hP hG₁ hG₂ ?_ π (isAdmissiblePoint_ltOneIdeal_of_mem_centredPoints hπ)
    · simp only [comp_evalZero] at key
      have e0 : (fun _ : Fin e => (0 : F)) = 0 := rfl
      rw [e0]; exact key
    · simp only [comp_evalZero]
      have e0 : (0 : Fin e → F) = fun l => P (ν : K) * s₀ l := by funext l; simp [hν]
      rw [e0, hPf]; rfl
  · have key := eq_of_henselian_eq_at_mvPolynomial_point 𝒜 j ν hν hP hs₀ hF₁ hF₂ ?_ _ (isAdmissiblePoint_evalPoint_of_mem_centredPoints 𝒜 hπ _ hs)
    · rw [key]; simp [evalPoint]
    · rw [hPf]; simp [evalPoint, restrictPoint]

end

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e} {p : ℕ}

theorem norm_apply_eq_of_isIsometricPoint {P : adjoinParams K a →ₐ[k] Ω} (hP : IsIsometricPoint (adjoinValuation K a) P) (z : adjoinParams K a) : ‖P z‖ = ‖(z : Ω)‖ := by
  have h := hP z
  have h' : adjoinValuation K a z = ‖(z : Ω)‖₊ := rfl
  rw [h'] at h
  have := congrArg (fun r : ℝ≥0 => (r : ℝ)) h
  simpa using this

theorem exists_algEquiv_norm_eq_of_isIsometricPoint (hB : IsLargeExtension k Ω) (hK : Algebra.EssFiniteType k K) {P : adjoinParams K a →ₐ[k] Ω} (hP : IsIsometricPoint (adjoinValuation K a) P) :
    ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ f : adjoinParams K a, j f = P f :=
  hB.ext (adjoinParams K a) (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction.trdeg_adjoinParams_lt_countable_cardinal K a hK) P (norm_apply_eq_of_isIsometricPoint hP)

theorem familyLetter_act_apply_eq (hB : IsLargeExtension k Ω) (hK : Algebra.EssFiniteType k K) (Lt : AdjoinedLetters K a FF ℓA Θ Θi) (b : Bool) (t : Fin n)
    (P : adjoinParams K a →ₐ[k] Ω) (s : Fin e → Ω) (hP : IsIsometricPoint (adjoinValuation K a) P) (i : Fin N) (f : adjoinParams K a) (hf : (f : Ω) = a i) :
    (Lt.φ' b t).act P s f = P f := by
  obtain ⟨j, hj, hjP⟩ := exists_algEquiv_norm_eq_of_isIsometricPoint hB hK hP
  rw [Lt.hφ b t P s j hj hjP f, ← hjP f, hf]
  congr 1
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [AlgEquiv.symm_apply_eq]; exact ((FF t).map_param i).symm
  · simp only [if_true]; exact (FF t).map_param i

namespace TowerData
variable [CompleteSpace Ω] [IsAlgClosed Ω] {S : ProductAtlas K a} {TH : ThetaPushProperties k Ω p K a FF Θ Θi} {Lt : AdjoinedLetters K a FF ℓA Θ Θi} (D : TowerData S TH Lt)

theorem action_apply_eq_of_letter_act_eq (c : Fin (numLetters n nA)) (hc : ∀ P s, IsIsometricPoint (adjoinValuation K a) P → (∀ l, ‖s l‖ ≤ 1) → ∀ i (f : adjoinParams K a),
      (f : Ω) = a i → (letters Lt c).act P s f = P f)
    {Q : S.𝒜.R (D.j 0) →+* Ω} (hQ : Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j 1)) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖₊ ≤ D.ρ)
    (i : Fin N) (f : S.𝒜.R (D.j 0)) (hf : ((f : adjoinParams K a) : Ω) = a i) : D.m c s Q f = Q f := by
  obtain ⟨h, π, hπ, rfl⟩ := hQ
  obtain ⟨ν, T, hT, hρν, hπν, hm⟩ := D.ind c 0 (by norm_num)
  rw [hm h le_rfl π hπ s hs]
  have := letterExtension_apply_eq_of_act_eq D.hL hT h f (fun P s' hP hs' => hc P s' hP hs' i f hf) hπ (fun l => D.norm_mul_le_one (hπν π hπ) hρν (hs l))
  simp only [RingHom.comp_apply]
  convert this using 2
  exact Subtype.ext rfl

theorem thetaAction_familyAction_axisAction_apply_eq : ∀ Q ∈ D.levelSet 1, ∀ i (f : productChartRing D.baseChart a), (f : Ω) = a i →
    (∀ b s, (∀ i, ‖s i‖₊ ≤ D.ρ) → D.thetaAction b s Q f = Q f) ∧ (∀ b t, D.familyAction b t Q f = Q f) ∧
    ∀ l' c, ‖c‖₊ ≤ D.ρ → D.axisAction l' c Q f = Q f := by
  intro Q hQ i f hf
  have hQ5 : toRingHom D.sameElementsBase Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (4 + 1)) := hQ
  have hQ1 : toRingHom D.sameElementsBase Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j 1) := D.extendablePoints_chartIndex_antitone (by norm_num) hQ5
  have hf' : (((D.sameElementsBase.ringEquiv.symm f : S.𝒜.R (D.j 0)) : adjoinParams K a) : Ω) = a i := by simpa using hf
  have key : ∀ Q' : productChartRing D.baseChart a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, ∀ c s, (∀ i, ‖s i‖₊ ≤ D.ρ) → toRingHom D.sameElementsBase Q' = D.m c s (toRingHom D.sameElementsBase Q) →
      (∀ P s, IsIsometricPoint (adjoinValuation K a) P → (∀ l, ‖s l‖ ≤ 1) → ∀ i (f : adjoinParams K a), (f : Ω) = a i → (letters Lt c).act P s f = P f) →
      Q' f = Q f := by
    intro Q' c s hs he hc
    have h1 := congrArg (fun g => g (D.sameElementsBase.ringEquiv.symm f)) he
    simp only [toRingHom_apply, RingEquiv.apply_symm_apply] at h1
    rw [h1, D.action_apply_eq_of_letter_act_eq c hc hQ1 hs i _ hf']
    simp
  refine ⟨fun b s hs => ?_, fun b t => ?_, fun l' c hc => ?_⟩
  · refine key _ (thetaIndex n nA b) s hs (D.toRingHom_thetaAction (by norm_num) hQ5 hs).1 ?_
    intro P s' hP hs' i' f' hf''; rw [letters_thetaIndex]; exact (Lt.hΘ b P s' hP hs').2 i' f' hf''
  · refine key _ (familyIndex n nA b t) _ (fun _ => by simp) (D.toRingHom_familyAction (by norm_num) hQ5).1 ?_
    intro P s' hP _ i' f' hf''; rw [letters_familyIndex]; exact familyLetter_act_apply_eq D.hB D.hK Lt b t P s' hP i' f' hf''
  · refine key _ (letterIndex n nA l') _ (fun _ => hc) (D.toRingHom_axisAction (by norm_num) hQ5 hc).1 ?_
    intro P s' hP hs' i' f' hf''; rw [letters_letterIndex]; exact (Lt.hA l' P s' hP hs').2 i' f' hf''

end TowerData
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
