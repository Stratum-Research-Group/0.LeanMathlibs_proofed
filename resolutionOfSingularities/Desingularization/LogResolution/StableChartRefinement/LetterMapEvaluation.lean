import Desingularization.LogResolution.StableChartRefinement.LetterIndices
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
  {𝒜 : ChartAtlas k K v} {e : ℕ}

noncomputable def evalZero (R : Subring K) : MvPolynomial (Fin e) R →+* R := eval₂Hom (RingHom.id R) 0

theorem comp_evalZero (R : Subring K) (π : R →+* F) : π.comp (evalZero (e := e) R) = Desingularization.HenselianFunctions.evalPoint π 0 := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalZero, Desingularization.HenselianFunctions.evalPoint]
  · intro l; simp [evalZero, Desingularization.HenselianFunctions.evalPoint]

theorem evalZero_mem_valuationLtOneIdeal (R : Subring K) (hR : R ≤ v.integer) : ∀ x ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e, evalZero R x ∈ valuationLtOneIdeal v R hR := by
  intro x hx
  have : Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e ≤ (valuationLtOneIdeal v R hR).comap (evalZero R) := by
    rw [Desingularization.HenselianFunctions.maximalIdealMvPolynomial, Ideal.span_le]
    rintro _ ⟨r, hr, rfl⟩
    show evalZero R (C r) ∈ valuationLtOneIdeal v R hR
    simpa [evalZero, mem_valuationLtOneIdeal_iff] using hr
  exact this hx

theorem isAdmissible_of_mem_points {j : 𝒜.ι} {π : 𝒜.R j →+* F} (hπ : π ∈ 𝒜.centredPoints F j) : Desingularization.HenselianFunctions.IsAdmissible (valuationLtOneIdeal v (𝒜.R j) (𝒜.R_le j)) π :=
  ⟨fun r => (hπ.2.1 r).1, fun r hr => (hπ.2.1 r).2 hr⟩

theorem letterExtension_evalPoint_eq_of_act_eq (hL : HasIsometricGaussPoints k v F) {i j : 𝒜.ι} {ℓ : ParametrizedPointMap k v F e} {ν : 𝒜.R j}
    {T : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → (𝒜.R i →+* F)} (hT : IsLetterExtension 𝒜 ℓ i j ν T)
    (hij : 𝒜.R i ≤ 𝒜.R j) (f : 𝒜.R i)
    (hf : ∀ P s, IsIsometricPoint v P → (∀ l, ‖s l‖ ≤ 1) → ℓ.act P s (f : K) = P f)
    {π : 𝒜.R j →+* F} (hπ : π ∈ 𝒜.centredPoints F j) {s : Fin e → F} (hs : ∀ l, ‖π ν * s l‖ ≤ 1) :
    T (Desingularization.HenselianFunctions.evalPoint π fun l => π ν * s l) f = π (Subring.inclusion hij f) := by
  obtain ⟨⟨τ, hτ1, -, hτ3, -⟩, -, hact⟩ := hT
  obtain ⟨c, hc⟩ := hτ3 f
  have hF₁ : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (fun π' => T π' f) (C c) := hτ1 f (C c) hc.symm
  have hR := IsPresentedFunction.existsUnique_henselSolution_and_approx.2.1 (MvPolynomial (Fin e) (𝒜.R j)) F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e)
  have hF₂ : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (fun π' => π' (C (Subring.inclusion hij f))) (C (Subring.inclusion hij f)) :=
    hR.1 _
  obtain ⟨⟨P, hP⟩, hL2⟩ := hL
  obtain ⟨s₀, hs₀⟩ := hL2 P hP e
  have hPf : T (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s₀ l) f = P (f : K) := by
    have := congrArg (fun g : 𝒜.R i →+* F => g f) (hact P s₀ hP hs₀.1)
    rw [this]; exact hf P s₀ hP hs₀.1
  by_cases hν : (ν : K) = 0
  · have hν' : ν = 0 := Subtype.ext hν
    have hπν : π ν = 0 := by rw [hν', map_zero]
    simp only [hπν, zero_mul]
    have hG₁ := isPresentedFunctionWithResidue_comp (evalZero (e := e) (𝒜.R j)) (evalZero_mem_valuationLtOneIdeal (𝒜.R j) (𝒜.R_le j))
      (isGround_groundIn_of_map 𝒜 j _ (by rintro _ ⟨r, hr, rfl⟩; simpa [evalZero] using (show (r : K) ∈ 𝒜.gr from hr))) hF₁
    have hG₂ := IsPresentedFunction.const (F := F) (g := groundIn 𝒜.gr (𝒜.R j)) (I := valuationLtOneIdeal v (𝒜.R j) (𝒜.R_le j)) (Subring.inclusion hij f)
    have key := eq_of_eq_at_restrictPoint 𝒜 j hP hG₁ hG₂ ?_ π (isAdmissible_of_mem_points hπ)
    · simp only [comp_evalZero] at key
      have e0 : (fun _ : Fin e => (0 : F)) = 0 := rfl
      rw [e0]; exact key
    · simp only [comp_evalZero]
      have e0 : (0 : Fin e → F) = fun l => P (ν : K) * s₀ l := by funext l; simp [hν]
      rw [e0, hPf]; rfl
  · have key := eq_of_eq_at_isGaussPoint 𝒜 j ν hν hP hs₀ hF₁ hF₂ ?_ _ (isAdmissible_evalPoint_of_mem_centredPoints 𝒜 hπ _ hs)
    · rw [key]; simp [Desingularization.HenselianFunctions.evalPoint]
    · rw [hPf]; simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]

end

variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

theorem norm_apply_eq_of_isIsometricPoint {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometricPoint (adjoinValuation K a) P) (z : adjoinTuple K a) : ‖P z‖ = ‖(z : Ω)‖ := by
  have h := hP z
  have h' : adjoinValuation K a z = ‖(z : Ω)‖₊ := rfl
  rw [h'] at h
  have := congrArg (fun r : ℝ≥0 => (r : ℝ)) h
  simpa using this

theorem exists_isometric_algEquiv_extending (hB : IsLargeHahnField k Ω) (hK : IsSmallFiniteTypeOverGround κg K) {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometricPoint (adjoinValuation K a) P) :
    ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ f : adjoinTuple K a, j f = P f :=
  hB.ext (adjoinTuple K a) (hK.2.adjoinTuple a) P (norm_apply_eq_of_isIsometricPoint hP)

theorem familyLetter_act_eq_of_eq_tuple (hB : IsLargeHahnField k Ω) (hK : IsSmallFiniteTypeOverGround κg K) (Lt : ExtendedLetters K a FF ℓA Θ Θi) (b : Bool) (t : Fin n)
    (P : adjoinTuple K a →ₐ[k] Ω) (s : Fin e → Ω) (hP : IsIsometricPoint (adjoinValuation K a) P) (i : Fin N) (f : adjoinTuple K a) (hf : (f : Ω) = a i) :
    (Lt.φ' b t).act P s f = P f := by
  obtain ⟨j, hj, hjP⟩ := exists_isometric_algEquiv_extending hB hK hP
  rw [Lt.hφ b t P s j hj hjP f, ← hjP f, hf]
  congr 1
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [AlgEquiv.symm_apply_eq]; exact ((FF t).apply_param_eq i).symm
  · simp only [if_true]; exact (FF t).apply_param_eq i

namespace ChartTower
variable [CompleteSpace Ω] [IsAlgClosed Ω] {S : ProductChartAtlas κg K a} {TH : ShiftLetterData k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTower S TH Lt)

theorem letterMap_apply_tuple_eq (c : Fin (numLetters n nA)) (hc : ∀ P s, IsIsometricPoint (adjoinValuation K a) P → (∀ l, ‖s l‖ ≤ 1) → ∀ i (f : adjoinTuple K a),
      (f : Ω) = a i → (letters Lt c).act P s f = P f)
    {Q : S.𝒜.R (D.j 0) →+* Ω} (hQ : Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j 1)) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖₊ ≤ D.ρ)
    (i : Fin N) (f : S.𝒜.R (D.j 0)) (hf : ((f : adjoinTuple K a) : Ω) = a i) : D.m c s Q f = Q f := by
  obtain ⟨h, π, hπ, rfl⟩ := hQ
  obtain ⟨ν, T, hT, hρν, hπν, hm⟩ := D.ind c 0 (by norm_num)
  rw [hm h le_rfl π hπ s hs]
  have := letterExtension_evalPoint_eq_of_act_eq D.hL hT h f (fun P s' hP hs' => hc P s' hP hs' i f hf) hπ (fun l => D.norm_mul_le_one (hπν π hπ) hρν (hs l))
  simp only [RingHom.comp_apply]
  convert this using 2
  exact Subtype.ext rfl

theorem letterMaps_apply_tuple_eq_of_mem_level_one : ∀ Q ∈ D.level 1, ∀ i (f : centerSubalgebraSupAdjoin D.baseChart a), (f : Ω) = a i →
    (∀ b s, (∀ i, ‖s i‖₊ ≤ D.ρ) → D.thetaAction b s Q f = Q f) ∧ (∀ b t, D.familyAction b t Q f = Q f) ∧
    ∀ l' c, ‖c‖₊ ≤ D.ρ → D.extraLetterAction l' c Q f = Q f := by
  intro Q hQ i f hf
  have hQ5 : ringHomOfAlgHom D.hasSameElements_base Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (4 + 1)) := hQ
  have hQ1 : ringHomOfAlgHom D.hasSameElements_base Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j 1) := D.atlasLevel_subset_of_le (by norm_num) hQ5
  have hf' : (((D.hasSameElements_base.ringEquiv.symm f : S.𝒜.R (D.j 0)) : adjoinTuple K a) : Ω) = a i := by simpa using hf
  have key : ∀ Q' : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω, ∀ c s, (∀ i, ‖s i‖₊ ≤ D.ρ) → ringHomOfAlgHom D.hasSameElements_base Q' = D.m c s (ringHomOfAlgHom D.hasSameElements_base Q) →
      (∀ P s, IsIsometricPoint (adjoinValuation K a) P → (∀ l, ‖s l‖ ≤ 1) → ∀ i (f : adjoinTuple K a), (f : Ω) = a i → (letters Lt c).act P s f = P f) →
      Q' f = Q f := by
    intro Q' c s hs he hc
    have h1 := congrArg (fun g => g (D.hasSameElements_base.ringEquiv.symm f)) he
    simp only [ringHomOfAlgHom_apply, RingEquiv.apply_symm_apply] at h1
    rw [h1, D.letterMap_apply_tuple_eq c hc hQ1 hs i _ hf']
    simp
  refine ⟨fun b s hs => ?_, fun b t => ?_, fun l' c hc => ?_⟩
  · refine key _ (thetaLetterIndex n nA b) s hs (D.ringHomOfAlgHom_shiftMap (by norm_num) hQ5 hs).1 ?_
    intro P s' hP hs' i' f' hf''; rw [letterOfIndex_shiftIndex]; exact (Lt.hΘ b P s' hP hs').2 i' f' hf''
  · refine key _ (phiLetterIndex n nA b t) _ (fun _ => by simp) (D.ringHomOfAlgHom_automorphismMap (by norm_num) hQ5).1 ?_
    intro P s' hP _ i' f' hf''; rw [letterOfIndex_automorphismIndex]; exact familyLetter_act_eq_of_eq_tuple D.hB D.hK Lt b t P s' hP i' f' hf''
  · refine key _ (letterIndex n nA l') _ (fun _ => hc) (D.ringHomOfAlgHom_axisMap (by norm_num) hQ5 hc).1 ?_
    intro P s' hP hs' i' f' hf''; rw [letterOfIndex_axisIndex]; exact (Lt.hA l' P s' hP hs').2 i' f' hf''

end ChartTower
end Desingularization.LogResolution.PushedBall.ChartPointTower
