import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.PointLetters
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.EquivariantLipschitzLetters
open Set
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.TransformedEmbedding Desingularization.AbsorbingWords.NormalizedCharacterSystem Desingularization.LogResolution.AdditiveActions Desingularization.LogResolution.AdditiveActions.ValueWordFold Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.LogResolution.AdditiveWords.ResidueRationalFunction
universe u

theorem exists_inverse_letter_pair_of_isAttachedSystem (hCommutingAction : ExistsAdditiveActionCommutingWithMoves.{u, u, 0}) (hL : LettersEquivariantLipschitzComposable.{u})
    {k κ : Type u} [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime] [CharP k p]
    [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)] (hBig : IsLargeHahnField k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)} {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (hsmK : IsSmall K)
    {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (hG : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K.val a 1)
    {n : ℕ} (FF : Fin n → AutomorphismFamily κg K a) (hGrp : ∀ t, (FF t).HasGroupLaw) (t₀ : Fin n) (j₀ : Fin N)
    (sd : EntireAdditiveFamilyData (FF t₀) j₀) (ω : K)
    (hωT : ∀ g : Polynomial k, g ≠ 0 → ‖((Polynomial.aeval ω g : K) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ = 1)
    [Algebra k κg] [Algebra κg K] [IsScalarTower k κg K] {ι₀ : κg →ₐ[k] κ}
    (gK : HasResidueMap ι₀ (K.val : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)) (hγ : IsFFiniteSubfield (groundComapSubfield κg K))
    (hγ1 : ∀ c ∈ groundComapSubfield κg K, Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K c ≤ 1)
    (hroom : max (Cardinal.mk K) Cardinal.aleph0 < Cardinal.mk κ)
    {E : Type u} [NormedField E] [IsUltrametricDist E] [Algebra k E] (T : Fin n → Desingularization.AbsorbingWords.GaussFamily k E (normAbsoluteValue K) N)
    (hTA : ∀ t {b a' Q Q'}, (T t).IsTransformedEmbedding b a' Q Q' → (FF t).MovesTo b a' Q Q')
    (hAT : ∀ t {b a' Q Q'}, (FF t).MovesTo b a' Q Q' → (T t).IsTransformedEmbedding b a' Q Q')
    (hχT : ∀ f : K, ∀ t, (FF t).IsSemiInvariant (f : Desingularization.AbsorbingWords.RealHahnSeries κ) → ∃ χ : (Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K),
      ∀ a' Q', (T t).IsTransformedEmbedding true a' Q Q' → Q' f = Q f * χ a')
    (hΦT : ∀ f : K, (FF t₀).g f = f → (T t₀).Φ ((T t₀).ι f) = (T t₀).ι f)
    (hlink : ∀ t (c : κg), ‖(T t).Φ ((T t).ι (algebraMap κg K c)) - (T t).ι (algebraMap κg K c)‖ < 1)
    {nS : ℕ} (S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K (normAbsoluteValue K) ι₀) (GradedClassOver K (normAbsoluteValue K) ι₀) (Fin n) N nS)
    (hC : IsAttachedSystem T S) (hNil : S.ConnectedNilpotent)
    (hX : ∀ (R : S.AdditiveFamily t₀ j₀) (M : ℕ) (sh : List (((Fin n × Bool) × Fin M) ⊕ Bool)), IsBalancedWord sh →
      (∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver ι₀.fieldRange (S.L (S.xi y)) α →
        (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
        ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y)) →
      ∃ u h, ExtendsToOpenParameters S R sh u h ∧ HasPointLettersWithGround (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) T t₀ S M u h ω (groundComapSubfield κg K)) :
    ∃ (e : ℕ) (Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) e), 1 ≤ e ∧
      (Θ.gr = groundComapSubfield κg K ∧ Θi.gr = groundComapSubfield κg K) ∧
      PreservesResidueClass Θ ∧ PreservesResidueClass Θi ∧ IsInversePointMap Θ Θi ∧
      (∀ (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ z, ‖g z‖ = ‖z‖) →
        ∀ P s, PreservesValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → (∀ i, ‖s i‖ ≤ 1) →
        Θ.act ((g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp P) (fun i => g (s i)) =
          (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (Θ.act P s) ∧
        Θi.act ((g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp P) (fun i => g (s i)) =
          (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (Θi.act P s)) ∧
      (∀ P Q s s', PreservesValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → Desingularization.LogResolution.PushedBall.IsNear P Q → (∀ i, ‖s i‖ ≤ 1) →
        (∀ i, ‖s' i - s i‖ < 1) →
        Desingularization.LogResolution.PushedBall.IsNear (Θ.act P s) (Θ.act Q s') ∧ Desingularization.LogResolution.PushedBall.IsNear (Θi.act P s) (Θi.act Q s')) ∧
      (∀ P s c, PreservesValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → (∀ i, ‖s i‖ ≤ 1) → (∀ i, ‖c i‖ ≤ 1) →
        Desingularization.LogResolution.PushedBall.IsNear (Θ.act (Θ.act P s) c) (Θ.act P (s + c))) ∧
      (∀ P, PreservesValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → ∃ s, (∀ i, ‖s i‖ ≤ 1) ∧ ¬ Desingularization.LogResolution.PushedBall.IsNear P (Θ.act P s)) ∧
      (∀ t, (FF t).IsResiduallyTrivial → ∀ Q a' s Q₁ Q₂, PreservesValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) Q → (∀ i, ‖s i‖ ≤ 1) →
        (FF t).MovesTo true a' Q Q₁ → (FF t).MovesTo true a' (Θ.act Q s) Q₂ → Desingularization.LogResolution.PushedBall.IsNear (Θ.act Q₁ s) Q₂) ∧
      (∀ f : K, (∀ t, (FF t).IsSemiInvariant f) → (FF t₀).g f = f →
        ∀ P s, PreservesValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → (∀ i, ‖s i‖ ≤ 1) → Θ.act P s f = P f ∧ Θi.act P s f = P f) ∧
      ∃ D : ℕ, ∀ t, ∃ ψ : Fin e → Fin e ⊕ Fin e → Polynomial (Desingularization.AbsorbingWords.RealHahnSeries κ),
          (∀ l j i, (ψ l j).coeff i ∈ adjoinTuple K a ∧ ‖(ψ l j).coeff i‖ ≤ 1) ∧
          (∀ l j, (ψ l j).natDegree ≤ D) ∧
          (∀ l j, (ψ l (Sum.inr j)).coeff D = if l = j then 1 else 0) ∧
          ‖(Matrix.of fun l j => (ψ l (Sum.inl j)).coeff D).det‖ = 1 ∧
          ∀ z : Fin e ⊕ Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ i, ‖z i‖ ≤ 1) → (∀ l, ‖Desingularization.AbsorbingWords.characterEval p (ψ l) z‖ < 1) →
            ∀ Q₁ Q₂, (FF t).MovesTo true a K.val Q₁ →
              (FF t).MovesTo true a (Θ.act K.val fun j => z (Sum.inr j)) Q₂ →
              Desingularization.LogResolution.PushedBall.IsNear (Θ.act Q₁ fun j => z (Sum.inl j)) Q₂ := by
  haveI : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  have hT' : ∀ g : Polynomial k, g ≠ 0 → normAbsoluteValue K (Polynomial.aeval ω g) = 1 :=
    fun g hg => by rw [normAbsoluteValue_apply]; exact hωT g hg
  have htrK : ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K), ∃ g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ), ∀ f : K, (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) f = Q f :=
    fun Q hQ => exists_isometricAut_eq_of_mem_pointsOver hBig hsmK Q hQ
  have hGrpS : ∀ t, S.MovesCompose t := fun t => movesCompose_of_hasGroupLaw hC t (FF t) (hGrp t) (hTA t) (fun Q hQ _ => htrK Q hQ)
  have hact : ∀ {b a' Q Q'}, Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) → (T t₀).IsTransformedEmbedding b a' Q Q' →
      Q' = (if b then sd.ℓ else sd.ℓi).act Q ![a' j₀] :=
    fun hQ h => sd.act_eq _ _ _ _ (preservesValuation_of_mem_pointsOver hQ) (hTA t₀ h)
  have hgrT := movePreservesIndex_of_preservesResidueClass hC t₀ j₀ sd.ℓ sd.ℓi hact sd.gr
  have hinf := not_isRkFinite_matroid_fieldRange_of_max_mk_lt (K := K) ι₀ hroom
  obtain ⟨R⟩ := nonemptyAdditiveFamilyOfResiduallyTrivial ι₀.fieldRange κ _ _ _ (Fin n) N nS S hinf t₀ j₀ hgrT
    (move_move_eq_move_of_eq_add hC t₀ j₀ sd.ℓ sd.ℓi hact sd.add) (exists_isLegal_move_ne_of_not_isNear hC t₀ j₀ sd.ℓ sd.ℓi hact hG gK sd.ne)
  haveI : Nonempty (PointClassOver K (normAbsoluteValue K) ι₀) := ⟨pointClass (normAbsoluteValue K) K.val val_mem_pointsOver gK⟩
  obtain ⟨M, sh, u, h, hExt, e, α, Θb, hX', he1, hα, hΘ, hadd, hne, hcomm, hψ⟩ :=
    hCommutingAction ι₀.fieldRange κ _ _ _ (Fin n) p N nS S (RatFunc k) (fun y => ratFuncEmbeddingClass hC hT' y)
      (fun y y' c hyy => ratFuncEmbedding_congr hC hT' y y' c hyy) (fun σ y c => residueAut_ratFuncEmbedding hC hT' σ y c)
      hinf hGrpS hNil t₀ j₀ R
      (fun M sh u h => HasPointLettersWithGround (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) T t₀ S M u h ω (groundComapSubfield κg K))
      (fun M sh hBal hgen => hX R M sh hBal hgen)
  set A : GradedClassOver K (normAbsoluteValue K) ι₀ → Fin e → Fin (M * N) → κ :=
    fun ξ j i => ((ratFuncEmbedding hC hT' ξ (α j i) : S.L ξ) : κ) with hAdef
  have hres : ∀ j P (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (gP : HasResidueMap ι₀ P),
      (fun i => (P (ratFuncAlgHom hT' (α j i))).coeff 0) = A (S.xi (pointClass (normAbsoluteValue K) P hP gP)) j :=
    fun j P hP gP => funext fun i => (norm_le_one_and_coeff_zero_ratFunc hC hT' P hP gP (α j i)).2
  have hαW : ∀ y₀ j, MvPolynomial.aeval (A (S.xi y₀) j) (u y₀) ≠ 0 := fun y₀ j => hα y₀ j
  have hΘW : ∀ y₀ s (y : S.Fiber y₀), Θb s y.1 =
      ((Desingularization.AbsorbingWords.valueWord (h y₀) (fun _ => 1) (A (S.xi y₀)) s).1 y).1 := fun y₀ s y => hΘ y₀ s y
  have hXj : ∀ j, _ := fun j => hX' (fun i => ratFuncAlgHom hT' (α j i)) (fun i => ratFuncAlgHom_mem_adjoin hT' (α j i))
    (fun i => by
      have h1 : ((Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K (ratFuncAlgHom hT' (α j i)) : ℝ≥0) : ℝ) ≤ 1 :=
        (norm_le_one_and_coeff_zero_ratFunc hC hT' K.val val_mem_pointsOver gK (α j i)).1
      exact_mod_cast h1)
    (fun P hP gP => by rw [hres j P hP gP]; exact hα (pointClass (normAbsoluteValue K) P hP gP) j)
  choose ℓ ℓi hgl hgli hinvl hgrl hstep0 hsemi using hXj
  have hstep : ∀ j P hP gP (s : Desingularization.AbsorbingWords.RealHahnSeries κ), ‖s‖ ≤ 1 → ∃ hQ gQ,
      ((h (pointClass (normAbsoluteValue K) P hP gP) (A (S.xi (pointClass (normAbsoluteValue K) P hP gP)) j) (s.coeff 0)).1
        ⟨pointClass (normAbsoluteValue K) P hP gP, rfl⟩).1 = pointClass (normAbsoluteValue K) ((ℓ j).act P ![s]) hQ gQ := fun j P hP gP s hs => by
    have := hstep0 j P hP gP s hs
    rw [hres j P hP gP] at this
    exact this
  obtain ⟨hEL, hcompL⟩ := hL k K κ (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K)
  obtain ⟨Θ, Θi, hgΘ, hgΘi, hinvΘ, hgrΘ, hgrΘi, hfoldΘ⟩ :=
    hcompL (groundComapSubfield κg K) hγ hγ1 e ℓ ℓi hgrl (fun i => ⟨hgl i, hgli i, hinvl i⟩)
  have hfold : ∀ P s, IsIsometricPoint (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) P → (∀ i, ‖s i‖ ≤ 1) →
      Θ.act P s = (List.finRange e).foldr (fun i Q => (ℓ i).act Q ![s i]) P :=
    fun P s hP hs => (hfoldΘ P s hP hs).1
  have hEq := (hEL e Θ).1
  have hconj : ∀ P, P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) → ∃ J : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ z, ‖J z‖ = ‖z‖) ∧
      (J : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (K.val : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) = P := fun P hP => by
    obtain ⟨j, hj⟩ := htrK P hP
    exact ⟨j, fun z => Desingularization.AbsorbingWords.isometricAut.norm_apply j z, AlgHom.ext hj⟩
  have hK0 : IsIsometricPoint (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (K.val : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) := isIsometricPoint_of_mem_pointsOver val_mem_pointsOver
  refine ⟨e, Θ, Θi, he1, ⟨hgrΘ, hgrΘi⟩, hgΘ, hgΘi, hinvΘ, fun g hg P s hP hs =>
    ⟨(hEL e Θ).1 g hg P s (isIsometricPoint_of_mem_pointsOver (mem_pointsOver_of_preservesValuation hP)) hs,
      (hEL e Θi).1 g hg P s (isIsometricPoint_of_mem_pointsOver (mem_pointsOver_of_preservesValuation hP)) hs⟩,
    fun P Q s s' hP hn hs hs' => ⟨isNear_act_of_lipschitz Θ (hEL e Θ).2 (mem_pointsOver_of_preservesValuation hP) hn hs hs',
      isNear_act_of_lipschitz Θi (hEL e Θi).2 (mem_pointsOver_of_preservesValuation hP) hn hs hs'⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro P s c hP hs hc
    obtain ⟨J, hJ, rfl⟩ := hconj P (mem_pointsOver_of_preservesValuation hP)
    have hs0 : ∀ i, ‖J.symm (s i)‖ ≤ 1 := fun i => by rw [norm_algEquiv_symm_apply J hJ]; exact hs i
    have hc0 : ∀ i, ‖J.symm (c i)‖ ≤ 1 := fun i => by rw [norm_algEquiv_symm_apply J hJ]; exact hc i
    have key := isNear_act_act_add hExt A hαW Θb hΘW ℓ hstep Θ hfold hadd val_mem_pointsOver gK
      (fun i => J.symm (s i)) (fun i => J.symm (c i)) hs0 hc0
    rw [← isNear_comp_iff J hJ] at key
    rw [act_comp_eq_comp_act_symm Θ hEq J hJ _ hK0 s hs, act_comp_eq_comp_act_symm Θ hEq J hJ _ (isIsometricPoint_of_mem_pointsOver (act_mem_pointsOver Θ val_mem_pointsOver hs0)) c hc,
      act_comp_eq_comp_act_symm Θ hEq J hJ _ hK0 (s + c) (fun i => norm_add_le_one (hs i) (hc i))]
    have e2 : (fun i => J.symm ((s + c) i)) = (fun i => J.symm (s i)) + (fun i => J.symm (c i)) :=
      funext fun i => by simp only [Pi.add_apply, map_add]
    rw [e2]
    exact key
  · intro P hP
    obtain ⟨J, hJ, rfl⟩ := hconj P (mem_pointsOver_of_preservesValuation hP)
    obtain ⟨s₀, hs₀, hn₀⟩ := exists_not_isNear_act hExt A hαW Θb hΘW ℓ hstep Θ hfold hne val_mem_pointsOver gK
    refine ⟨fun i => J (s₀ i), fun i => by rw [hJ]; exact hs₀ i, fun hn => hn₀ ?_⟩
    rw [act_comp_eq_comp_act_symm Θ hEq J hJ _ hK0 _ (fun i => by rw [hJ]; exact hs₀ i)] at hn
    simp only [AlgEquiv.symm_apply_apply] at hn
    exact (isNear_comp_iff J hJ).1 hn
  · intro t hgt Q a' s Q₁ Q₂ hQ hs h1 h2
    obtain ⟨J, hJ, rfl⟩ := hconj Q (mem_pointsOver_of_preservesValuation hQ)
    have hQ₁ : Q₁ ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) := Desingularization.AbsorbingWords.GaussPointIsometries.mem_pointsOver_of_isTransformedEmbedding (hAT t h1)
    obtain ⟨J₁, hJ₁, hJ₁e⟩ := hconj Q₁ hQ₁
    have hJs : (J.symm : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp ((J : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (K.val : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)) =
        K.val := AlgHom.ext fun f => J.symm_apply_apply _
    have hs0 : ∀ i, ‖J.symm (s i)‖ ≤ 1 := fun i => by rw [norm_algEquiv_symm_apply J hJ]; exact hs i
    have h1' := movesTo_comp_isometry h1 J.symm (norm_algEquiv_symm_apply J hJ)
    have h2' := movesTo_comp_isometry h2 J.symm (norm_algEquiv_symm_apply J hJ)
    rw [hJs] at h1'
    rw [act_comp_eq_comp_act_symm Θ hEq J hJ _ hK0 s hs] at h2'
    have hJs2 : (J.symm : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp ((J : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp
        (Θ.act (K.val : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) fun i => J.symm (s i))) =
        Θ.act (K.val : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) fun i => J.symm (s i) := AlgHom.ext fun f => J.symm_apply_apply _
    rw [hJs2] at h2'
    have key := isNear_act_of_movePreservesIndex hExt A hαW Θb hΘW ℓ hstep Θ hfold hC hlink t
      (movePreservesIndex_of_isResiduallyTrivial hC t (FF t) hgt (hTA t)) hcomm val_mem_pointsOver gK hs0 (hAT t h1') (hAT t h2')
    have hQ₁' : IsIsometricPoint (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) ((J.symm : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q₁) :=
      isIsometricPoint_of_mem_pointsOver fun f => by
        change ‖J.symm (Q₁ f)‖ = _
        rw [norm_algEquiv_symm_apply J hJ]; exact hQ₁ f
    have e3 : Θ.act ((J.symm : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q₁) (fun i => J.symm (s i)) =
        (J.symm : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (Θ.act Q₁ s) := hEq J.symm (norm_algEquiv_symm_apply J hJ) Q₁ s
          (isIsometricPoint_of_mem_pointsOver hQ₁) hs
    rw [e3] at key
    exact (isNear_comp_iff J.symm (norm_algEquiv_symm_apply J hJ)).1 key
  · intro f hsm hfix P s hP hs
    have hχ : ∀ t, ∃ χ : (Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K), ∀ a' Q',
        (T t).IsTransformedEmbedding true a' Q Q' → Q' f = Q f * χ a' := fun t => hχT f t (hsm t)
    have hΦ := hΦT f hfix
    refine ⟨?_, ?_⟩
    · rw [hfold P s (isIsometricPoint_of_mem_pointsOver (mem_pointsOver_of_preservesValuation hP)) hs]
      exact foldr_act_apply_eq ℓ s hs f (fun j P' hP' s' hs' => (hsemi j f hχ hΦ P' hP' s' hs').1) _
        (mem_pointsOver_of_preservesValuation hP)
    · rw [(hfoldΘ P s (isIsometricPoint_of_mem_pointsOver (mem_pointsOver_of_preservesValuation hP)) hs).2]
      exact foldl_act_apply_eq ℓi s hs f (fun j P' hP' s' hs' => (hsemi j f hχ hΦ P' hP' s' hs').2) _
        (mem_pointsOver_of_preservesValuation hP)
  · have hLeg : S.IsLegal (pointClass (normAbsoluteValue K) K.val val_mem_pointsOver gK) (fun j => (a j).coeff 0) :=
      isLegal_of_isGaussPoint hC val_mem_pointsOver gK (isGaussPoint_of_isGaussTuple hG)
    choose ψb Dv a₁ a₂ Cg hCoef hu1 hu2 hdeg hlead hconn hzC hcC using
      fun t => hψ t (pointClass (normAbsoluteValue K) K.val val_mem_pointsOver gK) _ hLeg
    refine ⟨Finset.univ.sup fun t => Finset.univ.sup (Dv t), fun t => ?_⟩
    have hD : ∀ l, Dv t l ≤ Finset.univ.sup fun t => Finset.univ.sup (Dv t) := fun l =>
      (Finset.le_sup (f := Dv t) (Finset.mem_univ l)).trans
        (Finset.le_sup (f := fun t => Finset.univ.sup (Dv t)) (Finset.mem_univ t))
    have hk₁ : ∀ c : ι₀.fieldRange, algebraMap ι₀.fieldRange κ c ∈ (residueFieldOfAdjoin K a).toSubfield := fun c =>
      residueIntermediateField_le_residueFieldOfAdjoin a (defField_index_pointClass_subset_residueField hC K.val val_mem_pointsOver gK ((S.L _).algebraMap_mem c))
    have hle : (S.L (S.xi (pointClass (normAbsoluteValue K) K.val val_mem_pointsOver gK)) ⊔
        IntermediateField.adjoin ι₀.fieldRange (range fun j => (a j).coeff 0) :
          IntermediateField ι₀.fieldRange κ) ≤ (residueFieldOfAdjoin K a).toSubfield.toIntermediateField hk₁ :=
      sup_le (fun x hx => by
          have h1 : x ∈ (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField (K.val : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Set κ) := defField_index_pointClass_subset_residueField hC K.val val_mem_pointsOver gK hx
          have h2 : x ∈ residueFieldOfAdjoin K a := residueIntermediateField_le_residueFieldOfAdjoin a h1
          exact h2)
        (IntermediateField.adjoin_le_iff.2 (by
          rintro _ ⟨i, rfl⟩
          have h3 : (a i).coeff 0 ∈ residueFieldOfAdjoin K a := coeff_zero_mem_residueFieldOfAdjoin (K := K) (isGaussPoint_of_isGaussTuple hG).1 i
          exact h3))
    obtain ⟨ψ, hψ1, hψ2, hψ3, hψ4, hψ5⟩ := exists_lift_of_coeffsMem p
      ((S.L (S.xi (pointClass (normAbsoluteValue K) K.val val_mem_pointsOver gK)) ⊔
        IntermediateField.adjoin ι₀.fieldRange (range fun j => (a j).coeff 0)).restrictScalars k)
      (fun x hx => hle hx) (ψb t) (Dv t) (a₁ t) (a₂ t) (hCoef t) (hu1 t) (hu2 t) (hdeg t) (hlead t) _ hD
    refine ⟨ψ, hψ1, hψ2, hψ3, hψ4, fun z hz hlt Q₁ Q₂ h1 h2 => ?_⟩
    have hmem := (hzC t _).1 (hψ5 z hz hlt)
    have hcm := hcC t _ (pointClass (normAbsoluteValue K) K.val val_mem_pointsOver gK) hmem rfl
    exact isNear_act_of_pointClass_move_commute hExt A hαW Θb hΘW ℓ hstep Θ hfold hC hlink t val_mem_pointsOver gK
      (s := fun j => z (Sum.inl j)) (s' := fun j => z (Sum.inr j)) (fun j => hz _) (fun j => hz _)
      hcm (hAT t h1) (hAT t h2)

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding
