import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.SplitVariables
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' K'' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field K''] [Algebra k K'']

theorem algebraicIndependent_of_eval₂Hom_injective {ι : Type} (j : K →ₐ[k] K') (w : ι → K')
    (hinj : Function.Injective (MvPolynomial.eval₂Hom (j : K →+* K') w)) : AlgebraicIndependent j.fieldRange w := by
  let g : K →+* j.fieldRange :=
    { toFun := fun f => ⟨j f, (AlgHom.mem_fieldRange).2 ⟨f, rfl⟩⟩
      map_one' := Subtype.ext (map_one j)
      map_mul' := fun a b => Subtype.ext (map_mul j a b)
      map_zero' := Subtype.ext (map_zero j)
      map_add' := fun a b => Subtype.ext (map_add j a b) }
  have hg : Function.Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
    exact ⟨x, rfl⟩
  rw [algebraicIndependent_iff]
  intro p hp
  obtain ⟨p₀, rfl⟩ := MvPolynomial.map_surjective g hg p
  have : MvPolynomial.eval₂Hom (j : K →+* K') w p₀ = 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at hp
    exact hp
  rw [(injective_iff_map_eq_zero _).1 hinj p₀ this, map_zero]

section
variable {ι ι' ι'' : Type} (e : ι ⊕ ι' ≃ ι'') (i : K →ₐ[k] K') (i' : K' →ₐ[k] K'') (v : ι → K') (v' : ι' → K'')
  (v'' : ι'' → K'')

noncomputable def evalSplitRingHom : MvPolynomial ι'' K →+* MvPolynomial ι' K' := (MvPolynomial.map (evalAt i v)).comp (splitVarsRingHom e K)

theorem coeff_evalSplitRingHom (P : MvPolynomial ι'' K) (d' : ι' →₀ ℕ) :
    MvPolynomial.coeff d' (evalSplitRingHom e i v P) = evalAt i v (MvPolynomial.coeff d' (splitVarsRingHom e K P)) :=
  MvPolynomial.coeff_map _ _ _

theorem evalSplitRingHom_rename_inl (Q : MvPolynomial ι K) : evalSplitRingHom e i v (MvPolynomial.rename (e ∘ Sum.inl) Q) = MvPolynomial.C (evalAt i v Q) := by
  simp only [evalSplitRingHom, RingHom.comp_apply, splitVarsRingHom_rename_inl, MvPolynomial.map_C]

theorem evalSplitRingHom_X_inr (a : ι') : evalSplitRingHom e i v (MvPolynomial.X (e (Sum.inr a))) = MvPolynomial.X a := by
  simp [evalSplitRingHom, splitVarsRingHom]

variable {i' v' v''}

theorem eval₂Hom_comp_eq_comp_evalSplitRingHom (hv1 : ∀ a, v'' (e (Sum.inl a)) = i' (v a)) (hv2 : ∀ a, v'' (e (Sum.inr a)) = v' a) :
    MvPolynomial.eval₂Hom ((i'.comp i : K →ₐ[k] K'') : K →+* K'') v'' =
      (MvPolynomial.eval₂Hom (i' : K' →+* K'') v').comp (evalSplitRingHom e i v) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [evalSplitRingHom, splitVarsRingHom]
  · intro b
    obtain ⟨s, rfl⟩ := e.surjective b
    cases s with
    | inl a => simp [evalSplitRingHom, splitVarsRingHom, hv1]
    | inr a => simp [evalSplitRingHom, splitVarsRingHom, hv2]

theorem eval₂_comp_eq_eval₂_evalSplitRingHom (hv1 : ∀ a, v'' (e (Sum.inl a)) = i' (v a)) (hv2 : ∀ a, v'' (e (Sum.inr a)) = v' a)
    (P : MvPolynomial ι'' K) :
    MvPolynomial.eval₂ ((i'.comp i : K →ₐ[k] K'') : K →+* K'') v'' P =
      MvPolynomial.eval₂ (i' : K' →+* K'') v' (evalSplitRingHom e i v P) :=
  congrArg (fun g => g P) (eval₂Hom_comp_eq_comp_evalSplitRingHom e i v hv1 hv2)

variable {S : Subalgebra k K}

theorem coeffsIn_coeff_splitVarsRingHom {P : MvPolynomial ι'' K} (hP : CoeffsIn S P) (d' : ι' →₀ ℕ) :
    CoeffsIn S (MvPolynomial.coeff d' (splitVarsRingHom e K P)) := fun d => by
  rw [coeff_coeff_splitVarsRingHom]
  exact hP _

theorem coeffsIn_rename_inl {Q : MvPolynomial ι K} (hQ : CoeffsIn S Q) : CoeffsIn S (MvPolynomial.rename (e ∘ Sum.inl) Q) := fun m => by
  classical
  rw [← joinExponents_leftExponent_rightExponent e m, ← coeff_coeff_splitVarsRingHom, splitVarsRingHom_rename_inl, MvPolynomial.coeff_C]
  split_ifs
  · exact hQ _
  · exact S.zero_mem

theorem coeffsIn_evalSplitRingHom_and_gaussNorm_eq {c : ι'' → ℝ} (hc : ∀ b, 0 ≤ c b) {η : SeminormPoint k K} {η' : SeminormPoint k K'}
    (hG1 : IsGaussExtension i v (fun a => c (e (Sum.inl a))) η η') {P : MvPolynomial ι'' K} (hP : CoeffsIn η.R P) :
    CoeffsIn η'.R (evalSplitRingHom e i v P) ∧ gaussNorm (fun a => c (e (Sum.inr a))) η' (evalSplitRingHom e i v P) = gaussNorm c η P := by
  have hQ : ∀ d', CoeffsIn η.R (MvPolynomial.coeff d' (splitVarsRingHom e K P)) := fun d' => coeffsIn_coeff_splitVarsRingHom e hP d'
  have hval : ∀ d', MvPolynomial.coeff d' (evalSplitRingHom e i v P) ∈ η'.R ∧ η'.v (MvPolynomial.coeff d' (evalSplitRingHom e i v P)) =
      gaussNorm (fun a => c (e (Sum.inl a))) η (MvPolynomial.coeff d' (splitVarsRingHom e K P)) := fun d' => by
    rw [coeff_evalSplitRingHom]
    exact toFun_eval₂_eq_gaussNorm_of_isGaussExtension hG1 (hQ d')
  refine ⟨fun d' => (hval d').1, le_antisymm ?_ ?_⟩
  · refine (gaussNorm_le_iff _ η' _).2 ⟨gaussNorm_nonneg c η P, fun d' => ?_⟩
    rw [(hval d').2]
    obtain ⟨d, hd⟩ := exists_gaussNorm_eq_coeff (fun a => c (e (Sum.inl a))) η (fun a => hc _) (MvPolynomial.coeff d' (splitVarsRingHom e K P))
    rw [hd, coeff_coeff_splitVarsRingHom, mul_assoc]
    have := le_gaussNorm c η P (joinExponents e d d')
    rwa [radiusPow_eq_mul_leftExponent_rightExponent e c (joinExponents e d d'), leftExponent_joinExponents, rightExponent_joinExponents] at this
  · refine (gaussNorm_le_iff c η P).2 ⟨gaussNorm_nonneg _ η' _, fun m => ?_⟩
    have h := coeff_coeff_splitVarsRingHom e K P (leftExponent e m) (rightExponent e m)
    rw [joinExponents_leftExponent_rightExponent] at h
    rw [radiusPow_eq_mul_leftExponent_rightExponent e c m, ← h, ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right (le_gaussNorm _ η _ (leftExponent e m)) (radiusPow_nonneg _ (fun a => hc _) _)) ?_
    rw [← (hval (rightExponent e m)).2]
    exact le_gaussNorm _ η' _ (rightExponent e m)

theorem isPureTranscendentalBy_comp (hV : IsPureTranscendentalBy i v) (hV' : IsPureTranscendentalBy i' v') (hv1 : ∀ a, v'' (e (Sum.inl a)) = i' (v a))
    (hv2 : ∀ a, v'' (e (Sum.inr a)) = v' a) : IsPureTranscendentalBy (i'.comp i) v'' := by
  refine ⟨algebraicIndependent_of_eval₂Hom_injective _ _ ?_, ?_⟩
  · rw [eval₂Hom_comp_eq_comp_evalSplitRingHom e i v hv1 hv2]
    exact (eval₂Hom_injective_of_isPureTranscendentalBy i' v' hV').comp ((MvPolynomial.map_injective _ (eval₂Hom_injective_of_isPureTranscendentalBy i v hV)).comp (splitVarsRingHom_injective e K))
  · rw [eq_top_iff]
    have h1 : ∀ y : K', i' y ∈ IntermediateField.adjoin k (Set.range (i'.comp i) ∪ Set.range v'') := by
      intro y
      have hy : y ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range v) := by
        rw [hV.2]
        trivial
      have : i' y ∈ (IntermediateField.adjoin k (Set.range i ∪ Set.range v)).map i' :=
        (IntermediateField.mem_map _).2 ⟨y, hy, rfl⟩
      rw [IntermediateField.adjoin_map] at this
      refine IntermediateField.adjoin_le_iff.2 ?_ this
      rintro _ ⟨z, (⟨f, rfl⟩ | ⟨a, rfl⟩), rfl⟩
      · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨f, rfl⟩)
      · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨e (Sum.inl a), hv1 a⟩)
    rw [← hV'.2]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (⟨y, rfl⟩ | ⟨a, rfl⟩)
    · exact h1 y
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨e (Sum.inr a), hv2 a⟩)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties
