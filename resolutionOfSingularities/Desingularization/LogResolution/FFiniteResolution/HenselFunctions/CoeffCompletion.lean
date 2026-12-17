import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TateExpansion
open MvPolynomial Filter Topology

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.CoeffCompletion

open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties AdicCompletion

section

variable {A : Type u} [CommRing A] {e : ℕ} (I₀ : Ideal A)

lemma sub_mem_pow_of_smodEq {R : Type u} [CommRing R] (J : Ideal R) (m : ℕ) (x y : R)
    (h : x ≡ y [SMOD (J ^ m • ⊤ : Submodule R R)]) : x - y ∈ J ^ m := by
  rw [SModEq.sub_mem] at h
  simpa using h

lemma smodEq_of_sub_mem_pow {R : Type u} [CommRing R] (J : Ideal R) (m : ℕ) (x y : R)
    (h : x - y ∈ J ^ m) : x ≡ y [SMOD (J ^ m • ⊤ : Submodule R R)] := by
  rw [SModEq.sub_mem]
  simpa using h

noncomputable def coeffCauchySeq (s : AdicCauchySequence (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))
    (d : Fin e →₀ ℕ) : AdicCauchySequence I₀ A :=
  ⟨fun n => (s n).coeff d, fun {m n} hmn => by
    apply smodEq_of_sub_mem_pow
    rw [← AddMonoidAlgebra.coeff_sub_apply]
    exact TateExpansion.coeff_mem_pow_of_mem_map_C_pow I₀ m _ (sub_mem_pow_of_smodEq _ m _ _ (s.property hmn)) d⟩

noncomputable def coeffCompletion (x : AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))
    (d : Fin e →₀ ℕ) : AdicCompletion I₀ A :=
  AdicCompletion.mk I₀ A (coeffCauchySeq I₀ (Classical.choose (AdicCompletion.mk_surjective _ _ x)) d)

theorem coeffCompletion_mk (s : AdicCauchySequence (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))
    (d : Fin e →₀ ℕ) : coeffCompletion I₀ (AdicCompletion.mk _ _ s) d = AdicCompletion.mk I₀ A (coeffCauchySeq I₀ s d) := by
  set t := Classical.choose (AdicCompletion.mk_surjective _ _ (AdicCompletion.mk (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A) s))
  have ht : AdicCompletion.mk _ _ t = AdicCompletion.mk _ _ s :=
    Classical.choose_spec (AdicCompletion.mk_surjective _ _ (AdicCompletion.mk (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A) s))
  have hdiff : ∀ n, t n - s n ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ n := by
    intro n
    have := congrArg (fun z : AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A) => z.val n) ht
    simp only [AdicCompletion.mk_apply_coe, Submodule.mkQ_apply] at this
    rw [Submodule.Quotient.eq] at this
    simpa using this
  show AdicCompletion.mk I₀ A (coeffCauchySeq I₀ t d) = _
  apply AdicCompletion.ext
  intro n
  simp only [AdicCompletion.mk_apply_coe, Submodule.mkQ_apply]
  rw [Submodule.Quotient.eq]
  have := TateExpansion.coeff_mem_pow_of_mem_map_C_pow I₀ n _ (hdiff n) d
  rw [AddMonoidAlgebra.coeff_sub_apply] at this
  simpa [coeffCauchySeq] using this

noncomputable def evalAddHom {R : Type u} [CommRing R] (J : Ideal R) (n : ℕ) : AdicCauchySequence J R →+ R :=
  AddMonoidHom.mk' (fun f => f n) fun f g => AdicCauchySequence.add_apply n f g

theorem coeffCauchySeq_mul (s t : AdicCauchySequence (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))
    (d : Fin e →₀ ℕ) : coeffCauchySeq I₀ (s * t) d =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, coeffCauchySeq I₀ s p.1 * coeffCauchySeq I₀ t p.2 := by
  apply AdicCauchySequence.ext
  intro n
  change ((s * t) n).coeff d = evalAddHom I₀ n (∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, coeffCauchySeq I₀ s p.1 * coeffCauchySeq I₀ t p.2)
  rw [map_sum]
  show coeff d (s n * t n) = _
  rw [coeff_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rfl

theorem coeffCauchySeq_add (s t : AdicCauchySequence (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))
    (d : Fin e →₀ ℕ) : coeffCauchySeq I₀ (s + t) d = coeffCauchySeq I₀ s d + coeffCauchySeq I₀ t d := by
  apply AdicCauchySequence.ext
  intro n
  simp only [coeffCauchySeq, AdicCauchySequence.add_apply]
  exact MvPolynomial.coeff_add_apply d _ _

theorem coeffCompletion_add (x y : AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))
    (d : Fin e →₀ ℕ) : coeffCompletion I₀ (x + y) d = coeffCompletion I₀ x d + coeffCompletion I₀ y d := by
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective _ _ x
  obtain ⟨t, rfl⟩ := AdicCompletion.mk_surjective _ _ y
  rw [← map_add, coeffCompletion_mk, coeffCompletion_mk, coeffCompletion_mk, coeffCauchySeq_add, map_add]

theorem coeffCompletion_mul (x y : AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))
    (d : Fin e →₀ ℕ) : coeffCompletion I₀ (x * y) d =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, coeffCompletion I₀ x p.1 * coeffCompletion I₀ y p.2 := by
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective _ _ x
  obtain ⟨t, rfl⟩ := AdicCompletion.mk_surjective _ _ y
  have hm : AdicCompletion.mk _ _ s * AdicCompletion.mk _ _ t =
      AdicCompletion.mk (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A) (s * t) := by
    show AdicCompletion.mkₐ _ s * AdicCompletion.mkₐ _ t = AdicCompletion.mkₐ _ (s * t)
    rw [map_mul]
  rw [hm, coeffCompletion_mk, coeffCauchySeq_mul]
  simp only [coeffCompletion_mk]
  show AdicCompletion.mkₐ I₀ _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_mul]; rfl

theorem coeffCompletion_of (b : MvPolynomial (Fin e) A) (d : Fin e →₀ ℕ) :
    coeffCompletion I₀ (AdicCompletion.of (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A) b) d =
      AdicCompletion.of I₀ A (b.coeff d) := by
  let cb : AdicCauchySequence (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A) :=
    ⟨fun _ => b, by intro m n _; exact SModEq.refl _⟩
  have h1 : AdicCompletion.of (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A) b =
      AdicCompletion.mk _ _ cb := AdicCompletion.ext fun n => rfl
  rw [h1, coeffCompletion_mk]
  exact AdicCompletion.ext fun n => rfl

theorem coeffCompletion_zero (d : Fin e →₀ ℕ) :
    coeffCompletion I₀ (0 : AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A)) d = 0 := by
  have h := coeffCompletion_add I₀ 0 0 d
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem coeffCompletion_mem_map (K : Ideal A)
    (X : AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))
    (hX : X ∈ (K.map (C : A →+* MvPolynomial (Fin e) A)).map
      (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))))
    (d : Fin e →₀ ℕ) : coeffCompletion I₀ X d ∈ K.map (algebraMap A (AdicCompletion I₀ A)) := by
  have hof : ∀ b : MvPolynomial (Fin e) A, algebraMap (MvPolynomial (Fin e) A)
      (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A)) b =
      AdicCompletion.of _ _ b := fun b => by
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have hofA : ∀ a : A, AdicCompletion.of I₀ A a = algebraMap A (AdicCompletion I₀ A) a := fun a => by
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  revert d
  refine Submodule.span_induction (p := fun X _ => ∀ d, coeffCompletion I₀ X d ∈ K.map (algebraMap A (AdicCompletion I₀ A)))
    ?_ ?_ ?_ ?_ hX
  · rintro x ⟨b, hb, rfl⟩ d
    rw [hof, coeffCompletion_of, hofA]
    exact Ideal.mem_map_of_mem _ (mem_map_C_iff.1 hb d)
  · intro d; rw [coeffCompletion_zero]; exact Ideal.zero_mem _
  · intro x y _ _ hx hy d; rw [coeffCompletion_add]; exact add_mem (hx d) (hy d)
  · intro c x _ hx d
    rw [smul_eq_mul, coeffCompletion_mul]
    exact Ideal.sum_mem _ fun p _ => Ideal.mul_mem_left _ _ (hx p.2)

theorem coeffCompletion_mem_pow (N : ℕ)
    (X : AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))
    (hX : X ∈ ((I₀.map (C : A →+* MvPolynomial (Fin e) A)).map
      (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A)))) ^ N)
    (d : Fin e →₀ ℕ) : coeffCompletion I₀ X d ∈ (I₀.map (algebraMap A (AdicCompletion I₀ A))) ^ N := by
  rw [← Ideal.map_pow, ← Ideal.map_pow] at hX
  rw [← Ideal.map_pow]
  exact coeffCompletion_mem_map I₀ (I₀ ^ N) X hX d

theorem coeffCompletion_neg (X : AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))
    (d : Fin e →₀ ℕ) : coeffCompletion I₀ (-X) d = - coeffCompletion I₀ X d := by
  have h := coeffCompletion_add I₀ X (-X) d
  rw [add_neg_cancel, coeffCompletion_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem coeffCompletion_sub (X Y : AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))
    (d : Fin e →₀ ℕ) : coeffCompletion I₀ (X - Y) d = coeffCompletion I₀ X d - coeffCompletion I₀ Y d := by
  rw [sub_eq_add_neg, coeffCompletion_add, coeffCompletion_neg, ← sub_eq_add_neg]

theorem coeffCompletion_boxPartialSum_sub_seriesEval_mem_pow [hpc : IsPrecomplete ((I₀.map (C : A →+* MvPolynomial (Fin e) A)).map
      (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))))
      (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))]
    {k : ℕ} (c : (Fin k →₀ ℕ) → AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))
    (x : Fin k → AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))
    (hx : ∀ i, x i ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)).map
      (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))))
    (N : ℕ) (d : Fin e →₀ ℕ) :
    coeffCompletion I₀ (AdicCompleteSolution.boxPartialSum c x N) d - coeffCompletion I₀ (AdicCompleteSolution.seriesEval ((I₀.map (C : A →+* MvPolynomial (Fin e) A)).map
      (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A)))) c x) d ∈ (I₀.map (algebraMap A (AdicCompletion I₀ A))) ^ N := by
  rw [← coeffCompletion_sub]
  exact coeffCompletion_mem_pow I₀ N _ (AdicCompleteSolution.boxPartialSum_sub_seriesEval_mem_pow _ c x hx N) d

variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

theorem limUnder_coeff_eq_extendToCompletion (hfg : I₀.FG) (π : A →+* F) (hπ : IsAdmissible I₀ π)
    (s : AdicCauchySequence (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A)) (d : Fin e →₀ ℕ) :
    limUnder atTop (fun n => π ((s n).coeff d)) =
      ExtensionToCompletion.extendToCompletion I₀ π hπ hfg (coeffCompletion I₀ (AdicCompletion.mk _ _ s) d) := by
  rw [coeffCompletion_mk]
  have h := ExtensionToCompletion.tendsto_extendToCompletionFun_mk I₀ π hπ hfg (coeffCauchySeq I₀ s d)
  exact h.limUnder_eq

theorem norm_extendToCompletion_coeffCompletion_lt_one (hfg : I₀.FG) (π : A →+* F) (hπ : IsAdmissible I₀ π)
    (X : AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))
    (hX : X ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)).map
      (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))))
    (d : Fin e →₀ ℕ) : ‖ExtensionToCompletion.extendToCompletion I₀ π hπ hfg (coeffCompletion I₀ X d)‖ < 1 :=
  (ExtensionToCompletion.isCompletionExtension_extendToCompletion I₀ π hπ hfg).2.2 _ (coeffCompletion_mem_map I₀ I₀ X hX d)

theorem extendToCompletion_algebraMap (hfg : I₀.FG) (π : A →+* F) (hπ : IsAdmissible I₀ π) (a : A) :
    ExtensionToCompletion.extendToCompletion I₀ π hπ hfg (algebraMap A (AdicCompletion I₀ A) a) = π a :=
  RingHom.congr_fun (ExtensionToCompletion.isCompletionExtension_extendToCompletion I₀ π hπ hfg).1 a

end

section

open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TateExpansion Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall

variable {κ : Type u} [Field κ] {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

noncomputable def completionValues {A : Type u} [CommRing A] [Algebra κ A] {e : ℕ} (I₀ : Ideal A) (hfg : I₀.FG)
    (P : HenselianFunctions.ImplicitPresentation κ (I₀.map (C : A →+* MvPolynomial (Fin e) A))) (Y : Fin P.m → AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A)) :
    Fin P.m ⊕ Fin P.r → AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A) :=
  letI : IsAdicComplete ((I₀.map (C : A →+* MvPolynomial (Fin e) A)).map (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A)))) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A)) :=
    AdicCompletion.isAdicComplete_self _ (hfg.map _)
  AdicCompleteSolution.valuesWithPlaceholders ((I₀.map (C : A →+* MvPolynomial (Fin e) A)).map (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A)))) (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))) P Y

theorem exists_tateExpansion_eq_extendToCompletion (A : Type u) [CommRing A] [Algebra κ A] (I : Ideal A) (e : ℕ)
    (f : (MvPolynomial (Fin e) A →+* F) → F) (b₀ : MvPolynomial (Fin e) A)
    (hf : HenselianFunctions.IsPresentedFunctionWithResidue κ (I.map MvPolynomial.C) f b₀) :
    ∃ (I₀ : Ideal A) (hfg₀ : I₀.FG) (P : HenselianFunctions.ImplicitPresentation κ (I₀.map (C : A →+* MvPolynomial (Fin e) A)))
      (z : MvPolynomial (Fin P.m ⊕ Fin P.r) (MvPolynomial (Fin e) A)) (Y : Fin P.m → AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A)),
      I₀ ≤ I ∧
      aeval (Sum.elim P.y₀ fun l => algebraMap κ (MvPolynomial (Fin e) A) (P.φ l 0)) z - b₀ ∈
        I.map (C : A →+* MvPolynomial (Fin e) A) ∧
      (∀ a, Y a - (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))) (P.y₀ a) ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)).map (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A)))) ∧
      (∀ j, eval₂ (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))) (completionValues I₀ hfg₀ P Y) (P.G j) = 0) ∧
      (∀ ρ : MvPolynomial (Fin e) A →+* F, IsAdmissible (I.map (C : A →+* MvPolynomial (Fin e) A)) ρ → ∀ y, P.IsSolutionAt ρ y →
        f ρ = eval₂ ρ (Sum.elim y (P.seriesValue ρ y)) z) ∧
      ∀ π (hπ₀ : IsAdmissible I₀ π), IsAdmissible I π →
        (∀ d, ‖ExtensionToCompletion.extendToCompletion I₀ π hπ₀ hfg₀ (coeffCompletion I₀ (eval₂ (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))) (completionValues I₀ hfg₀ P Y) z) d)‖ ≤ 1) ∧ Tendsto (fun d => ExtensionToCompletion.extendToCompletion I₀ π hπ₀ hfg₀ (coeffCompletion I₀ (eval₂ (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))) (completionValues I₀ hfg₀ P Y) z) d)) cofinite (𝓝 0) ∧
        ∀ σ : Fin e → F, (∀ i, ‖σ i‖ ≤ 1) →
          HasSum (fun d => ExtensionToCompletion.extendToCompletion I₀ π hπ₀ hfg₀ (coeffCompletion I₀ (eval₂ (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))) (completionValues I₀ hfg₀ P Y) z) d) * ∏ i, σ i ^ d i) (f (eval₂Hom π σ)) := by
  classical
  obtain ⟨P, z, hres, hfz⟩ := hf
  obtain ⟨u, hu⟩ := P.hJ
  set x₀ : Fin P.m ⊕ Fin P.r → (MvPolynomial (Fin e) A) := Sum.elim P.y₀ fun l => algebraMap κ (MvPolynomial (Fin e) A) (P.φ l 0) with hx₀
  set M : Matrix (Fin P.m) (Fin P.m) (MvPolynomial (Fin e) A) := Matrix.of fun (j a : Fin P.m) =>
      aeval x₀ (pderiv (Sum.inl a) (P.G j)) +
        ∑ l : Fin P.r, aeval x₀ (pderiv (Sum.inr l) (P.G j)) *
          ∑ i : Fin (P.n l), if P.arg l i = a then algebraMap κ (MvPolynomial (Fin e) A) (P.φ l (Finsupp.single i 1)) else 0 with hM
  have hu' : u * M.det - 1 ∈ I.map (C : A →+* (MvPolynomial (Fin e) A)) := hu
  let cf : (MvPolynomial (Fin e) A) → Finset A := fun b => b.support.image fun d => b.coeff d
  let S : Finset A := (Finset.univ.biUnion fun li : (Σ l : Fin P.r, Fin (P.n l)) => cf (P.y₀ (P.arg li.1 li.2))) ∪
    (Finset.univ.biUnion fun j => cf (aeval x₀ (P.G j))) ∪ cf (u * M.det - 1)
  set I₀ : Ideal A := Ideal.span (S : Set A) with hI₀
  have hfg₀ : I₀.FG := ⟨S, rfl⟩
  have hcfI : ∀ b ∈ I.map (C : A →+* (MvPolynomial (Fin e) A)), ∀ g ∈ cf b, g ∈ I := by
    intro b hb g hg
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hg
    exact mem_map_C_iff.1 hb d
  have hSI : ∀ g ∈ S, g ∈ I := by
    intro g hg
    simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg
    rcases hg with (⟨li, h⟩ | ⟨j, h⟩) | h
    · exact hcfI _ (P.harg li.1 li.2) g h
    · exact hcfI _ (P.hG j) g h
    · exact hcfI _ hu' g h
  have hI₀I : I₀ ≤ I := by rw [hI₀, Ideal.span_le]; exact fun g hg => hSI g hg
  set J₀ : Ideal (MvPolynomial (Fin e) A) := I₀.map (C : A →+* (MvPolynomial (Fin e) A)) with hJ₀
  have hfg : J₀.FG := hfg₀.map _
  have hmem : ∀ b : (MvPolynomial (Fin e) A), (∀ g ∈ cf b, g ∈ S) → b ∈ J₀ := by
    intro b h
    refine mem_map_C_iff.2 fun d => ?_
    by_cases hd : d ∈ b.support
    · exact Ideal.subset_span (Finset.mem_coe.2 (h _ (Finset.mem_image_of_mem _ hd)))
    · rw [notMem_support_iff.1 hd]; exact I₀.zero_mem
  let P₀ : HenselianFunctions.ImplicitPresentation κ J₀ :=
    { m := P.m, r := P.r, n := P.n, arg := P.arg, φ := P.φ, G := P.G, y₀ := P.y₀
      harg := fun l i => hmem _ fun g hg => by
        simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact Or.inl (Or.inl ⟨⟨l, i⟩, hg⟩)
      hG := fun j => hmem _ fun g hg => by
        simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact Or.inl (Or.inr ⟨j, hg⟩)
      hJ := ⟨u, hmem _ fun g hg => by
        simp only [S, Finset.mem_union]
        exact Or.inr hg⟩ }
  set Ch := AdicCompletion J₀ (MvPolynomial (Fin e) A)
  set ι := algebraMap (MvPolynomial (Fin e) A) Ch with hι
  set Jh := J₀.map ι with hJh
  haveI : IsAdicComplete Jh Ch := AdicCompletion.isAdicComplete_self J₀ hfg
  obtain ⟨Y, hY, hsol⟩ := AdicCompleteSolution.exists_solution_equations_of_isAdicComplete Jh ι (fun a ha => Ideal.mem_map_of_mem _ ha) P₀
  set zh : Ch := eval₂ ι (AdicCompleteSolution.valuesWithPlaceholders Jh ι P₀ Y) z with hzh
  obtain ⟨s, hs⟩ := AdicCompletion.mk_surjective J₀ (MvPolynomial (Fin e) A) zh
  have hval : ∀ ρ : (MvPolynomial (Fin e) A) →+* F, (hρ : IsAdmissible J₀ ρ) → IsAdmissible (I.map (C : A →+* (MvPolynomial (Fin e) A))) ρ →
      f ρ = ExtensionToCompletion.extendToCompletion J₀ ρ hρ hfg zh := by
    intro ρ hρ hρI
    set π' := ExtensionToCompletion.extendToCompletion J₀ ρ hρ hfg
    have hext := ExtensionToCompletion.isCompletionExtension_extendToCompletion J₀ ρ hρ hfg
    obtain ⟨θ, h0, h1, hb⟩ := ExtensionToCompletion.exists_norm_le_pow_of_mem_pow Jh (hfg.map _) π' hext.2
    have hcomp : ∀ a, ρ a = π' (ι a) := fun a => (RingHom.congr_fun hext.1 a).symm
    have hyJ : ∀ l i, Y (P.arg l i) ∈ Jh := fun l i => by
      have h1 : Y (P.arg l i) - ι (P.y₀ (P.arg l i)) ∈ Jh := hY _
      have h2 : ι (P.y₀ (P.arg l i)) ∈ Jh := Ideal.mem_map_of_mem ι (P₀.harg l i)
      have := add_mem h1 h2
      rwa [sub_add_cancel] at this
    have hphi : ∀ l, P.seriesValue ρ (fun a => π' (Y a)) l = π' (AdicCompleteSolution.valuesWithPlaceholders Jh ι P₀ Y (Sum.inr l)) := by
      intro l
      simp only [AdicCompleteSolution.valuesWithPlaceholders, Sum.elim_inr]
      rw [AdicCompleteSolution.map_seriesEval_eq_tsum Jh (AdicCompleteSolution.seriesCoeff ι P₀ l) _ (hyJ l) π' θ h0 h1 hb]
      simp only [HenselianFunctions.ImplicitPresentation.seriesValue, AdicCompleteSolution.seriesCoeff, hcomp]
      rfl
    have hv : Sum.elim (fun a => π' (Y a)) (P.seriesValue ρ fun a => π' (Y a)) = π' ∘ AdicCompleteSolution.valuesWithPlaceholders Jh ι P₀ Y := by
      funext w
      cases w with
      | inl a => simp [AdicCompleteSolution.valuesWithPlaceholders]
      | inr l => exact hphi l
    have hπ : ρ = π'.comp ι := hext.1.symm
    have hsolπ : P.IsSolutionAt ρ (fun a => π' (Y a)) := by
      refine ⟨fun j => ?_, fun a => ?_⟩
      · have := hsol j
        show eval₂ ρ (Sum.elim (fun a => π' (Y a)) (P.seriesValue ρ fun a => π' (Y a))) (P.G j) = 0
        rw [hv, hπ, ← eval₂_comp_left]
        exact (congrArg π' this).trans (_root_.map_zero π')
      · rw [hcomp, ← map_sub]; exact hext.2.2 _ (hY a)
    rw [hfz ρ hρI _ hsolπ, hv, hπ, ← eval₂_comp_left]
  refine ⟨I₀, hfg₀, P₀, z, Y, hI₀I, hres, hY, hsol, fun ρ hρ y hy => hfz ρ hρ y hy, fun π hπ₀ hπ => ?_⟩
  have key : ∀ d, ExtensionToCompletion.extendToCompletion I₀ π hπ₀ hfg₀ (coeffCompletion I₀ (eval₂ (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))) (completionValues I₀ hfg₀ P₀ Y) z) d) =
      limUnder atTop fun n => π ((s n).coeff d) := by
    intro d
    rw [limUnder_coeff_eq_extendToCompletion I₀ hfg₀ π hπ₀ s d]
    congr 2
    exact hs.symm
  simp only [key]
  obtain ⟨θ, h0, h1, hb⟩ := ExtensionToCompletion.exists_norm_le_pow_of_mem_pow I₀ hfg₀ π hπ₀
  have hstep : ∀ n d, ‖π ((s n).coeff d) - π ((s (n + 1)).coeff d)‖ ≤ θ ^ n := by
    intro n d
    rw [← map_sub, ← AddMonoidAlgebra.coeff_sub_apply]
    exact hb n _ (coeff_mem_pow_of_mem_map_C_pow I₀ n _ (ExtensionToCompletion.sub_succ_mem_pow J₀ s n) d)
  have hlim : ∀ d, Tendsto (fun n => π ((s n).coeff d)) atTop
      (𝓝 (limUnder atTop fun n => π ((s n).coeff d))) := fun d =>
    (cauchySeq_of_le_geometric θ 1 h1 fun n => by
      rw [dist_eq_norm, one_mul]; exact hstep n d).tendsto_limUnder
  have hbd : ∀ n d, ‖(limUnder atTop fun n => π ((s n).coeff d)) - π ((s n).coeff d)‖ ≤ θ ^ n / (1 - θ) := by
    intro n d
    have := dist_le_of_le_geometric_of_tendsto θ 1 h1 (fun n => by
      rw [dist_eq_norm, one_mul]; exact hstep n d) (hlim d) n
    rw [dist_eq_norm, norm_sub_rev, one_mul] at this
    exact this
  have hε0 : ∀ n, 0 ≤ θ ^ n / (1 - θ) := fun n => div_nonneg (pow_nonneg h0 n) (by linarith)
  have hε : Tendsto (fun n => θ ^ n / (1 - θ)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).div_const (1 - θ)
  refine ⟨fun d => le_of_tendsto' (hlim d).norm fun n => hπ.1 _, ?_⟩
  have hρ : ∀ σ : Fin e → F, (∀ i, ‖σ i‖ ≤ 1) → IsAdmissible J₀ (eval₂Hom π σ) ∧ IsAdmissible (I.map (C : A →+* (MvPolynomial (Fin e) A))) (eval₂Hom π σ) ∧
      ∀ n, ∀ b ∈ J₀ ^ n, ‖eval₂Hom π σ b‖ ≤ θ ^ n := by
    intro σ hσ
    have hpow : ∀ n, ∀ b ∈ J₀ ^ n, ‖eval₂Hom π σ b‖ ≤ θ ^ n := fun n b hbm =>
      norm_eval₂Hom_le_of_norm_coeff_le π σ hσ b (pow_nonneg h0 n) fun d => hb n _ (coeff_mem_pow_of_mem_map_C_pow I₀ n b hbm d)
    have h1' : ∀ b : (MvPolynomial (Fin e) A), ‖eval₂Hom π σ b‖ ≤ 1 := fun b => norm_eval₂Hom_le_of_norm_coeff_le π σ hσ b zero_le_one fun d => hπ.1 _
    refine ⟨⟨h1', fun b hbm => ?_⟩, ⟨h1', fun b hbm => ?_⟩, hpow⟩
    · have := hpow 1 b (by simpa using hbm); rw [pow_one] at this; exact lt_of_le_of_lt this h1
    · have hcb : ∀ d, ‖π (b.coeff d)‖ < 1 := fun d => hπ.2 _ (mem_map_C_iff.1 hbm d)
      obtain ⟨R, hR0, hR1, hR⟩ := UniqueSolutionOnBall.exists_half_le_lt_one_forall_le (fun d : b.support => ‖π (b.coeff d)‖) fun d => hcb d
      refine lt_of_le_of_lt (norm_eval₂Hom_le_of_norm_coeff_le π σ hσ b (by linarith) fun d => ?_) hR1
      by_cases hd : d ∈ b.support
      · exact hR ⟨d, hd⟩
      · rw [notMem_support_iff.1 hd, _root_.map_zero, norm_zero]; linarith
  refine tendsto_zero_and_hasSum_of_uniform_approx _ (fun σ => f (eval₂Hom π σ)) (fun n => θ ^ n / (1 - θ)) hε0 hε
    (fun n d => (MvPolynomial.map π (s n)).coeff d) (fun n => (MvPolynomial.map π (s n)).support)
    (fun n d hd => notMem_support_iff.1 hd) (fun n d => ?_) (fun n σ hσ => ?_)
  · show ‖(limUnder atTop fun n => π ((s n).coeff d)) - (MvPolynomial.map π (s n)).coeff d‖ ≤ _
    rw [coeff_map]; exact hbd n d
  · obtain ⟨hρJ, hρI, hpow⟩ := hρ σ hσ
    have hsum : (∑ d ∈ (MvPolynomial.map π (s n) : MvPolynomial (Fin e) F).support,
        (MvPolynomial.map π (s n)).coeff d * monomialValue σ d) = eval₂Hom π σ (s n) := by
      rw [coe_eval₂Hom, ← eval_map, eval_eq']; rfl
    show ‖(∑ d ∈ (MvPolynomial.map π (s n) : MvPolynomial (Fin e) F).support,
        (MvPolynomial.map π (s n)).coeff d * monomialValue σ d) - f (eval₂Hom π σ)‖ ≤ _
    rw [hsum, hval _ hρJ hρI]
    have ht := ExtensionToCompletion.tendsto_extendToCompletionFun_mk J₀ (eval₂Hom π σ) hρJ hfg s
    rw [hs] at ht
    have hst : ∀ n, ‖eval₂Hom π σ (s n) - eval₂Hom π σ (s (n + 1))‖ ≤ θ ^ n := fun n => by
      rw [← map_sub]; exact hpow n _ (ExtensionToCompletion.sub_succ_mem_pow J₀ s n)
    have := dist_le_of_le_geometric_of_tendsto θ 1 h1 (fun n => by
      rw [dist_eq_norm, one_mul]; exact hst n) ht n
    rw [dist_eq_norm, one_mul] at this
    exact this

end

section

variable {A : Type u} [CommRing A]

theorem exists_triangular_sub_mem_of_diagonal {N ι : Type*} [Fintype N] (I : Ideal A) (rk : N → ℕ) (L : (N → ι → A) → N → ι → A)
    (D : (ι → A) → ι → A) (hD : ∀ t : ι → A, ∃ w, ∀ j, D w j - t j ∈ I)
    (hL : ∀ v v' k, (∀ k', rk k' < rk k → v k' = v' k') → ∀ j, L v k j - D (v k) j = L v' k j - D (v' k) j)
    (t : N → ι → A) : ∃ v, ∀ k j, L v k j - t k j ∈ I := by
  classical
  have step : ∀ n : ℕ, ∃ v : N → ι → A, ∀ k, rk k < n → ∀ j, L v k j - t k j ∈ I := by
    intro n
    induction n with
    | zero => exact ⟨0, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨v, hv⟩ := ih
      choose w hw using fun k : N => hD ((fun j => t k j - (L v k j - D (v k) j)) : ι → A)
      let v' : N → ι → A := fun k => if rk k = n then w k else v k
      refine ⟨v', fun k hk j => ?_⟩
      have hagree : ∀ k', rk k' < rk k → v k' = v' k' := by
        intro k' hk'
        have : rk k' ≠ n := by omega
        simp [v', this]
      have e := hL v v' k hagree j
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | heq
      · have hvk : v' k = v k := by simp [v', Nat.ne_of_lt hlt]
        rw [hvk] at e
        have : L v' k j = L v k j := by linear_combination -e
        rw [this]; exact hv k hlt j
      · have hvk : v' k = w k := by simp [v', heq]
        rw [hvk] at e
        have : L v' k j - t k j = D (w k) j - (t k j - (L v k j - D (v k) j)) := by linear_combination -e
        rw [this]; exact hw k j
  obtain ⟨v, hv⟩ := step (Finset.univ.sup rk + 1)
  exact ⟨v, fun k j => hv k (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ k))) j⟩

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.CoeffCompletion
