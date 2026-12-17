import Desingularization.SemistableReduction.TaylorPolydiscs.SubstitutionSystem
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.AlgebraicIndependenceOfJacobian

lemma apply_aeval_eq_aeval_map {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
    {m : ℕ} (η : K →ₐ[k] P) (M B₀ : IntermediateField k K)
    (Ψ : M →ₐ[k] MvPowerSeries (Fin m) P)
    (hbase : ∀ h : M, (h : K) ∈ B₀ → Ψ h = C (η h))
    (y : Fin m → M) (F : MvPolynomial (Fin m) (IntermediateField.comap M.val B₀)) :
    Ψ (MvPolynomial.aeval y F) = MvPolynomial.aeval (fun a => Ψ (y a))
      (MvPolynomial.map ((η : K →+* P).comp ((M.val : M →+* K).comp
        ((IntermediateField.comap M.val B₀).val : _ →+* M))) F) := by
  induction F using MvPolynomial.induction_on with
  | C b =>
    rw [MvPolynomial.aeval_C, MvPolynomial.map_C, MvPolynomial.aeval_C]
    rw [hbase ((algebraMap _ M) b) b.2, MvPowerSeries.algebraMap_apply]
    rfl
  | add p q hp hq =>
    rw [RingHom.map_add, map_add (MvPolynomial.aeval (fun a => Ψ (y a)) :
      MvPolynomial (Fin m) P →ₐ[P] MvPowerSeries (Fin m) P),
      map_add (MvPolynomial.aeval y : MvPolynomial (Fin m) (IntermediateField.comap M.val B₀) →ₐ[↥(IntermediateField.comap M.val B₀)] M)]
    exact (Ψ.toRingHom.map_add _ _).trans (congrArg₂ (· + ·) hp hq)
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.map_X]

lemma algebraicIndependent_of_jacobianAtOrigin_ne_zero {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
    {m : ℕ} (η : K →ₐ[k] P) (M B₀ : IntermediateField k K)
    (Ψ : M →ₐ[k] MvPowerSeries (Fin m) P)
    (hconst : ∀ h : M, constantCoeff (Ψ h) = η h)
    (hbase : ∀ h : M, (h : K) ∈ B₀ → Ψ h = C (η h))
    (y : Fin m → M) (hlin : Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin (fun a => Ψ (y a)) ≠ 0) :
    AlgebraicIndependent (IntermediateField.comap M.val B₀) y := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro F hF
  set ηB : IntermediateField.comap M.val B₀ →+* P := (η : K →+* P).comp ((M.val : M →+* K).comp
        ((IntermediateField.comap M.val B₀).val : _ →+* M)) with hηB
  set F' := MvPolynomial.map ηB F with hF'
  have h1 : MvPolynomial.aeval (fun a => Ψ (y a)) F' = 0 := by
    rw [hF', ← apply_aeval_eq_aeval_map η M B₀ Ψ hbase y F, hF, map_zero]
  set c : Fin m → P := fun a => η (y a : K) with hc
  set φ : Fin m → MvPowerSeries (Fin m) P := fun a => Ψ (y a) - C (c a) with hφ
  set Gp : MvPolynomial (Fin m) P :=
    MvPolynomial.aeval (fun a => MvPolynomial.C (c a) + MvPolynomial.X a) F' with hGp
  have h2 : subst φ (Gp : MvPowerSeries (Fin m) P) = 0 := by
    rw [subst_coe, hGp, MvPolynomial.comp_aeval_apply]
    refine (congrArg (fun f => MvPolynomial.aeval f F') ?_).trans h1
    funext a
    simp [φ, MvPowerSeries.algebraMap_apply]
  have hE0 : ∀ i, constantCoeff (φ i) = 0 := by
    intro i
    simp [φ, c, hconst]
  have hdet : (linearPartMatrix φ).det ≠ 0 := by
    have : linearPartMatrix φ = Matrix.of fun a b => coeff (Finsupp.single b 1) (Ψ (y a)) := by
      ext a b
      simp [linearPartMatrix, φ, coeff_C]
    rw [this]
    exact hlin
  obtain ⟨G, hG1, -, -, hG⟩ := exists_subst_inverse_of_det_ne_zero hE0 hdet
  have h3 : (Gp : MvPowerSeries (Fin m) P) = 0 := by
    rw [← hG (Gp : MvPowerSeries (Fin m) P), h2,
      ← coe_substAlgHom (Desingularization.SemistableReduction.UniversalPolydiscs.UniversalPolydiscFibers.hasSubst_of_isOrderAtLeast_one hG1), map_zero]
  have h4 : Gp = 0 := MvPolynomial.coe_eq_zero_iff.1 h3
  have h5 : MvPolynomial.aeval (fun a => MvPolynomial.X a - MvPolynomial.C (c a)) Gp = F' := by
    rw [hGp, MvPolynomial.comp_aeval_apply]
    refine (congrArg (fun f => MvPolynomial.aeval f F') ?_).trans
      (MvPolynomial.aeval_X_left_apply F')
    funext a
    simp [MvPolynomial.algebraMap_eq]
  rw [h4, map_zero] at h5
  exact MvPolynomial.map_injective ηB ηB.injective (by rw [← hF', ← h5, map_zero])

lemma isSeparable_adjoin_of_isSeparable_sup {k K : Type u} [Field k] [Field K] [Algebra k K] (M B₀ : IntermediateField k K)
    (hle : B₀ ≤ M) {m : ℕ} (y : Fin m → M)
    (hsep : ∀ h : M, IsSeparable (B₀ ⊔ IntermediateField.adjoin k (Set.range fun l => (y l : K)) :
      IntermediateField k K) (h : K)) (g : M) :
    IsSeparable (IntermediateField.adjoin (IntermediateField.comap M.val B₀) (Set.range y)) g := by
  set B := IntermediateField.comap M.val B₀
  set F₀ : IntermediateField k K := B₀ ⊔ IntermediateField.adjoin k (Set.range fun l => (y l : K))
  set F₁ := IntermediateField.adjoin B (Set.range y)
  have hF : F₀ ≤ (F₁.restrictScalars k).map M.val := by
    refine sup_le ?_ ?_
    · intro x hx
      refine (IntermediateField.mem_map _).2 ⟨⟨x, hle hx⟩, ?_, rfl⟩
      rw [IntermediateField.mem_restrictScalars]
      exact F₁.algebraMap_mem (⟨⟨x, hle hx⟩, hx⟩ : B)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨l, rfl⟩
      refine (IntermediateField.mem_map _).2 ⟨y l, ?_, rfl⟩
      rw [IntermediateField.mem_restrictScalars]
      exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
  have key : ∀ z ∈ F₀, ∃ w : M, w ∈ F₁ ∧ (w : K) = z := by
    intro z hz
    obtain ⟨w, hw, hwz⟩ := (IntermediateField.mem_map _).1 (hF hz)
    exact ⟨w, hw, hwz⟩
  choose w hw hwz using key
  let χ : F₀ →+* F₁ :=
    { toFun := fun z => ⟨w z z.2, hw z z.2⟩
      map_one' := Subtype.ext (Subtype.ext (by simp [hwz]))
      map_mul' := fun a b => Subtype.ext (Subtype.ext (by simp [hwz]))
      map_zero' := Subtype.ext (Subtype.ext (by simp [hwz]))
      map_add' := fun a b => Subtype.ext (Subtype.ext (by simp [hwz])) }
  have hχ : (M.val : M →+* K).comp ((algebraMap F₁ M).comp χ) = algebraMap F₀ K := by
    ext z
    exact hwz z z.2
  have hs : (minpoly F₀ (g : K)).Separable := hsep g
  have hroot : Polynomial.aeval g ((minpoly F₀ (g : K)).map χ) = 0 := by
    apply Subtype.val_injective
    have h1 := Polynomial.hom_eval₂ (minpoly F₀ (g : K)) ((algebraMap F₁ M).comp χ)
      (M.val : M →+* K) g
    rw [hχ] at h1
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    refine h1.trans ?_
    have := minpoly.aeval F₀ (g : K)
    rw [Polynomial.aeval_def] at this
    exact this
  exact Polynomial.Separable.of_dvd (hs.map) (minpoly.dvd F₁ g hroot)

theorem isSeparatingTranscendenceBasisOver_of_jacobian_ne_zero {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
    {m : ℕ} (η : K →ₐ[k] P) (M B₀ : IntermediateField k K) (hle : B₀ ≤ M)
    (Ψ : M →ₐ[k] MvPowerSeries (Fin m) P)
    (hconst : ∀ h : M, constantCoeff (Ψ h) = η h)
    (hbase : ∀ h : M, (h : K) ∈ B₀ → Ψ h = C (η h))
    (y : Fin m → M) (hlin : Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin (fun a => Ψ (y a)) ≠ 0)
    (hsep : ∀ h : M, IsSeparable (B₀ ⊔ IntermediateField.adjoin k (Set.range fun l => (y l : K)) :
      IntermediateField k K) (h : K)) :
    Desingularization.SemistableReduction.UniversalPolydiscs.IsSeparatingTranscendenceBasisOver (k := k) (IntermediateField.comap M.val B₀) y :=
  ⟨algebraicIndependent_of_jacobianAtOrigin_ne_zero η M B₀ Ψ hconst hbase y hlin, fun g => isSeparable_adjoin_of_isSeparable_sup M B₀ hle y hsep g⟩

end Desingularization.SemistableReduction.UniversalPolydiscs.AlgebraicIndependenceOfJacobian
