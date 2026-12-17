import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctionRing
open MvPolynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace IsHenselianFunction

variable {A : Type u} [CommRing A] {I : Ideal A}

noncomputable def evalInlMod (I : Ideal A) {α β : Type*} (y₀ : α → A) :
    MvPolynomial (α ⊕ β) A →+* MvPolynomial β (A ⧸ I) :=
  eval₂Hom (C.comp (Ideal.Quotient.mk I)) (Sum.elim (fun i => C (Ideal.Quotient.mk I (y₀ i))) X)

section
variable {α β : Type*} (y₀ : α → A)

theorem evalInlMod_C (a : A) : evalInlMod (β := β) I y₀ (C a) = C (Ideal.Quotient.mk I a) := by simp [evalInlMod]

theorem evalInlMod_X_inl (i : α) : evalInlMod (β := β) I y₀ (X (Sum.inl i)) = C (Ideal.Quotient.mk I (y₀ i)) := by
  simp [evalInlMod]

theorem evalInlMod_X_inr (j : β) : evalInlMod (β := β) I y₀ (X (Sum.inr j)) = X j := by simp [evalInlMod]

theorem pderiv_evalInlMod (j : β) (P : MvPolynomial (α ⊕ β) A) :
    pderiv j (evalInlMod I y₀ P) = evalInlMod I y₀ (pderiv (Sum.inr j) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalInlMod_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_mul, map_mul]
    congr 2
    cases v with
    | inl i =>
      rw [evalInlMod_X_inl, pderiv_C, pderiv_X_of_ne (by simp), map_zero]
    | inr l =>
      by_cases h : l = j
      · subst h
        rw [evalInlMod_X_inr, pderiv_X_self, pderiv_X_self, map_one]
      · rw [evalInlMod_X_inr, pderiv_X_of_ne h, pderiv_X_of_ne (by simpa using h), map_zero]

theorem mk_aeval_eq_eval₂_evalInlMod (w₀ : β → A) (Q : MvPolynomial (α ⊕ β) A) :
    Ideal.Quotient.mk I (aeval (Sum.elim y₀ w₀) Q) =
      eval₂ (RingHom.id _) (fun j => Ideal.Quotient.mk I (w₀ j)) (evalInlMod I y₀ Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [evalInlMod_C]
  | add p q hp hq => simp only [map_add, hp, hq, eval₂_add]
  | mul_X p v hp =>
    simp only [map_mul, hp, eval₂_mul, aeval_X]
    cases v with
    | inl i => simp [evalInlMod_X_inl]
    | inr l => simp [evalInlMod_X_inr]

theorem evalInlMod_rename_inl (z : MvPolynomial α A) :
    evalInlMod (β := β) I y₀ (rename Sum.inl z) = C (Ideal.Quotient.mk I (aeval y₀ z)) := by
  induction z using MvPolynomial.induction_on with
  | C a => simp [evalInlMod_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, hp, rename_X, evalInlMod_X_inl, aeval_X]

variable {B : Type u} [CommRing B] [Fintype β]

noncomputable def substCoeffs (ζ : B → MvPolynomial α A) (P : MvPolynomial β B) : MvPolynomial (α ⊕ β) A :=
  ∑ d ∈ P.support, rename Sum.inl (ζ (P.coeff d)) * ∏ j, X (Sum.inr j) ^ d j

theorem map_eq_eval₂ (τ : B →+* A ⧸ I) (P : MvPolynomial β B) : map τ P = eval₂ (C.comp τ) X P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, eval₂_add]
  | mul_X p n hp => simp [hp]

theorem evalInlMod_substCoeffs (ζ : B → MvPolynomial α A) (τ : B →+* A ⧸ I) (P : MvPolynomial β B)
    (h : ∀ d ∈ P.support, Ideal.Quotient.mk I (aeval y₀ (ζ (P.coeff d))) = τ (P.coeff d)) :
    evalInlMod I y₀ (substCoeffs ζ P) = map τ P := by
  rw [substCoeffs, map_sum, map_eq_eval₂, eval₂_eq']
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [map_mul, map_prod, evalInlMod_rename_inl, h d hd]
  simp [evalInlMod_X_inr]

theorem eval₂_substCoeffs {F : Type u} [CommRing F] (π : A →+* F) (t : B →+* F) (y : α → F) (w : β → F)
    (ζ : B → MvPolynomial α A) (P : MvPolynomial β B)
    (h : ∀ d ∈ P.support, eval₂ π y (ζ (P.coeff d)) = t (P.coeff d)) :
    eval₂ π (Sum.elim y w) (substCoeffs ζ P) = eval₂ t w P := by
  rw [substCoeffs, eval₂_sum, eval₂_eq']
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [eval₂_mul, eval₂_rename, Sum.elim_comp_inl, h d hd, eval₂_prod]
  simp [eval₂_pow]

end

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem henselianFunctionHensel [CompleteSpace F] : HenselianFunctionHensel A F I := by
  classical
  intro B _ T τ hT m G y₀ hG hU
  have hlift : ∀ b, ∃ a, Ideal.Quotient.mk I a = τ b := fun b => Ideal.Quotient.mk_surjective _
  choose a ha using hlift
  let s : Finset B := Finset.univ.biUnion fun i => (G i).support.image fun d => (G i).coeff d
  have hs : ∀ i d, d ∈ (G i).support → (G i).coeff d ∈ s := fun i d hd =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hd⟩
  obtain ⟨q, ζ, hζ⟩ := exists_henselSystem_representsOn_finset (F := F) (I := I) s (fun b π => T π b) a (fun b _ => hT b _ (ha b))
  let H : Fin m → MvPolynomial (Fin q.m ⊕ Fin m) A := fun i => substCoeffs ζ (G i)
  have hP : ∀ i, evalInlMod I q.y₀ (H i) = map τ (G i) := fun i => evalInlMod_substCoeffs _ _ _ _ fun d hd => by
    rw [← ha]
    exact Ideal.Quotient.eq.2 (hζ _ (hs i d hd)).1
  have hH : ∀ i, aeval (Sum.elim q.y₀ y₀) (H i) ∈ I := fun i => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, mk_aeval_eq_eval₂_evalInlMod, hP, eval₂_map]
    simpa using hG i
  have hJ : ∃ u : A, u * (Matrix.of fun i j =>
      aeval (Sum.elim q.y₀ y₀) (pderiv (Sum.inr j) (H i))).det - 1 ∈ I := by
    obtain ⟨c, hc⟩ := hU.exists_left_inv
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨u, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, RingHom.map_det]
    have : (Ideal.Quotient.mk I).mapMatrix (Matrix.of fun i j =>
        aeval (Sum.elim q.y₀ y₀) (pderiv (Sum.inr j) (H i))) =
        Matrix.of fun i j => eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) (pderiv j (G i)) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
      rw [mk_aeval_eq_eval₂_evalInlMod, ← pderiv_evalInlMod, hP, pderiv_map, eval₂_map]
      simp
    rw [this, hc, sub_self]
  obtain ⟨r, ρ, σ, h1, h2, hsol⟩ := exists_henselSystem_extension (F := F) q m H y₀ hH hJ
  have hex : ∀ π : A →+* F, IsAdmissiblePoint I π → ∃ y, r.IsHenselSolution π y := fun π hπ => (existsUnique_isHenselSolution r π hπ).exists
  let sol : (A →+* F) → Fin r.m → F := fun π => if h : IsAdmissiblePoint I π then (hex π h).choose else 0
  have hsolP : ∀ π, IsAdmissiblePoint I π → r.IsHenselSolution π (sol π) := fun π h => by
    simp only [sol, h, dif_pos]
    exact (hex π h).choose_spec
  refine ⟨fun π l => sol π (σ l), fun l => ⟨r, X (σ l), by simp [h2], fun π hπ y hy => ?_⟩,
    fun π hπ i => ?_⟩
  · rw [eval₂_X]
    show sol π (σ l) = y (σ l)
    rw [(existsUnique_isHenselSolution r π hπ).unique (hsolP π hπ) hy]
  · obtain ⟨h3, h4, -⟩ := (hsol π _).1 (hsolP π hπ)
    have := h4 i
    rwa [eval₂_substCoeffs π (T π) _ _ ζ (G i) fun d hd => ((hζ _ (hs i d hd)).2 π hπ _ h3).symm] at this

theorem henselianFunctionComp [CompleteSpace F] : HenselianFunctionComp A F I := by
  intro B _ J T τ hT hJ
  refine ⟨fun π hπ => ⟨fun b => ?_, fun b hb => ?_⟩, fun f b a hf ha => ?_⟩
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (τ b)
    exact (norm_sub_lt_one_and_norm_le_one (hT b a ha) π hπ).2
  · have := norm_sub_lt_one_and_norm_le_one (hT b 0 (by simp [hJ b hb])) π hπ
    simpa using this.1
  obtain ⟨p, z, hz1, hz2⟩ := hf
  choose y₀ hy₀ using fun l => Ideal.Quotient.mk_surjective (τ (p.y₀ l))
  have e : (fun l => Ideal.Quotient.mk I (y₀ l)) = fun l => τ (p.y₀ l) := funext hy₀
  have hτ : ∀ Q : MvPolynomial (Fin p.m) B, eval₂ τ (fun l => τ (p.y₀ l)) Q = τ (aeval p.y₀ Q) := fun Q => by
    rw [aeval_def, eval₂_comp_left τ (algebraMap B B) p.y₀ Q]
    simp [Function.comp_def]
  obtain ⟨u, hu⟩ := p.hJ
  have hdet : τ u * τ (jacobian p.G p.y₀).det = 1 := by
    have := hJ _ hu
    rw [map_sub, map_mul, map_one, sub_eq_zero] at this
    exact this
  obtain ⟨y, hy, hsol⟩ := henselianFunctionHensel (F := F) (I := I) B T τ hT p.m p.G y₀
    (fun i => by
      rw [e, hτ]
      exact hJ _ (p.hG i))
    (by
      have : (Matrix.of fun i j => eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) (pderiv j (p.G i))) =
          τ.mapMatrix (jacobian p.G p.y₀) := by
        ext i j
        simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, jacobian]
        rw [e, hτ]
      rw [this, ← RingHom.map_det]
      exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hdet))
  refine isHenselianFunctionWithResidue_congr (isHenselianFunctionWithResidue_eval₂ T τ hT y y₀ hy z a ?_) fun π hπ => ?_
  · rw [ha, e, hτ]
    have := hJ _ hz1
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  · have hA : IsAdmissiblePoint J (T π) := ⟨fun b => by
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (τ b)
      exact (norm_sub_lt_one_and_norm_le_one (hT b a ha) π hπ).2, fun b hb => by
      have := norm_sub_lt_one_and_norm_le_one (hT b 0 (by simp [hJ b hb])) π hπ
      simpa using this.1⟩
    refine hz2 (T π) hA (y π) ⟨hsol π hπ, fun l => ?_⟩
    have := norm_sub_lt_one_and_norm_le_one (isHenselianFunctionWithResidue_add (hy l) (isHenselianFunctionWithResidue_neg (hT (p.y₀ l) (y₀ l) (hy₀ l)))) π hπ
    simpa [sub_eq_add_neg] using this.1

end IsHenselianFunction

theorem henselianFunction_properties : HenselianFunctionsForCompleteAlgClosed.{u} :=
  ⟨fun _ _ _ _ _ _ _ _ p π hπ => IsHenselianFunction.existsUnique_isHenselSolution p π hπ, fun _ _ _ _ _ _ _ _ => IsHenselianFunction.henselianFunctionRingOps,
    fun _ _ _ _ _ _ _ _ => IsHenselianFunction.henselianFunctionHensel, fun _ _ _ _ _ _ _ _ => IsHenselianFunction.henselianFunctionComp⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
