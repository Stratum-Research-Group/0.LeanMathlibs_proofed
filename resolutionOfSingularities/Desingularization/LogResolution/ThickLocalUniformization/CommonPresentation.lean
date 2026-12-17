import Desingularization.LogResolution.ThickLocalUniformization.PresentationExtension
open MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.PolynomialPresentations
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] {I : Ideal A}

namespace PresentationExtension
variable {P : ImplicitPresentation κ I} (E : PresentationExtension P) {F : Type u} [NormedField F]

def seriesValue (π : A →+* F) (yS : Fin P.m ⊕ Fin E.m₂ → F) (s : Fin P.r ⊕ Fin E.r₂) : F :=
  ∑' d : Fin (E.seriesArity s) →₀ ℕ, π (algebraMap κ A (E.series s d)) * ∏ i, yS (E.seriesArgument s i) ^ d i

def variableValues (π : A →+* F) (yS : Fin P.m ⊕ Fin E.m₂ → F) : (Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂) → F :=
  Sum.elim yS (E.seriesValue π yS)

variable {harg₂ : ∀ l i, Sum.elim P.y₀ E.w₀ (E.arg₂ l i) ∈ I} {hG₂ : ∀ j, aeval E.initialPoint (E.H j) ∈ I}
  {hJ₂ : ∃ u, u * (Matrix.of fun j a : Fin E.m₂ => E.jacobianEntry (E.H j) (Sum.inr a)).det - 1 ∈ I}

theorem seriesValue_comp_variableReindex (π : A →+* F) (Y : Fin (P.m + E.m₂) → F) :
    Sum.elim Y ((E.toPresentation harg₂ hG₂ hJ₂).seriesValue π Y) ∘ E.variableReindex = E.variableValues π (Y ∘ E.unknownsEquiv) := by
  funext x
  rcases x with x | s
  · rfl
  · show E.seriesValue π (Y ∘ E.unknownsEquiv) (E.seriesEquiv.symm (E.seriesEquiv s)) = _
    rw [Equiv.symm_apply_apply]; rfl

theorem eval₂_rename_variableReindex (π : A →+* F) (Y : Fin (P.m + E.m₂) → F)
    (p : MvPolynomial ((Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) A) :
    eval₂ π (Sum.elim Y ((E.toPresentation harg₂ hG₂ hJ₂).seriesValue π Y)) (rename E.variableReindex p) = eval₂ π (E.variableValues π (Y ∘ E.unknownsEquiv)) p := by
  exact (eval₂_rename π E.variableReindex _ p).trans (congrArg (fun g => eval₂ π g p) (E.seriesValue_comp_variableReindex π Y))

theorem aeval_rename_variableReindex (p : MvPolynomial ((Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) A) :
    aeval (Sum.elim (E.toPresentation harg₂ hG₂ hJ₂).y₀ fun l => algebraMap κ A ((E.toPresentation harg₂ hG₂ hJ₂).φ l 0))
      (rename E.variableReindex p) = aeval E.initialPoint p := by
  exact (aeval_rename E.variableReindex _ p).trans (congrArg (fun g => aeval g p) E.initialValueReindexed_comp_variableReindex)

theorem eval₂_equations_eq_zero_and_norm_lt_one {π : A →+* F} {Y : Fin (P.m + E.m₂) → F} (h : (E.toPresentation harg₂ hG₂ hJ₂).IsSolutionAt π Y) :
    (∀ x, eval₂ π (E.variableValues π (Y ∘ E.unknownsEquiv)) (E.equations x) = 0) ∧
      ∀ x, ‖Y (E.unknownsEquiv x) - π (Sum.elim P.y₀ E.w₀ x)‖ < 1 := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have := h.1 (E.unknownsEquiv x)
    have e : (E.toPresentation harg₂ hG₂ hJ₂).G (E.unknownsEquiv x) = rename E.variableReindex (E.equations x) := by
      show rename E.variableReindex (E.equations (E.unknownsEquiv.symm (E.unknownsEquiv x))) = _
      rw [Equiv.symm_apply_apply]
    rw [e] at this; exact (E.eval₂_rename_variableReindex π Y _).symm.trans this
  · have := h.2 (E.unknownsEquiv x)
    have e : (E.toPresentation harg₂ hG₂ hJ₂).y₀ (E.unknownsEquiv x) = Sum.elim P.y₀ E.w₀ x := by
      show Sum.elim P.y₀ E.w₀ (E.unknownsEquiv.symm (E.unknownsEquiv x)) = _
      rw [Equiv.symm_apply_apply]
    rw [e] at this; exact this

theorem variableValues_comp_inl (π : A →+* F) (yS : Fin P.m ⊕ Fin E.m₂ → F) :
    E.variableValues π yS ∘ Sum.map Sum.inl Sum.inl = Sum.elim (yS ∘ Sum.inl) (P.seriesValue π (yS ∘ Sum.inl)) := by
  funext x; rcases x with x | s <;> rfl

theorem isSolutionAt_of_toPresentation {π : A →+* F} {Y : Fin (P.m + E.m₂) → F} (h : (E.toPresentation harg₂ hG₂ hJ₂).IsSolutionAt π Y) :
    P.IsSolutionAt π (Y ∘ E.unknownsEquiv ∘ Sum.inl) := by
  refine ⟨fun j => ?_, fun a => (E.eval₂_equations_eq_zero_and_norm_lt_one h).2 (Sum.inl a)⟩
  have := (E.eval₂_equations_eq_zero_and_norm_lt_one h).1 (Sum.inl j)
  change eval₂ π (E.variableValues π (Y ∘ E.unknownsEquiv)) (rename (Sum.map Sum.inl Sum.inl) (P.G j)) = 0 at this
  rw [eval₂_rename, variableValues_comp_inl] at this; exact this

theorem eval₂_variableValues_rename_inl (π : A →+* F) (Y : Fin (P.m + E.m₂) → F) (z : MvPolynomial (Fin P.m ⊕ Fin P.r) A) :
    eval₂ π (E.variableValues π (Y ∘ E.unknownsEquiv)) (rename (Sum.map Sum.inl Sum.inl) z) =
      eval₂ π (Sum.elim (Y ∘ E.unknownsEquiv ∘ Sum.inl) (P.seriesValue π (Y ∘ E.unknownsEquiv ∘ Sum.inl))) z := by
  rw [eval₂_rename, variableValues_comp_inl]; rfl

theorem aeval_initialPoint_rename_inl (z : MvPolynomial (Fin P.m ⊕ Fin P.r) A) :
    aeval E.initialPoint (rename (Sum.map Sum.inl Sum.inl) z) = aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) z := by
  rw [aeval_rename, initialPoint_comp_inl]
end PresentationExtension

namespace PresentationExtension

@[reducible] def append (P Q : ImplicitPresentation κ I) : PresentationExtension P where
  m₂ := Q.m
  r₂ := Q.r
  n₂ := Q.n
  arg₂ := fun l i => Sum.inr (Q.arg l i)
  φ₂ := Q.φ
  H := fun j => rename (Sum.map Sum.inr Sum.inr) (Q.G j)
  w₀ := Q.y₀

variable (P Q : ImplicitPresentation κ I)

theorem append_initialPoint_comp_inr : (append P Q).initialPoint ∘ Sum.map Sum.inr Sum.inr = Sum.elim Q.y₀ fun l => algebraMap κ A (Q.φ l 0) := by
  funext x; rcases x with x | s <;> rfl

theorem append_extraSeriesArgument_mem : ∀ l i, Sum.elim P.y₀ (append P Q).w₀ ((append P Q).arg₂ l i) ∈ I := fun l i => Q.harg l i

theorem aeval_append_extraEquations_mem : ∀ j, aeval (append P Q).initialPoint ((append P Q).H j) ∈ I := fun j => by
  show aeval (append P Q).initialPoint (rename (Sum.map Sum.inr Sum.inr) (Q.G j)) ∈ I
  rw [aeval_rename, append_initialPoint_comp_inr]; exact Q.hG j

theorem append_jacobianEntry_rename_inr (q : MvPolynomial (Fin Q.m ⊕ Fin Q.r) A) (a : Fin Q.m) :
    (append P Q).jacobianEntry (rename (Sum.map Sum.inr Sum.inr) q) (Sum.inr a) =
      aeval (Sum.elim Q.y₀ fun l => algebraMap κ A (Q.φ l 0)) (pderiv (Sum.inl a) q) +
        ∑ l : Fin Q.r, aeval (Sum.elim Q.y₀ fun l => algebraMap κ A (Q.φ l 0)) (pderiv (Sum.inr l) q) *
          ∑ i : Fin (Q.n l), if Q.arg l i = a then algebraMap κ A (Q.φ l (Finsupp.single i 1)) else 0 := by
  have hinj : Function.Injective (Sum.map Sum.inr Sum.inr :
      Fin Q.m ⊕ Fin Q.r → (Fin P.m ⊕ Fin Q.m) ⊕ (Fin P.r ⊕ Fin Q.r)) :=
    Sum.map_injective.mpr ⟨Sum.inr_injective, Sum.inr_injective⟩
  simp only [jacobianEntry, Fintype.sum_sum_type]
  rw [show (Sum.inl (Sum.inr a) : (Fin P.m ⊕ Fin Q.m) ⊕ (Fin P.r ⊕ Fin Q.r)) =
    Sum.map Sum.inr Sum.inr (Sum.inl a) from rfl, pderiv_rename hinj, aeval_rename]
  have h1 : ∀ l : Fin P.r, pderiv (Sum.inr (Sum.inl l) : (Fin P.m ⊕ Fin Q.m) ⊕ (Fin P.r ⊕ Fin Q.r))
      (rename (Sum.map Sum.inr Sum.inr) q) = 0 :=
    fun l => pderiv_rename_of_notMem_range _ _ (by rintro (x | x) <;> simp) q
  simp only [h1, map_zero, zero_mul, Finset.sum_const_zero, zero_add]
  change aeval ((append P Q).initialPoint ∘ Sum.map Sum.inr Sum.inr) _ + _ = _
  rw [append_initialPoint_comp_inr]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show (Sum.inr (Sum.inr l) : (Fin P.m ⊕ Fin Q.m) ⊕ (Fin P.r ⊕ Fin Q.r)) =
    Sum.map Sum.inr Sum.inr (Sum.inr l) from rfl, pderiv_rename hinj, aeval_rename, append_initialPoint_comp_inr]
  congr 1
  unfold innerDerivative
  refine Finset.sum_congr rfl fun i _ => ?_
  show (if (Sum.inr (Q.arg l i) : Fin P.m ⊕ Fin Q.m) = Sum.inr a then _ else _) = _
  simp only [Sum.inr.injEq]; rfl

theorem append_exists_inv_det_jacobian_mod : ∃ u, u * (Matrix.of fun j a : Fin (append P Q).m₂ =>
    (append P Q).jacobianEntry ((append P Q).H j) (Sum.inr a)).det - 1 ∈ I := by
  obtain ⟨u, hu⟩ := Q.hJ
  refine ⟨u, ?_⟩
  convert hu using 4
  ext j a
  exact append_jacobianEntry_rename_inr P Q (Q.G j) a

theorem append_variableValues_comp_inr {F : Type u} [NormedField F] (π : A →+* F) (yS : Fin P.m ⊕ Fin Q.m → F) :
    (append P Q).variableValues π yS ∘ Sum.map Sum.inr Sum.inr = Sum.elim (yS ∘ Sum.inr) (Q.seriesValue π (yS ∘ Sum.inr)) := by
  funext x; rcases x with x | s <;> rfl

end PresentationExtension

section
variable {F : Type u} [NormedField F]

def IsGivenByPolynomial (P : ImplicitPresentation κ I) (z : MvPolynomial (Fin P.m ⊕ Fin P.r) A) (f : (A →+* F) → F) (a : A) : Prop :=
  aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) z - a ∈ I ∧
    ∀ π, IsAdmissible I π → ∀ y, P.IsSolutionAt π y → f π = eval₂ π (Sum.elim y (P.seriesValue π y)) z

theorem exists_presentation_isGivenByPolynomial_of_pair (P Q : ImplicitPresentation κ I) : ∃ P' : ImplicitPresentation κ I,
    (∀ z (f : (A →+* F) → F) a, IsGivenByPolynomial P z f a → ∃ z', IsGivenByPolynomial P' z' f a) ∧
    ∀ z (f : (A →+* F) → F) a, IsGivenByPolynomial Q z f a → ∃ z', IsGivenByPolynomial P' z' f a := by
  set E := PresentationExtension.append P Q
  refine ⟨E.toPresentation (PresentationExtension.append_extraSeriesArgument_mem P Q) (PresentationExtension.aeval_append_extraEquations_mem P Q) (PresentationExtension.append_exists_inv_det_jacobian_mod P Q), ?_, ?_⟩
  · rintro zf f a ⟨hzf, hf⟩
    refine ⟨rename E.variableReindex (rename (Sum.map Sum.inl Sum.inl) zf), ?_, fun π hπ Y hY => ?_⟩
    · rw [E.aeval_rename_variableReindex, E.aeval_initialPoint_rename_inl]; exact hzf
    · rw [hf π hπ _ (E.isSolutionAt_of_toPresentation hY), E.eval₂_rename_variableReindex, E.eval₂_variableValues_rename_inl]
  · rintro zg g a ⟨hzg, hg⟩
    refine ⟨rename E.variableReindex (rename (Sum.map Sum.inr Sum.inr) zg), ?_, fun π hπ Y hY => ?_⟩
    · rw [E.aeval_rename_variableReindex, aeval_rename, PresentationExtension.append_initialPoint_comp_inr]; exact hzg
    · have hQ : Q.IsSolutionAt π (Y ∘ E.unknownsEquiv ∘ Sum.inr) := by
        refine ⟨fun j => ?_, fun a => (E.eval₂_equations_eq_zero_and_norm_lt_one hY).2 (Sum.inr a)⟩
        have := (E.eval₂_equations_eq_zero_and_norm_lt_one hY).1 (Sum.inr j)
        change eval₂ π (E.variableValues π (Y ∘ E.unknownsEquiv)) (rename (Sum.map Sum.inr Sum.inr) (Q.G j)) = 0 at this
        rw [eval₂_rename, PresentationExtension.append_variableValues_comp_inr] at this; exact this
      rw [hg π hπ _ hQ, E.eval₂_rename_variableReindex, eval₂_rename, PresentationExtension.append_variableValues_comp_inr]; rfl

theorem exists_common_presentation : ∀ (n : ℕ) (f : Fin n → (A →+* F) → F), (∀ i, IsHenselFunction κ I (f i)) →
    ∃ P : ImplicitPresentation κ I, ∀ i, ∃ z a, IsGivenByPolynomial P z (f i) a := by
  intro n
  induction n with
  | zero => intro f _; exact ⟨emptyPresentation, fun i => i.elim0⟩
  | succ n ih =>
    intro f hf
    obtain ⟨P, hP⟩ := ih (fun i => f i.succ) fun i => hf i.succ
    obtain ⟨a, Q, z, hz⟩ := hf 0
    obtain ⟨P', h1, h2⟩ := exists_presentation_isGivenByPolynomial_of_pair (F := F) P Q
    refine ⟨P', fun i => Fin.cases ?_ (fun i => ?_) i⟩
    · obtain ⟨z', h⟩ := h2 z (f 0) a hz
      exact ⟨z', a, h⟩
    · obtain ⟨z₁, a₁, h⟩ := hP i
      obtain ⟨z', h'⟩ := h1 z₁ _ a₁ h
      exact ⟨z', a₁, h'⟩

theorem isPresentedFunctionWithResidue_of_tsum (P : ImplicitPresentation κ I) {N : ℕ} (e : Fin N → Fin P.m) (he : ∀ i, P.y₀ (e i) ∈ I)
    (ψ : MvPowerSeries (Fin N) κ) (g : (A →+* F) → F)
    (hg : ∀ π, IsAdmissible I π → ∀ y, P.IsSolutionAt π y →
      g π = ∑' d : Fin N →₀ ℕ, π (algebraMap κ A (ψ d)) * ∏ i, y (e i) ^ d i) :
    IsPresentedFunctionWithResidue κ I g (algebraMap κ A (ψ 0)) := by
  let E : PresentationExtension P := ⟨0, 1, fun _ => N, fun _ i => Sum.inl (e i), fun _ => ψ, fun j => j.elim0, fun j => j.elim0⟩
  have h1 : ∀ l i, Sum.elim P.y₀ E.w₀ (E.arg₂ l i) ∈ I := fun _ i => he i
  have h2 : ∀ j, aeval E.initialPoint (E.H j) ∈ I := fun j => j.elim0
  have h3 : ∃ u, u * (Matrix.of fun j a : Fin E.m₂ => E.jacobianEntry (E.H j) (Sum.inr a)).det - 1 ∈ I :=
    ⟨1, by
      have : IsEmpty (Fin E.m₂) := inferInstanceAs (IsEmpty (Fin 0))
      simp [Matrix.det_isEmpty]⟩
  refine ⟨E.toPresentation h1 h2 h3, rename E.variableReindex (X (Sum.inr (Sum.inr (0 : Fin 1)))), ?_, fun π hπ Y hY => ?_⟩
  · rw [E.aeval_rename_variableReindex, aeval_X]
    show algebraMap κ A (ψ 0) - algebraMap κ A (ψ 0) ∈ I
    simp
  · rw [hg π hπ _ (E.isSolutionAt_of_toPresentation hY), E.eval₂_rename_variableReindex, eval₂_X]; rfl
end

end
end Desingularization.LogResolution.ThickLocalUniformization.PolynomialPresentations
