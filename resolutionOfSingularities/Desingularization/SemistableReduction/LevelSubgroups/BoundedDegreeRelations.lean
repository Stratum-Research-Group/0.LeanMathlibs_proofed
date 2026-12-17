import Desingularization.SemistableReduction.LevelSubgroups.WeightReduction

open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.WeightFiltrationGenerators
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames

variable {M : ℕ} {κ : Type u} [Field κ]

theorem algebra_isIntegral_of_isIntegral_X (Cb : Subalgebra κ (MvPolynomial (Fin M) κ))
    (hint : ∀ a, IsIntegral Cb (X a : MvPolynomial (Fin M) κ)) :
    Algebra.IsIntegral Cb (MvPolynomial (Fin M) κ) := by
  constructor
  intro x
  induction x using MvPolynomial.induction_on with
  | C c =>
    have : (C c : MvPolynomial (Fin M) κ) = algebraMap Cb _ ⟨C c, C_mem_subalgebra Cb c⟩ := rfl
    rw [this]; exact isIntegral_algebraMap
  | add f g hf hg => exact hf.add hg
  | mul_X f a hf => exact hf.mul (hint a)

theorem exists_fin_generators_of_isIntegral_X (Cb : Subalgebra κ (MvPolynomial (Fin M) κ))
    (hint : ∀ a, IsIntegral Cb (X a : MvPolynomial (Fin M) κ)) :
    ∃ (n : ℕ) (g : Fin n → MvPolynomial (Fin M) κ), (∀ k, g k ∈ Cb) ∧
      ∀ G ∈ Cb, ∃ Q : MvPolynomial (Fin n) κ, G = aeval g Q := by
  haveI := algebra_isIntegral_of_isIntegral_X Cb hint
  haveI : Algebra.FiniteType Cb (MvPolynomial (Fin M) κ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType κ Cb _
  haveI : Module.Finite Cb (MvPolynomial (Fin M) κ) := Algebra.IsIntegral.finite
  have hfg : (⊤ : Subalgebra κ Cb).FG :=
    fg_of_fg_of_fg κ Cb (MvPolynomial (Fin M) κ) (Algebra.FiniteType.out)
      (Module.finite_def.mp inferInstance) Subtype.val_injective
  haveI : Algebra.FiniteType κ Cb := ⟨hfg⟩
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp this
  refine ⟨n, fun k => (f (X k) : MvPolynomial (Fin M) κ), fun k => (f (X k)).2, fun G hG => ?_⟩
  obtain ⟨Q, hQ⟩ := hf ⟨G, hG⟩
  refine ⟨Q, ?_⟩
  have e1 : f = aeval fun k => f (X k) := MvPolynomial.algHom_ext fun k => by simp
  have := congrArg Subtype.val hQ
  simp only at this
  rw [← this]; conv_lhs => rw [e1]
  exact (AlgHom.congr_fun (comp_aeval (φ := Cb.val) (fun k => f (X k))) Q)

theorem aeval_sub_aeval_mem_of_sub_mem (I : Ideal (MvPolynomial (Fin M) κ)) {n : ℕ}
    (g g' : Fin n → MvPolynomial (Fin M) κ)
    (h : ∀ k, g k - g' k ∈ I) (Q : MvPolynomial (Fin n) κ) : aeval g Q - aeval g' Q ∈ I := by
  have e : ∀ f : Fin n → MvPolynomial (Fin M) κ, Ideal.Quotient.mkₐ κ I (aeval f Q) =
      aeval (fun k => Ideal.Quotient.mkₐ κ I (f k)) Q := fun f =>
    AlgHom.congr_fun (comp_aeval (φ := Ideal.Quotient.mkₐ κ I) f) Q
  have hgg : (fun k => Ideal.Quotient.mkₐ κ I (g k)) =
      fun k => Ideal.Quotient.mkₐ κ I (g' k) := by
    funext k; rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]; exact h k
  rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk κ, e, e, hgg]

theorem exists_totalDegree_bound_relations (I : Ideal (MvPolynomial (Fin M) κ)) {m : ℕ}
    (y : Fin m → MvPolynomial (Fin M) κ) :
    ∃ N₂ : ℕ, ∀ Q : MvPolynomial (Fin m) κ, aeval y Q ∈ I →
      Q ∈ Ideal.span {Q' : MvPolynomial (Fin m) κ | Q'.totalDegree ≤ N₂ ∧ aeval y Q' ∈ I} := by
  let K : Ideal (MvPolynomial (Fin m) κ) := Ideal.comap (aeval y) I
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian K : K.FG)
  refine ⟨s.sup totalDegree, fun Q hQ => ?_⟩
  have hQK : Q ∈ K := Ideal.mem_comap.mpr hQ
  rw [← hs] at hQK
  refine Ideal.span_mono ?_ hQK
  intro q hq
  have : q ∈ K := hs ▸ Ideal.subset_span hq
  exact ⟨Finset.le_sup (f := totalDegree) hq, Ideal.mem_comap.mp this⟩

end Desingularization.SemistableReduction.AnalyticFrames.WeightFiltrationGenerators
