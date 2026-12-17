import Desingularization.LogResolution.HahnFieldEmbeddings.NormCloseAction
open IntermediateField MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.GaussExtension
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem mem_adjoinTuple (K : IntermediateField k Ω) (a : Fin N → Ω) (i : Fin N) : a i ∈ adjoinTuple K a :=
  (le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩)

theorem exists_extension_of_isGaussTuple (hG : IsGaussTuple (normValuation Ω) K.val a 1) {e : ℕ} (ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e)
    (hℓ : IsNormClose ℓ) (P : adjoinTuple K a →ₐ[k] Ω) (s : Fin e → Ω)
    (h : IsIsometricPoint (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)) P ∧ ∀ i, ‖s i‖ ≤ 1) :
    ∃ ψ : adjoinTuple K a →ₐ[k] Ω, (∀ x : K, ψ (inclusion le_sup_left x) =
        ℓ.act (P.comp (inclusion (le_sup_left : K ≤ adjoinTuple K a))) s x) ∧
      (∀ i, ψ ⟨a i, mem_adjoinTuple K a i⟩ = P ⟨a i, mem_adjoinTuple K a i⟩) ∧ ∀ x, ‖ψ x‖ = ‖(x : Ω)‖ := by
  set PK := P.comp (inclusion (le_sup_left : K ≤ adjoinTuple K a))
  have hPK : IsIsometricPoint (Desingularization.restrict (normValuation Ω) K) PK := fun x => h.1 (inclusion le_sup_left x)
  have hsg : Desingularization.AbsorbingWords.SameGraded PK (ℓ.act PK s) := fun f hf => hℓ PK s hPK h.2 f hf
  have hφ : ∀ x, ‖ℓ.act PK s x‖ = ‖(x : Ω)‖ := fun x => (hsg.norm_eq x).trans (norm_apply_of_isIsometricPoint hPK x)
  have hGP := isGaussTuple_comp_of_isometry (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) hG P (norm_apply_of_isIsometricPoint h.1)
  have hGφ := isGaussTuple_of_sameGraded hsg hGP
  obtain ⟨ψ, h1, h2, h3⟩ := exists_isometric_extension_of_isGaussTuple (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) le_rfl
    (fun _ => one_pos) hG hφ hGφ
  exact ⟨ψ, h1, h2, h3⟩

open Classical in
noncomputable def extendAlongGauss (hG : IsGaussTuple (normValuation Ω) K.val a 1) {e : ℕ} (ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e)
    (hℓ : IsNormClose ℓ) (P : adjoinTuple K a →ₐ[k] Ω) (s : Fin e → Ω) : adjoinTuple K a →ₐ[k] Ω :=
  if h : IsIsometricPoint (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)) P ∧ ∀ i, ‖s i‖ ≤ 1 then
    Classical.choose (exists_extension_of_isGaussTuple hG ℓ hℓ P s h) else P

theorem extendAlongGauss_spec (hG : IsGaussTuple (normValuation Ω) K.val a 1) {e : ℕ} (ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e)
    (hℓ : IsNormClose ℓ) (P : adjoinTuple K a →ₐ[k] Ω) (s : Fin e → Ω)
    (h : IsIsometricPoint (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)) P ∧ ∀ i, ‖s i‖ ≤ 1) :
    (∀ x : K, extendAlongGauss hG ℓ hℓ P s (inclusion le_sup_left x) =
        ℓ.act (P.comp (inclusion (le_sup_left : K ≤ adjoinTuple K a))) s x) ∧
      (∀ i, extendAlongGauss hG ℓ hℓ P s ⟨a i, mem_adjoinTuple K a i⟩ = P ⟨a i, mem_adjoinTuple K a i⟩) ∧
      ∀ x, ‖extendAlongGauss hG ℓ hℓ P s x‖ = ‖(x : Ω)‖ := by
  rw [extendAlongGauss, dif_pos h]
  exact Classical.choose_spec (exists_extension_of_isGaussTuple hG ℓ hℓ P s h)

end Desingularization.LogResolution.AdditiveWords.GaussExtension
