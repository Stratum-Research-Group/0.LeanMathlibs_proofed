import Desingularization.SemistableReduction.StableCharts.ResidueOneHenselianFunctions
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ExistsLetterExtension
open Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] {e : ℕ}
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] (𝒜 : Atlas k K v)

def IsGradedTrivial (ℓ : HenselianPointAction k v F e) : Prop :=
  ∀ P s, IsPointOverValuation v P → (∀ l, ‖s l‖ ≤ 1) → ∀ f, f ≠ 0 → ‖ℓ.act P s f - P f‖ < ‖P f‖

theorem norm_act_sub_lt_one {ℓ : HenselianPointAction k v F e} (hgr : IsGradedTrivial ℓ) {P : K →ₐ[k] F} (hP : IsPointOverValuation v P) {s : Fin e → F}
    (hs : ∀ l, ‖s l‖ ≤ 1) {f : K} (hf : v f ≤ 1) : ‖ℓ.act P s f - P f‖ < 1 := by
  by_cases h0 : f = 0
  · subst h0; simp
  refine (hgr P s hP hs f h0).trans_le ?_
  have : ‖P f‖₊ ≤ 1 := (hP f).trans_le hf
  exact_mod_cast this

theorem isHenselianFunctionWithResidue_isActionExtension_apply (hL : HasGaussPointsOverValuation k v F) {ℓ : HenselianPointAction k v F e} (hgr : IsGradedTrivial ℓ) {i j : 𝒜.ι} (hij : 𝒜.le i j)
    {ν : 𝒜.R j} {T : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → (𝒜.R i →+* F)} (hT : IsActionExtension 𝒜 ℓ i j ν T)
    (b : 𝒜.R i) : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (fun π => T π b) (C ⟨b, 𝒜.le_R i j hij b.2⟩) := by
  obtain ⟨⟨τ, h1, -, h3⟩, -, hact⟩ := hT
  obtain ⟨c, hc⟩ := h3 b
  have hb := h1 b (C c) hc.symm
  have hR := Desingularization.HenselianFunctions.henselian_function_axioms.2.1 (MvPolynomial (Fin e) (𝒜.R j)) F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e)
  refine hR.2.2.1 _ _ _ hb (Ideal.subset_span ⟨c - ⟨b, 𝒜.le_R i j hij b.2⟩, ?_, by rw [map_sub]⟩)
  obtain ⟨P, hP, -, -⟩ := exists_isPointOverValuation_isGaussPoint (e := e) hL
  have hs0 : ∀ l, ‖(0 : Fin e → F) l‖ ≤ 1 := fun l => by simp
  have hadm := isAdmissible_evalPoint_of_mem_centredPoints 𝒜 (restrictPoint_mem_centredPoints 𝒜 hP j) (fun l => P (ν : K) * (0 : Fin e → F) l)
    (fun l => by simp)
  have hn := (hR.2.2.2.2.1 _ _ hb _ hadm).1
  rw [hact P 0 hP hs0] at hn
  have e1 : Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) (fun l => P (ν : K) * (0 : Fin e → F) l) (C c) = P (c : K) := by
    simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]
  rw [e1] at hn
  have e2 := norm_act_sub_lt_one hgr hP hs0 ((v.mem_integer_iff _).1 (𝒜.R_le i b.2))
  have e3 : ‖P (c : K) - P (b : K)‖ < 1 := by
    have : P (c : K) - P (b : K) = -(restrictPoint (ℓ.act P 0) (𝒜.R i) b - P (c : K)) + (ℓ.act P 0 (b : K) - P (b : K)) := by
      simp [restrictPoint]
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rw [norm_neg]; exact hn) e2)
  have e4 : ‖P ((c : K) - b)‖₊ < 1 := by rw [map_sub]; exact_mod_cast e3
  rw [hP] at e4
  simpa using e4

end Desingularization.SemistableReduction.FormalFlows.ExistsLetterExtension

namespace Desingularization.SemistableReduction.FormalFlows.ExistsLetterExtension
open Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] {e : ℕ}
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] (𝒜 : Atlas k K v)

theorem isActionExtension_apply_algebraMap (hL : HasGaussPointsOverValuation k v F) {ℓ : HenselianPointAction k v F e} (hgr : IsGradedTrivial ℓ) {i j : 𝒜.ι} (hij : 𝒜.le i j)
    {ν : 𝒜.R j} (hν : (ν : K) ≠ 0) {T : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → (𝒜.R i →+* F)}
    (hT : IsActionExtension 𝒜 ℓ i j ν T) (π : MvPolynomial (Fin e) (𝒜.R j) →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π)
    (c : k) (b : 𝒜.R i) (hb : (b : K) = algebraMap k K c) :
    T π b = π (C ⟨b, 𝒜.le_R i j hij b.2⟩) := by
  have hR := Desingularization.HenselianFunctions.henselian_function_axioms.2.1 (MvPolynomial (Fin e) (𝒜.R j)) F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e)
  refine eq_of_eq_at_gaussPoints 𝒜 hL j ν hν (isHenselianFunctionWithResidue_isActionExtension_apply 𝒜 hL hgr hij hT b) (hR.1 _) (fun P hP s hs => ?_) π hπ
  rw [hT.2.2 P s hP hs.1]
  simp [restrictPoint, Desingularization.HenselianFunctions.evalPoint, hb]

def IsResidueOneFactor (ℓ : HenselianPointAction k v F e) (j : 𝒜.ι) (ν : 𝒜.R j) (g : K) (y : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F) : Prop :=
  Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) y 1 ∧ ∀ P : K →ₐ[k] F, IsPointOverValuation v P → ∀ s : Fin e → F, (∀ l, ‖s l‖ ≤ 1) →
    ℓ.act P s g = P g * y (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l)

theorem exists_isResidueOneFactor_of_valuation_eq_one (hL : HasGaussPointsOverValuation k v F) {ℓ : HenselianPointAction k v F e} (hgr : IsGradedTrivial ℓ) {i j : 𝒜.ι} (hij : 𝒜.le i j)
    {ν : 𝒜.R j} {T : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → (𝒜.R i →+* F)}
    (hT : IsActionExtension 𝒜 ℓ i j ν T) (u : 𝒜.R i) (hu : v (u : K) = 1) :
    ∃ y, IsResidueOneFactor 𝒜 ℓ j ν u y ∧ ∀ π, T π u = π (C ⟨u, 𝒜.le_R i j hij u.2⟩) * y π := by
  have hR := Desingularization.HenselianFunctions.henselian_function_axioms.2.1 (MvPolynomial (Fin e) (𝒜.R j)) F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e)
  have hu0 : (u : K) ≠ 0 := by intro h; rw [h] at hu; simp at hu
  have hi : (u : K)⁻¹ ∈ 𝒜.R j := 𝒜.le_R i j hij (𝒜.inv_mem i _ u.2 hu)
  have h1 : (C ⟨u, 𝒜.le_R i j hij u.2⟩ : MvPolynomial (Fin e) (𝒜.R j)) * C ⟨_, hi⟩ = 1 := by
    rw [← map_mul, ← map_one C]; congr 1; exact Subtype.ext (by simp [hu0])
  have hy := (hR.2.1 _ _ _ _ (isHenselianFunctionWithResidue_isActionExtension_apply 𝒜 hL hgr hij hT u) (hR.1 (C ⟨_, hi⟩))).2.1
  rw [h1] at hy
  have hid : ∀ π : MvPolynomial (Fin e) (𝒜.R j) →+* F,
      T π u = π (C ⟨u, 𝒜.le_R i j hij u.2⟩) * (T π u * π (C ⟨_, hi⟩)) := by
    intro π
    rw [mul_comm (T π u), ← mul_assoc, ← map_mul, h1, map_one, one_mul]
  refine ⟨fun π => T π u * π (C ⟨_, hi⟩), ⟨hy, fun P hP s hs => ?_⟩, hid⟩
  have := hid (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l)
  beta_reduce
  rw [hT.2.2 P s hP hs] at this ⊢
  simpa [restrictPoint, Desingularization.HenselianFunctions.evalPoint] using this

end Desingularization.SemistableReduction.FormalFlows.ExistsLetterExtension
