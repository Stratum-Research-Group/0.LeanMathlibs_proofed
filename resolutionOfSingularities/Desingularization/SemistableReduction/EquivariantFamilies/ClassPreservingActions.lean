import Desingularization.SemistableReduction.EquivariantFamilies.PointActionIsometry
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.LetterComposition
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.HenselianFunctions.IsHenselianFunction

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [IsUltrametricDist F] [Algebra k F]

def PreservesClass {e : ℕ} (ℓ : HenselianPointAction k v F e) : Prop :=
  ∀ P s, IsPointOverValuation v P → (∀ i, ‖s i‖ ≤ 1) → Desingularization.AbsorbingWords.SameGraded P (ℓ.act P s)

theorem rename_mem_maximalIdealMvPolynomial {a n : ℕ} (σ : Fin a → Fin n) (q : MvPolynomial (Fin a) v.integer)
    (hq : q ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer a) : rename σ q ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n := by
  have : Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer a ≤ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n).comap (rename σ : _ →ₐ[v.integer] _).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨r, hr, rfl⟩
    show rename σ (C r) ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n
    rw [rename_C]
    exact Ideal.subset_span ⟨r, hr, rfl⟩
  exact this hq

theorem evalPoint_comp_rename {R : Type u} [CommRing R] {a n : ℕ} (Q : R →+* F) (s : Fin n → F)
    (σ : Fin a → Fin n) :
    (Desingularization.HenselianFunctions.evalPoint Q s).comp (rename σ : MvPolynomial (Fin a) R →ₐ[R] _).toRingHom = Desingularization.HenselianFunctions.evalPoint Q (fun i => s (σ i)) := by
  ext <;> simp [Desingularization.HenselianFunctions.evalPoint]

theorem isHenselianFunctionWithResidue_comp_rename [CompleteSpace F] {a n : ℕ} (σ : Fin a → Fin n)
    {g : (MvPolynomial (Fin a) v.integer →+* F) → F} {c : MvPolynomial (Fin a) v.integer}
    (hg : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer a) g c) :
    Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n)
      (fun π => g (π.comp (rename σ : MvPolynomial (Fin a) v.integer →ₐ[v.integer] _).toRingHom))
      (rename σ c) := by
  let ρ := (rename σ : MvPolynomial (Fin a) v.integer →ₐ[v.integer] _).toRingHom
  refine (Desingularization.HenselianFunctions.IsHenselianFunction.henselianFunctionComp_of_completeSpace (A := MvPolynomial (Fin n) v.integer) (F := F) (I := Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n)
    (MvPolynomial (Fin a) v.integer) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer a) (fun π => π.comp ρ)
    ((Ideal.Quotient.mk _).comp ρ) ?_ ?_).2 g c (rename σ c) hg rfl
  · intro b a0 ha
    exact Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply (ρ b)) (Ideal.Quotient.eq.1 ha.symm)
  · intro b hb
    exact Ideal.Quotient.eq_zero_iff_mem.2 (rename_mem_maximalIdealMvPolynomial σ b hb)

theorem isHenselianFunctionWithResidue_one [CompleteSpace F] {n : ℕ} :
    Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) (fun _ : MvPolynomial (Fin n) v.integer →+* F => (1 : F)) (C 1) := by
  rw [C_1]
  exact Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_congr (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply (1 : MvPolynomial (Fin n) v.integer)) fun π _ => (map_one π).symm

theorem isHenselianFunctionWithResidue_zero [CompleteSpace F] {n : ℕ} :
    Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) (fun _ : MvPolynomial (Fin n) v.integer →+* F => (0 : F)) (C 0) := by
  rw [C_0]
  exact Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_congr (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply (0 : MvPolynomial (Fin n) v.integer)) fun π _ => (map_zero π).symm

theorem exists_henselianFunction_eq_act_of_preservesClass [CompleteSpace F] {a n : ℕ} (ℓA : HenselianPointAction k v F a) (hA : PreservesClass ℓA) (P₀ : K →ₐ[k] F)
    (hP₀ : IsPointOverValuation v P₀) (σA : Fin a → Fin n) (c : v.integer) :
    ∃ h : (MvPolynomial (Fin n) v.integer →+* F) → F, Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) h (C c) ∧
      ∀ P s, IsPointOverValuation v P → (∀ i, ‖s i‖ ≤ 1) →
        ℓA.act P (fun i => s (σA i)) c = h (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) := by
  by_cases hc : (c : K) = 0
  · have : c = 0 := Subtype.ext hc
    subst this
    exact ⟨_, isHenselianFunctionWithResidue_zero, fun P s _ _ => by simp⟩
  obtain ⟨c', -, g, hg, hact⟩ := ℓA.hf c hc
  have hc1 : v ((c' : K) - 1) < 1 := by
    have hs0 : ∀ i : Fin a, ‖(0 : Fin a → F) i‖ ≤ 1 := fun i => by simp
    have h1 := hA P₀ 0 hP₀ hs0 c hc
    rw [hact P₀ 0 hP₀ hs0] at h1
    have hPc : 0 < ‖P₀ c‖ := by
      refine norm_pos_iff.2 fun h0 => hc ?_
      exact (map_eq_zero_iff P₀ P₀.toRingHom.injective).1 h0
    have h2 : ‖g (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) 0) - 1‖ < 1 := by
      have e : P₀ c * g (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) 0) - P₀ c =
          P₀ c * (g (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) 0) - 1) := by ring
      rw [e, norm_mul] at h1
      exact (mul_lt_iff_lt_one_right hPc).1 h1
    have h3 := (Desingularization.HenselianFunctions.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hg _ (isAdmissible_evalPoint_of_isPointOverValuation hP₀ hs0)).1
    have h4 : ‖P₀ ((c' : K) - 1)‖ < 1 := by
      have e : Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) (0 : Fin a → F) (C c') = P₀ c' := by simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]
      rw [e] at h3
      rw [map_sub, map_one]
      exact Desingularization.AbsorbingWords.HahnSeriesApproximation.norm_sub_lt_of_lt_of_lt (by rw [norm_sub_rev]; exact h3) h2
    have h5 : ‖P₀ ((c' : K) - 1)‖₊ < 1 := h4
    rwa [hP₀ ((c' : K) - 1)] at h5
  refine ⟨fun π => π (C c) *
    g (π.comp (rename σA : MvPolynomial (Fin a) v.integer →ₐ[v.integer] _).toRingHom), ?_, ?_⟩
  · refine Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_mul (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply (C c)) (isHenselianFunctionWithResidue_comp_rename σA hg)) ?_
    rw [rename_C, ← map_mul, ← map_sub]
    refine Ideal.subset_span ⟨c * c' - c, ?_, rfl⟩
    have e : ((c * c' - c : v.integer) : K) = (c : K) * ((c' : K) - 1) := by push_cast; ring
    rw [e, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right c.2 (zero_le) hc1
  · intro P s hP hs
    rw [hact P _ hP (fun i => hs (σA i))]
    show _ = (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) (C c) * g ((Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s).comp _)
    rw [evalPoint_comp_rename]
    simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]

end Desingularization.SemistableReduction.EquivariantActions.LetterComposition
