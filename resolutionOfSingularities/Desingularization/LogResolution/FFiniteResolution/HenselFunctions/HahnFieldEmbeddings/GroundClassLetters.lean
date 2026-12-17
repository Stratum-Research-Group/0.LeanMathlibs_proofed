import Desingularization.LogResolution.HahnFieldEmbeddings.PolynomialNormEstimates
import Desingularization.HahnEmbedding.GradedTrivialAutomorphisms
import Desingularization.LogResolution.StableChartRefinement.ChartAtlas
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.ThickLocalUniformization.HenselValuesBasic
open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.LetterComposition
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [IsUltrametricDist F] [Algebra k F]

def PreservesGroundClass {e : ℕ} (ℓ : ParametrizedPointMap k v F e) : Prop :=
  ∀ P s, IsIsometricPoint v P → (∀ i, ‖s i‖ ≤ 1) → Desingularization.AbsorbingWords.SameGraded P (ℓ.act P s)

theorem norm_restrictPoint_le_one {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) (r : v.integer) : ‖restrictPoint P v.integer r‖ ≤ 1 := by
  have : ‖P (r : K)‖₊ ≤ 1 := (hP r).trans_le r.2
  exact this

theorem isAdmissible_evalPoint_restrictPoint {e : ℕ} {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {s : Fin e → F} (hs : ∀ i, ‖s i‖ ≤ 1) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) :=
  Desingularization.HenselianFunctions.Overconvergence.isAdmissible_evalPoint v v.integer le_rfl (restrictPoint P v.integer) (fun r => hP r) s hs

theorem isIsometricPoint_of_norm_eq {P Q : K →ₐ[k] F} (hP : IsIsometricPoint v P) (h : ∀ f, ‖Q f‖ = ‖P f‖) : IsIsometricPoint v Q :=
  fun f => by rw [← hP f]; exact NNReal.eq (by simpa using h f)

theorem isIsometricPoint_of_sameGraded {P Q : K →ₐ[k] F} (hP : IsIsometricPoint v P) (h : Desingularization.AbsorbingWords.SameGraded P Q) : IsIsometricPoint v Q :=
  isIsometricPoint_of_norm_eq hP h.norm_eq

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

theorem groundField_toSubring_le_integer {e : ℕ} (ℓ : ParametrizedPointMap k v F e) : ℓ.gr.toSubring ≤ v.integer :=
  fun c hc => (Valuation.mem_integer_iff _ _).2 (ℓ.gr_ok.2 c hc)

theorem isPresentedFunctionWithResidue_rename {γ : Subfield K} (hle : γ.toSubring ≤ v.integer) {a n : ℕ} (σ : Fin a → Fin n)
    {g : (MvPolynomial (Fin a) v.integer →+* F) → F} {c : MvPolynomial (Fin a) v.integer}
    (hg : IsPresentedFunctionWithResidue (groundPolynomial γ v.integer a) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer a) g c) :
    IsPresentedFunctionWithResidue (groundPolynomial γ v.integer n) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n)
      (fun π => g (π.comp (rename σ : MvPolynomial (Fin a) v.integer →ₐ[v.integer] _).toRingHom)) (rename σ c) :=
  IsPresentedFunction.comp_ringHom _ (fun x hx => rename_mem_maximalIdealMvPolynomial σ x hx)
    (IsPresentedFunction.isGround_groundPolynomial_of_map_C hle le_rfl _ fun r => by
      show rename σ (C r) = C _
      rw [rename_C]; rfl) hg

variable [CompleteSpace F]

theorem exists_act_eq_isPresentedFunctionWithResidue {a n : ℕ} (ℓA : ParametrizedPointMap k v F a) (hA : PreservesGroundClass ℓA) (P₀ : K →ₐ[k] F)
    (hP₀ : IsIsometricPoint v P₀) (σA : Fin a → Fin n) (c : v.integer) :
    ∃ h : (MvPolynomial (Fin n) v.integer →+* F) → F,
      IsPresentedFunctionWithResidue (groundPolynomial ℓA.gr v.integer n) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer n) h (C c) ∧
      ∀ P s, IsIsometricPoint v P → (∀ i, ‖s i‖ ≤ 1) →
        ℓA.act P (fun i => s (σA i)) c = h (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) := by
  by_cases hc : (c : K) = 0
  · have : c = 0 := Subtype.ext hc
    subst this
    exact ⟨fun _ => 0, IsPresentedFunction.congr (IsPresentedFunction.const (C 0)) fun π _ => by simp, fun P s _ _ => by simp⟩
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
    have h3 := (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hg _ (isAdmissible_evalPoint_restrictPoint hP₀ hs0)).1
    have h4 : ‖P₀ ((c' : K) - 1)‖ < 1 := by
      have e : Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) (0 : Fin a → F) (C c') = P₀ c' := by simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]
      rw [e] at h3
      rw [map_sub, map_one]
      exact Desingularization.AbsorbingWords.HahnSeriesApproximation.norm_sub_lt_of_lt_of_lt (by rw [norm_sub_rev]; exact h3) h2
    have h5 : ‖P₀ ((c' : K) - 1)‖₊ < 1 := h4
    rwa [hP₀ ((c' : K) - 1)] at h5
  refine ⟨fun π => π (C c) *
    g (π.comp (rename σA : MvPolynomial (Fin a) v.integer →ₐ[v.integer] _).toRingHom), ?_, ?_⟩
  · refine IsPresentedFunction.of_sub_mem (IsPresentedFunction.mul (IsPresentedFunction.const (C c)) (isPresentedFunctionWithResidue_rename (groundField_toSubring_le_integer ℓA) σA hg)) ?_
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

end Desingularization.LogResolution.AdditiveWords.LetterComposition
