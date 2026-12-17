import Desingularization.LogResolution.HahnFieldEmbeddings.HenselSolutions
import Desingularization.LogResolution.ThickLocalUniformization.GaussBound
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.ThickLocalUniformization.HenselValuesBasic
import Desingularization.LogResolution.StableChartRefinement.ChartAtlasPoints
open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.ThickLocalUniformization.TaylorPullback
universe u
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure

theorem isFFiniteField_of_taylorDatum {g : Type u} [Field g] {p e : ℕ} [Fact p.Prime] [CharP g p] (t : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum g p e) :
    Desingularization.LogResolution.PushedBall.IsFFiniteField g := by
  classical
  have hc : ringChar g = p := ringChar.eq g p
  let mono : (Fin e → Fin p) → g := fun I => ∏ b, t.s b ^ (I b : ℕ)
  refine ⟨Field.toIsField g, hc ▸ (Fact.out : p.Prime), Finset.univ.image mono, fun c => ?_⟩
  obtain ⟨a, ha⟩ := t.pb c
  refine ⟨fun i => ∑ I ∈ Finset.univ.filter (fun I => mono I = i), a I, ?_⟩
  rw [hc]
  have e1 : ∀ i, (∑ I ∈ Finset.univ.filter (fun I => mono I = i), a I) ^ p * i =
      ∑ I ∈ Finset.univ.filter (fun I => mono I = i), mono I * a I ^ p := fun i => by
    rw [sum_pow_char, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [(Finset.mem_filter.1 hI).2, mul_comm]
  simp_rw [e1]
  rw [Finset.sum_fiberwise_of_maps_to (fun I _ => Finset.mem_image_of_mem mono (Finset.mem_univ I))]
  exact ha

theorem isFFiniteSubfield_fieldRange {g K : Type u} [Field g] [Field K] [Algebra g K] {p e : ℕ} [Fact p.Prime] [CharP g p]
    (t : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum g p e) : Desingularization.LogResolution.PushedBall.IsFFiniteSubfield (algebraMap g K).fieldRange :=
  Desingularization.LogResolution.PushedBall.IsPresentedFunction.RingEquivTransfer.of_ringEquiv
    (RingEquiv.ofBijective (algebraMap g K).rangeRestrictField
      ⟨(algebraMap g K).rangeRestrictField.injective, fun ⟨_, y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩)
    (isFFiniteField_of_taylorDatum t)

section
variable {k g K κ : Type u} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K] [Algebra k K]
  [Algebra k κ] {v : AbsoluteValue K ℝ} {N : ℕ} {U : MvPolynomial (Fin N) K}

theorem norm_pointOf_sub_le_of_endPoint_mem (B : GaussBase k κ v U) {x : K} (hx : B.W₀ x ∈ B.closureSubring) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (h : LetterSetup.IsAdmissible v U Q c) : ‖B.pointOf h x - Q x‖ ≤ ‖B.W₀ x - B.P₀ x‖ := by
  rw [B.pointOf_eq_closureEval_of_mem h x hx, ← closureEval_algHom_apply B.adm B.gauss h x, ← map_sub]
  exact norm_closureEval_le B.adm B.gauss h _

theorem pointOf_algebraMap_eq_tsum_taylorMap (B : GaussBase k κ v U) {p e : ℕ} [Fact p.Prime] [CharP g p] (t : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum g p e)
    (hT : ∀ c : g, B.W₀ (algebraMap g K c) ∈ B.closureSubring) {θ : ℝ} (hθ : θ < 1)
    (hl : ∀ c : g, ‖B.W₀ (algebraMap g K c) - B.P₀ (algebraMap g K c)‖ ≤ θ)
    {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : ∀ c : g, ‖Q (algebraMap g K c)‖ ≤ 1) {c' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (h : LetterSetup.IsAdmissible v U Q c') (c : g) :
    B.pointOf h (algebraMap g K c) = ∑' d : Fin e →₀ ℕ, Q (algebraMap g K (t.T c d)) *
      ∏ i, (B.pointOf h (algebraMap g K (t.s i)) - Q (algebraMap g K (t.s i))) ^ d i :=
  Desingularization.LogResolution.ThickLocalUniformization.GaussBounds.eq_tsum_taylorMap_of_norm_sub_le t ((Q : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (algebraMap g K)) ((B.pointOf h : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (algebraMap g K))
    hQ θ hθ (fun c => (norm_pointOf_sub_le_of_endPoint_mem B (hT c) h).trans (hl c)) c

end

section
variable {K F g : Type u} [Field K] [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
  [Field g] [Algebra g K]

open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.IsPresentedFunction in
theorem isPresentedFunctionWithResidue_tsum_taylorMap {p e : ℕ} [Fact p.Prime] [CharP g p] (t : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum g p e) (v' : Valuation K ℝ≥0)
    (hVg : ∀ c : g, v' (algebraMap g K c) ≤ 1)
    (σ : Fin e → (MvPolynomial (Fin 1) v'.integer →+* F) → F) (a : Fin e → MvPolynomial (Fin 1) v'.integer)
    (ha : ∀ b, a b ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1)
    (hσ : ∀ b, IsPresentedFunctionWithResidue (groundPolynomial (algebraMap g K).fieldRange v'.integer 1) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1) (σ b) (a b))
    (c : g) :
    IsPresentedFunctionWithResidue (groundPolynomial (algebraMap g K).fieldRange v'.integer 1) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1)
      (fun π => ∑' d : Fin e →₀ ℕ, π (C ⟨algebraMap g K (t.T c d), hVg _⟩) * ∏ b, σ b π ^ d b)
      (C ⟨algebraMap g K c, hVg c⟩) := by
  let ι : g →+* v'.integer := (algebraMap g K).codRestrict v'.integer fun x => hVg x
  letI : Algebra g (MvPolynomial (Fin 1) v'.integer) := (C.comp ι).toAlgebra
  have hal : ∀ x : g, algebraMap g (MvPolynomial (Fin 1) v'.integer) x = C ⟨algebraMap g K x, hVg x⟩ :=
    fun _ => rfl
  have hle : (algebraMap g K).fieldRange.toSubring ≤ v'.integer := by
    rintro _ ⟨x, rfl⟩; exact hVg x
  have hOK : IsGround (groundPolynomial (algebraMap g K).fieldRange v'.integer 1) := (isGround_groundPolynomial_iff hle 1).2 (isFFiniteSubfield_fieldRange t)
  have hto : ∀ x ∈ groundPolynomial (algebraMap g K).fieldRange v'.integer 1, ∃ y : g, algebraMap g _ y = x := by
    rintro _ ⟨r, ⟨y, hy⟩, rfl⟩
    exact ⟨y, by rw [hal]; congr 1; exact Subtype.ext hy⟩
  have hH := Desingularization.LogResolution.ThickLocalUniformization.henselValues.isPresentedFunctionWithResidue_tsum (κ := g) t σ a ha (fun b => overField_of_ground_le_range g hto (hσ b)) (t.T c)
  rw [Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum.const] at hH
  simp only [hal] at hH
  exact of_overField_of_range_le_ground (κ := g) hOK (fun y => ⟨⟨algebraMap g K y, hVg y⟩, ⟨y, rfl⟩, (hal y).symm⟩) hH

end

section
variable {K F : Type u} [Field K] [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {v' : Valuation K ℝ≥0}
  {e : ℕ}

open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions in
theorem mem_maximalIdealMvPolynomial_of_coeff_lt_one {a : MvPolynomial (Fin e) v'.integer} (h : ∀ d, v' ((a.coeff d : v'.integer) : K) < 1) :
    a ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer e := by
  rw [a.as_sum]
  refine Ideal.sum_mem _ fun d _ => ?_
  have : monomial d (a.coeff d) = C (a.coeff d) * monomial d 1 := by rw [C_mul_monomial, mul_one]
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, h d, rfl⟩)

open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions in
theorem mem_maximalIdealMvPolynomial_of_isGaussPoint {gr : Subring (MvPolynomial (Fin e) v'.integer)} (Q : v'.integer →+* F)
    (hQ : ∀ r : v'.integer, ‖Q r‖₊ = v' r) (s : Fin e → F) (hG : Desingularization.HenselianFunctions.IsGaussPoint Q s)
    {f : (MvPolynomial (Fin e) v'.integer →+* F) → F} {a : MvPolynomial (Fin e) v'.integer}
    (hf : IsPresentedFunctionWithResidue gr (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer e) f a) (hs : ‖f (Desingularization.HenselianFunctions.evalPoint Q s)‖ < 1) : a ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer e := by
  have hQr : ∀ r : v'.integer, ‖Q r‖ = v' r := fun r => by rw [← coe_nnnorm, hQ r]
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer e) (Desingularization.HenselianFunctions.evalPoint Q s) :=
    PointExtension.isAdmissible_evalPoint_of_norm_le_one (v := v') v'.integer Q (fun r => ⟨by rw [hQr]; exact_mod_cast r.2,
      fun h => by rw [hQr]; exact_mod_cast h⟩) s hG.1
  have h1 := (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hf _ hadm).1
  have h2 : ‖Desingularization.HenselianFunctions.evalPoint Q s a‖ < 1 := by
    have e1 : Desingularization.HenselianFunctions.evalPoint Q s a = f (Desingularization.HenselianFunctions.evalPoint Q s) - (f (Desingularization.HenselianFunctions.evalPoint Q s) - Desingularization.HenselianFunctions.evalPoint Q s a) := by ring
    rw [e1]
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (by rw [norm_neg]; exact max_lt hs h1)
  refine mem_maximalIdealMvPolynomial_of_coeff_lt_one fun d => ?_
  have := (hG.2 a d).trans_lt h2
  rw [hQr] at this
  exact_mod_cast this

end

end Desingularization.LogResolution.ThickLocalUniformization.TaylorPullback
