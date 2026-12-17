import Desingularization.LogResolution.ThickLocalUniformization.ChartParamPullback
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.ClosedSubringPBasis
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionTateExpansion
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.DoubleCoeffBounds
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.ThickLocalUniformization.TaylorPullback
universe u
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ClosureEvaluation Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses

section
variable {k g K κ : Type u} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K] [Algebra k K]
  [Algebra k κ] {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {n : ℕ} {U₀ : MvPolynomial (Fin n) v'.integer}

def HasHenselRepresentation (B : LetterSetup.GaussBase k κ v (rename Fin.castSucc (map v'.integer.subtype U₀))) (α : Fin n → v'.integer)
    (x : K) : Prop :=
  ∃ G : (MvPolynomial (Fin 1) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ,
    IsPresentedFunction (groundPolynomial (algebraMap g K).fieldRange v'.integer 1) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1) G ∧
    ∀ (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (h : LetterSetup.IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P (chartParams P α (s 0))),
      B.pointOf h x = G (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v'.integer) s)

theorem evalPoint_C (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ) (r : v'.integer) :
    Desingularization.HenselianFunctions.evalPoint (restrictPoint P v'.integer) s (C r) = P r := by simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]

theorem valuation_le_one_and_mem_preimageClosure_of_mem_adjoin [IsAlgClosed κ] (hv : ∀ f, v f = v' f)
    (B : LetterSetup.GaussBase k κ v (rename Fin.castSucc (map v'.integer.subtype U₀))) {A : Finset K}
    {p e : ℕ} [Fact p.Prime] [CharP g p] (t : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum g p e) (hsA : ∀ b, algebraMap g K (t.s b) ∈ A)
    (gP : ∀ c : g, ‖B.P₀ (algebraMap g K c)‖ ≤ 1) {θ : ℝ} (hθ : θ < 1)
    (hl : ∀ c : g, ‖B.W₀ (algebraMap g K c) - B.P₀ (algebraMap g K c)‖ ≤ θ) (α : Fin n → v'.integer)
    (hα : v' ((eval α U₀ : v'.integer) : K) = 1)
    (hAG : ∀ a ∈ A, v' a ≤ 1 ∧ B.W₀ a ∈ B.closureSubring ∧ HasHenselRepresentation (g := g) B α a) (x : K)
    (hx : x ∈ Algebra.adjoin g (A : Set K)) : v' x ≤ 1 ∧ x ∈ B.preimageClosure ∧ HasHenselRepresentation (g := g) B α x := by
  classical
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hVg : ∀ c : g, v' (algebraMap g K c) ≤ 1 := fun c => by
    have := gP c; rw [B.adm.norm_Q, hv] at this; exact_mod_cast this
  have hPr : ∀ {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}, (∀ f, ‖P f‖ = v f) → ∀ c : g, ‖P (algebraMap g K c)‖ ≤ 1 := fun hP c => by
    rw [hP, ← B.adm.norm_Q]; exact gP c
  haveI : CharP (Desingularization.AbsorbingWords.RealHahnSeries κ) p := charP_of_injective_ringHom
    (f := (B.P₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (algebraMap g K)) ((B.P₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (algebraMap g K)).injective p
  have hT : ∀ c : g, B.W₀ (algebraMap g K c) ∈ B.closureSubring :=
    apply_mem_closedSubring_of_pBasis_mem t (Desingularization.AbsorbingWords.ContinuousExtensionToClosure.isClosed_rangeClosure _) (π := (B.P₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (algebraMap g K))
      (χ := (B.W₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (algebraMap g K)) (fun c => apply_mem_rangeClosure B.adm _)
      (fun c => by
        show ‖B.W₀ (algebraMap g K c)‖ ≤ 1
        rw [B.sg.norm_eq]; exact gP c) hθ hl (fun b => (hAG _ (hsA b)).2.1)
  choose G hG hGv using fun b => (hAG _ (hsA b)).2.2
  choose a ha using hG
  let σ : Fin e → (MvPolynomial (Fin 1) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ := fun b π =>
    G b π - π (C ⟨algebraMap g K (t.s b), hVg _⟩)
  have hσ : ∀ b, IsPresentedFunctionWithResidue (groundPolynomial (algebraMap g K).fieldRange v'.integer 1) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1) (σ b)
      (a b + -C ⟨algebraMap g K (t.s b), hVg _⟩) := fun b =>
    IsPresentedFunction.congr (IsPresentedFunction.add (ha b) (IsPresentedFunction.neg (IsPresentedFunction.const _))) (fun π _ => sub_eq_add_neg _ _)
  have h₁ := isAdmissible_chartParams hv U₀ α hα B.adm.norm_Q (B.adm.norm_c (Fin.last n))
  have hσm : ∀ b, a b + -C ⟨algebraMap g K (t.s b), hVg _⟩ ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1 := fun b => by
    have hP₀ : ∀ r : v'.integer, ‖restrictPoint B.P₀ v'.integer r‖₊ = v' r := fun r =>
      NNReal.eq (by rw [coe_nnnorm]; exact (B.adm.norm_Q r).trans (hv r))
    refine mem_maximalIdealMvPolynomial_of_isGaussPoint _ hP₀ _ (isGaussPoint_restrictPoint_baseParams_last B) (hσ b) ?_
    have e1 : σ b (Desingularization.HenselianFunctions.evalPoint (restrictPoint B.P₀ v'.integer) fun _ => B.c₀ (Fin.last n)) =
        B.pointOf h₁ (algebraMap g K (t.s b)) - B.P₀ (algebraMap g K (t.s b)) := by
      simp only [σ]; rw [evalPoint_C, ← hGv b B.P₀ _ h₁]
    rw [e1]
    exact (norm_pointOf_sub_le_of_endPoint_mem B (hT _) h₁).trans_lt ((hl _).trans_lt hθ)
  induction hx using Algebra.adjoin_induction with
  | mem a' ha' =>
    obtain ⟨h1, h2, h3⟩ := hAG a' ha'
    exact ⟨h1, h2, h3⟩
  | algebraMap c =>
    refine ⟨hVg c, hT c, _, ⟨_, isPresentedFunctionWithResidue_tsum_taylorMap t v' hVg σ _ hσm hσ c⟩, fun P s h => ?_⟩
    have hP : ∀ f, ‖P f‖ = v f := h.norm_Q
    rw [pointOf_algebraMap_eq_tsum_taylorMap B t hT hθ hl (hPr hP) h c]
    refine tsum_congr fun d => ?_
    rw [evalPoint_C]
    congr 1
    refine Finset.prod_congr rfl fun b _ => ?_
    simp only [σ]
    rw [evalPoint_C, ← hGv b P s h]
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hxK, Gx, ⟨ax, hGx⟩, hxG⟩ := hx
    obtain ⟨hy1, hyK, Gy, ⟨ay, hGy⟩, hyG⟩ := hy
    refine ⟨(v'.integer.add_mem hx1 hy1 :), add_mem hxK hyK, _,
      ⟨_, IsPresentedFunction.add hGx hGy⟩, fun P s h => ?_⟩
    rw [map_add, hxG P s h, hyG P s h]
  | mul x y _ _ hx hy =>
    obtain ⟨hx1, hxK, Gx, ⟨ax, hGx⟩, hxG⟩ := hx
    obtain ⟨hy1, hyK, Gy, ⟨ay, hGy⟩, hyG⟩ := hy
    refine ⟨(v'.integer.mul_mem hx1 hy1 :), mul_mem hxK hyK, _,
      ⟨_, IsPresentedFunction.mul hGx hGy⟩, fun P s h => ?_⟩
    rw [map_mul, hxG P s h, hyG P s h]

theorem exists_pointOf_eq_mul_one_add_of_mem_adjoin [IsAlgClosed κ] (hv : ∀ f, v f = v' f) (hr : ∃ r : K, r ≠ 0 ∧ v' r < 1)
    (B : LetterSetup.GaussBase k κ v (rename Fin.castSucc (map v'.integer.subtype U₀))) {A : Finset K}
    {p e : ℕ} [Fact p.Prime] [CharP g p] (t : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum g p e) (hsA : ∀ b, algebraMap g K (t.s b) ∈ A)
    (gP : ∀ c : g, ‖B.P₀ (algebraMap g K c)‖ ≤ 1) {θ : ℝ} (hθ : θ < 1)
    (hl : ∀ c : g, ‖B.W₀ (algebraMap g K c) - B.P₀ (algebraMap g K c)‖ ≤ θ) (α : Fin n → v'.integer)
    (hα : v' ((eval α U₀ : v'.integer) : K) = 1)
    (hAG : ∀ a ∈ A, v' a ≤ 1 ∧ B.W₀ a ∈ B.closureSubring ∧ HasHenselRepresentation (g := g) B α a) (x : K)
    (hx : x ∈ Algebra.adjoin g (A : Set K)) (hx0 : x ≠ 0) :
    ∃ f' : (MvPolynomial (Fin 1) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ,
      IsPresentedFunctionWithResidue (groundPolynomial (algebraMap g K).fieldRange v'.integer 1) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1) f' 0 ∧
      ∀ (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ) (hP : ∀ f, ‖P f‖ = v f) (hs : ‖s 0‖ ≤ 1),
        B.pointOf (isAdmissible_chartParams hv U₀ α hα hP hs) x = P x * (1 + f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v'.integer) s)) := by
  obtain ⟨hxV, hMemPreimageClosure, G, ⟨a, hG⟩, hGv⟩ := valuation_le_one_and_mem_preimageClosure_of_mem_adjoin hv B t hsA gP hθ hl α hα hAG x hx
  let ϖ : v'.integer := ⟨x, hxV⟩
  let f : (MvPolynomial (Fin 1) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ := fun π => G π - π (C ϖ)
  have hf : IsPresentedFunction (groundPolynomial (algebraMap g K).fieldRange v'.integer 1) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1) f :=
    ⟨_, IsPresentedFunction.congr (IsPresentedFunction.add hG (IsPresentedFunction.neg (IsPresentedFunction.const (C ϖ)))) (fun π _ => sub_eq_add_neg _ _)⟩
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hO : PresentedFunctionOverconvergence.{u} := presentedFunctionOverconvergence_of_descendsToCharts fun K _ v γ hγ _ F _ _ _ _ e f hf =>
    Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.Overconvergence.hasOverconvergenceRescaling K v γ hγ F e f hf
  have hVg : ∀ c : g, v' (algebraMap g K c) ≤ 1 := fun c => by
    have := gP c; rw [B.adm.norm_Q, hv] at this; exact_mod_cast this
  have hγ : ∀ c ∈ (algebraMap g K).fieldRange, c ≠ 0 → v' c = 1 := by
    rintro _ ⟨c, rfl⟩ hc
    have hc' : c ≠ 0 := fun h => hc (by rw [h, map_zero])
    refine le_antisymm (hVg c) ?_
    have h2 := hVg c⁻¹
    rw [map_inv₀, map_inv₀] at h2
    have hpos : 0 < v' (algebraMap g K c) := v'.pos_iff.2 hc
    exact (inv_le_one₀ hpos).1 h2
  have hγV : (algebraMap g K).fieldRange.toSubring ≤ v'.integer := by
    rintro _ ⟨c, rfl⟩; exact hVg c
  have hP₀ : ∀ r : v'.integer, ‖restrictPoint B.P₀ v'.integer r‖₊ = v' r := fun r =>
    NNReal.eq (by rw [coe_nnnorm]; exact (B.adm.norm_Q r).trans (hv r))
  have h₁ := isAdmissible_chartParams hv U₀ α hα B.adm.norm_Q (B.adm.norm_c (Fin.last n))
  have hθ' : ‖f (Desingularization.HenselianFunctions.evalPoint (restrictPoint B.P₀ v'.integer) fun _ => B.c₀ (Fin.last n))‖₊ ≤ ‖B.W₀ x - B.P₀ x‖₊ := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm]
    have e : f (Desingularization.HenselianFunctions.evalPoint (restrictPoint B.P₀ v'.integer) fun _ => B.c₀ (Fin.last n)) = B.pointOf h₁ x - B.P₀ x := by
      simp only [f]
      rw [← hGv B.P₀ _ h₁]
      simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint, ϖ]
    rw [e]
    exact norm_pointOf_sub_le_of_endPoint_mem (k := k) B hMemPreimageClosure h₁
  have hθϖ : ‖B.W₀ x - B.P₀ x‖₊ < v' (ϖ : K) := by
    rw [← NNReal.coe_lt_coe, coe_nnnorm]
    have := B.sg x hx0
    rwa [B.adm.norm_Q, hv] at this
  obtain ⟨ρ, hρ, hν⟩ := hO K v' (algebraMap g K).fieldRange hγ (Desingularization.AbsorbingWords.RealHahnSeries κ) 1 f hf _ _ _ ϖ hP₀ (isGaussPoint_restrictPoint_baseParams_last B) hθ'
    hθϖ hr
  obtain ⟨S, hS, hR⟩ := hν 1 (by simpa using hρ)
  obtain ⟨f', hf'0, hf'⟩ := hR v'.integer le_rfl hγV (fun r hr => hS r hr)
  refine ⟨f', hf'0, fun P s hP hs => ?_⟩
  have hiso : ∀ r : v'.integer, ‖restrictPoint P v'.integer r‖₊ = v' r := fun r =>
    NNReal.eq (by rw [coe_nnnorm]; exact (hP r).trans (hv r))
  have hs' : ∀ i, ‖s i‖ ≤ 1 := fun i => by
    have : i = 0 := Subsingleton.elim _ _
    subst this; exact hs
  have e := hf' (restrictPoint P v'.integer) s hiso hs'
  have e1 : (restrictPoint P v'.integer).comp (Subring.inclusion (le_refl v'.integer)) = restrictPoint P v'.integer :=
    RingHom.ext fun _ => rfl
  have e2 : (fun i => restrictPoint P v'.integer (1 : v'.integer) * s i) = s :=
    funext fun i => by rw [map_one, one_mul]
  rw [e1, e2] at e
  have e3 : f (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v'.integer) s) = B.pointOf (isAdmissible_chartParams hv U₀ α hα hP hs) x - P x := by
    simp only [f]
    rw [← hGv P s (isAdmissible_chartParams hv U₀ α hα hP hs)]
    simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint, ϖ]
  have e4 : restrictPoint P v'.integer ϖ = P x := rfl
  rw [e3, e4] at e
  linear_combination e

end

section
variable {K κ : Type u} [Field K] [Field κ] {v' : Valuation K ℝ≥0} {n : ℕ}

theorem isPresentedFunction_comp_pullbackHom (γ : Subfield K) (α : Fin n → v'.integer) (ui : v'.integer)
    (U₀ : MvPolynomial (Fin n) v'.integer) (hui : ui * eval α U₀ = 1)
    {G : (MvPolynomial (Option (Fin (n + 1))) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hg : IsPresentedFunction ((groundIn γ v'.integer).map MvPolynomial.C) (residueIdealAway v' (rename Fin.castSucc U₀)) G) :
    IsPresentedFunction (groundPolynomial γ v'.integer 1) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1) (fun π => G (π.comp (TaylorPullback.pullbackHom α ui))) := by
  obtain ⟨b, hb⟩ := hg
  have hJ : ∀ b ∈ residueIdealAway v' (rename Fin.castSucc U₀),
      ((Ideal.Quotient.mk (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1)).comp (TaylorPullback.pullbackHom α ui)) b = 0 := by
    intro b hb
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    revert b
    change residueIdealAway v' (rename Fin.castSucc U₀) ≤ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1).comap (TaylorPullback.pullbackHom α ui)
    refine Ideal.span_le.2 ?_
    rintro x (⟨r, hr, rfl⟩ | rfl)
    · show TaylorPullback.pullbackHom α ui (C r) ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1
      rw [TaylorPullback.pullbackHom, coe_eval₂Hom, eval₂_C]
      exact Ideal.subset_span ⟨r, hr, rfl⟩
    · show TaylorPullback.pullbackHom α ui (X none * rename some (rename Fin.castSucc U₀) - 1) ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1
      rw [map_sub, map_mul, TaylorPullback.pullbackHom_rename, map_one]
      have : TaylorPullback.pullbackHom α ui (X none) = C ui := by simp [TaylorPullback.pullbackHom, TaylorPullback.pullbackVars]
      rw [this, ← map_mul, hui, map_one, sub_self]
      exact Ideal.zero_mem _
  have hT : ∀ (b : MvPolynomial (Option (Fin (n + 1))) v'.integer) (a : MvPolynomial (Fin 1) v'.integer),
      Ideal.Quotient.mk (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1) a =
        ((Ideal.Quotient.mk (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1)).comp (TaylorPullback.pullbackHom α ui)) b →
      IsPresentedFunctionWithResidue (groundPolynomial γ v'.integer 1) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1)
        (fun π : MvPolynomial (Fin 1) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ => (π.comp (TaylorPullback.pullbackHom α ui)) b) a :=
    fun b a ha => IsPresentedFunction.of_sub_mem (IsPresentedFunction.const (TaylorPullback.pullbackHom α ui b)) (Ideal.Quotient.eq.1 ha.symm)
  have hpbC : ∀ r : v'.integer, TaylorPullback.pullbackHom α ui (C r) = C r := fun r => by rw [TaylorPullback.pullbackHom, coe_eval₂Hom, eval₂_C]
  have hmap : ∀ x ∈ (groundIn γ v'.integer).map (MvPolynomial.C : v'.integer →+* MvPolynomial (Option (Fin (n + 1))) v'.integer),
      TaylorPullback.pullbackHom α ui x ∈ groundPolynomial γ v'.integer 1 := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨r, hr, (hpbC r).symm⟩
  let ι := (TaylorPullback.pullbackHom α ui).restrict _ (groundPolynomial γ v'.integer 1) hmap
  have hL : IsGroundLinked (MvPolynomial (Fin 1) v'.integer) (Desingularization.AbsorbingWords.RealHahnSeries κ) (groundPolynomial γ v'.integer 1) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1)
      ((groundIn γ v'.integer).map MvPolynomial.C) (fun π => π.comp (TaylorPullback.pullbackHom α ui))
      ((Ideal.Quotient.mk (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1)).comp (TaylorPullback.pullbackHom α ui)) := fun hOK => by
    refine ⟨?_, ι, ?_, fun c => rfl, fun π _ => ⟨0, zero_lt_one, fun c => ?_⟩⟩
    · have h1 := (IsPresentedFunction.isGround_map_iff (g := groundIn γ v'.integer) (MvPolynomial.C : v'.integer →+* MvPolynomial (Option (Fin (n + 1))) v'.integer)
        (C_injective _ _)).1 hOK
      exact (IsPresentedFunction.isGround_map_iff (g := groundIn γ v'.integer) (MvPolynomial.C : v'.integer →+* MvPolynomial (Fin 1) v'.integer)
        (C_injective _ _)).2 h1
    · rintro ⟨_, r, hr, rfl⟩
      exact ⟨⟨C r, r, hr, rfl⟩, Subtype.ext (hpbC r)⟩
    · show ‖π (TaylorPullback.pullbackHom α ui c) - π (TaylorPullback.pullbackHom α ui c)‖ ≤ 0
      rw [sub_self, norm_zero]
  exact ⟨_, (IsPresentedFunction.presentedFunctionComp (A := MvPolynomial (Fin 1) v'.integer) (F := Desingularization.AbsorbingWords.RealHahnSeries κ) (g := groundPolynomial γ v'.integer 1)
    (I := Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1) _ _ (residueIdealAway v' (rename Fin.castSucc U₀)) (fun π => π.comp (TaylorPullback.pullbackHom α ui)) _ hL hT hJ).2
      G b (TaylorPullback.pullbackHom α ui b) hb rfl⟩

end

end Desingularization.LogResolution.ThickLocalUniformization.TaylorPullback
