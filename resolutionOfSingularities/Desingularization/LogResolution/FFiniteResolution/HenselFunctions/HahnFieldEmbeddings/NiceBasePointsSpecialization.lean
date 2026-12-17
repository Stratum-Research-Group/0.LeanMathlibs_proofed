import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.ClassMap
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.NiceBasePointsOfFiniteFibers
open Set MvPolynomial

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
  Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation

theorem niceBasePoints {k g K κ : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
    [Algebra k K] [IsScalarTower k g K] [Algebra k κ] [IsAlgClosed κ] [Algebra.EssFiniteType g K]
    (ι₀ : g →ₐ[k] κ) (v : AbsoluteValue K ℝ) : NiceBasePoints ι₀ v := fun Q _ hg => by
  obtain ⟨ρ₁, h1, hc⟩ := GradedTrivialAutomorphisms.exists_grTrivialAut_map_eq_C Q hg
  obtain ⟨ρ₂, h2, D, hD, h⟩ := GradedTrivialAutomorphisms.exists_grTrivialAut_coeff_mem_closure_of_map_eq_C ((ρ₁ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q) hc
  exact ⟨ρ₂ * ρ₁, mul_mem h2 h1, D, hD, fun f γ => h f γ⟩

section
variable {k g K κ I : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [IsScalarTower k g K] [Algebra k κ] {ι₀ : g →ₐ[k] κ} {v : AbsoluteValue K ℝ}
  {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K v ι₀) (GradedClassOver K v ι₀) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : ClassMapData S R sh) {ι : Type}

namespace ClassMapData

variable (Rs : Subring κ) (φ : Rs →+* κ)
  (hφk : ∀ a : k, ∃ hm : algebraMap k κ a ∈ Rs, φ ⟨_, hm⟩ = algebraMap k κ a)

include hc in
theorem exists_mapCoeffsComp_wordPointMap_eq {y : PointClassOver K v ι₀} {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (gP : HasResidueMap ι₀ P)
    (hy : pointClass v P hP gP = y)
    (hPR : ∀ f γ, (P f).coeff γ ∈ Rs)
    (hPφ : ∀ f γ (h : (P f).coeff γ ∈ Rs), φ ⟨_, h⟩ = (P f).coeff γ)
    (hPlc : ∀ f : K, f ≠ 0 → ∃ d ∈ Rs, d * (P f).coeff (P f).order = 1)
    (x x' : ι → κ) (hxR : ∀ i, x i ∈ Rs) (hxφ : ∀ i, φ ⟨x i, hxR i⟩ = x' i) :
    ∀ (Λ : List (LetterSetup.Letter ι (M * N))),
    (∀ l ∈ Λ, ∃ e ∈ Rs, e * aeval (x ∘ l.1) (St.reducedDenominator hc y) = 1) →
    (∀ l ∈ Λ, aeval (x' ∘ l.1) (St.reducedDenominator hc y) ≠ 0) →
    ∃ hm : ∀ f, St.wordPointMap Λ x P f ∈ coeffSubring Rs,
      (∀ f : K, f ≠ 0 → ∃ d ∈ Rs, d * (St.wordPointMap Λ x P f).coeff (St.wordPointMap Λ x P f).order = 1) ∧
      mapCoeffsComp Rs φ hφk (St.wordPointMap Λ x P) hm = St.wordPointMap Λ x' P := by
  have hRaeval : ∀ q : MvPolynomial ι ℤ, aeval x q ∈ Rs ∧
      ∀ h : aeval x q ∈ Rs, φ ⟨_, h⟩ = aeval x' q := fun q => by
    let xs : ι → Rs := fun i => ⟨x i, hxR i⟩
    have e1 : (Rs.subtype) (aeval xs q) = aeval x q :=
      (MvPolynomial.comp_aeval_apply (f := xs) (Rs.subtype.toIntAlgHom) q).trans (by rfl)
    have e2 : φ (aeval xs q) = aeval x' q := by
      have := MvPolynomial.comp_aeval_apply (f := xs) (φ.toIntAlgHom) q
      refine this.trans ?_
      have e3 : (fun i => φ.toIntAlgHom (xs i)) = x' := funext fun i => hxφ i
      rw [e3]
    refine ⟨e1 ▸ (aeval xs q).2, fun h => ?_⟩
    rw [← e2]; congr 1; exact Subtype.ext e1.symm
  intro Λ
  induction Λ with
  | nil =>
    intro _ _
    have hm : ∀ f, St.wordPointMap [] x P f ∈ coeffSubring Rs := fun f => mem_coeffSubring.2 (hPR f)
    refine ⟨hm, hPlc, AlgHom.ext fun f => ?_⟩
    rw [mapCoeffsComp_apply]
    exact mapCoeffs_eq_self Rs φ _ fun γ => hPφ f γ _
  | cons l Λ ih =>
    intro hu hu'
    obtain ⟨hm, hlc, hφQ⟩ := ih (fun l' hl' => hu l' (List.mem_cons_of_mem _ hl'))
      (fun l' hl' => hu' l' (List.mem_cons_of_mem _ hl'))
    set Q := St.wordPointMap Λ x P
    set c := constParams (x ∘ l.1) (aeval x l.2)
    have hQ := St.wordPointMap_mem_pointsOver Λ x hP
    have gQ := St.hasResidueMap_wordPointMap Λ x gP
    have hxi : S.xi (pointClass v Q hQ gQ) = S.xi y := by rw [St.index_pointClass_wordPointMap hc Λ x hP gP, hy]
    obtain ⟨e, he, he1⟩ := hu l List.mem_cons_self
    have hu0 : aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at he1; exact zero_ne_one he1
    have ha : LetterSetup.IsAdmissible v St.denominator Q c := St.isAdmissible_constParams hc hQ gQ hxi _ hu0
    have hcR : ∀ i, c i ∈ coeffSubring Rs := fun i => by
      induction i using Fin.lastCases with
      | last =>
        show constParams (x ∘ l.1) (aeval x l.2) (Fin.last _) ∈ coeffSubring Rs
        rw [constParams_last]; exact C_mem_coeffSubring (hRaeval l.2).1
      | cast i =>
        show constParams (x ∘ l.1) (aeval x l.2) (Fin.castSucc i) ∈ coeffSubring Rs
        rw [constParams_castSucc]; exact C_mem_coeffSubring (hxR _)
    have hUR : (evalAt Q c St.denominator)⁻¹ ∈ coeffSubring Rs := by
      refine inv_mem_coeffSubring (evalAt_mem_coeffSubring Rs hm hcR _) ha.evalAt_ne_zero he ?_
      rw [order_eq_zero_of_norm_eq_one ha.norm_U, ← St.aeval_reducedDenominator_eq_coeff_evalAt hc y hQ gQ hxi _ _]
      exact he1
    have hW := St.pointMove_eq_pointOf ha
    have hmem : ∀ f, St.wordPointMap (l :: Λ) x P f ∈ coeffSubring Rs := fun f => by
      rw [wordPointMap_cons, hW]; exact St.B.pointOf_mem_coeffSubring Rs ha hm hcR hUR hlc f
    refine ⟨hmem, fun f hf => ?_, ?_⟩
    · rw [wordPointMap_cons, hW]; exact St.B.exists_mul_leadingCoeff_pointOf_eq_one Rs ha hlc f hf
    · have hQ' := St.wordPointMap_mem_pointsOver Λ x' hP
      have gQ' := St.hasResidueMap_wordPointMap Λ x' gP
      have hxi' : S.xi (pointClass v _ hQ' gQ') = S.xi y := by rw [St.index_pointClass_wordPointMap hc Λ x' hP gP, hy]
      have ha' : LetterSetup.IsAdmissible v St.denominator (St.wordPointMap Λ x' P) (constParams (x' ∘ l.1) (aeval x' l.2)) :=
        St.isAdmissible_constParams hc hQ' gQ' hxi' _ (hu' l List.mem_cons_self)
      have e1 := St.B.mapCoeffsComp_pointOf Rs φ hφk ha hm hcR hUR hlc
      have e2 : mapCoeffsComp Rs φ hφk (St.wordPointMap (l :: Λ) x P) hmem = mapCoeffsComp Rs φ hφk (St.B.pointOf ha)
          (St.B.pointOf_mem_coeffSubring Rs ha hm hcR hUR hlc) := by
        congr 1
      rw [e2, e1, wordPointMap_cons, St.pointMove_eq_pointOf ha']
      refine St.B.pointOf_congr hφQ ?_ _ _
      funext i
      induction i using Fin.lastCases with
      | last =>
        simp only [c, constParams_last]
        rw [mapCoeffs_C Rs φ (hRaeval l.2).1, (hRaeval l.2).2]
      | cast i =>
        simp only [c, constParams_castSucc]
        exact (mapCoeffs_C Rs φ (hxR (l.1 i))).trans (congrArg Desingularization.AbsorbingWords.RealHahnSeries.C (hxφ _))

omit Rs φ hφk

theorem wordClassMap_smul_of_toAut_eq_one (Λ : List (LetterSetup.Letter ι (M * N))) (x : ι → κ) (y : PointClassOver K v ι₀)
    (hu : ∀ l ∈ Λ, aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0) (ρ : isometriesFixingResidue k κ ι₀.fieldRange) (hρ : S.res ρ = 1) :
    St.wordClassMap hc Λ x (ρ • y) = ρ • St.wordClassMap hc Λ x y := by
  have := St.wordClassMap_smul hc Λ x y hu ρ
  rw [hρ] at this
  exact this

set_option synthInstance.maxHeartbeats 80000 in
theorem wordClassMap_eq_of_specialization [IsAlgClosed κ] (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite univ) (hN : NiceBasePoints ι₀ v)
    [Finite ι] (y : PointClassOver K v ι₀) (Λ₁ Λ₂ : List (LetterSetup.Letter ι (M * N)))
    (x x' : ι → κ) (hsp : ∀ f : MvPolynomial ι (S.L (S.xi y)), aeval x f = 0 → aeval x' f = 0)
    (hu : ∀ l ∈ Λ₁ ++ Λ₂, aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0)
    (hu' : ∀ l ∈ Λ₁ ++ Λ₂, aeval (x' ∘ l.1) (St.reducedDenominator hc y) ≠ 0)
    (heq : St.wordClassMap hc Λ₁ x y = St.wordClassMap hc Λ₂ x y) :
    St.wordClassMap hc Λ₁ x' y = St.wordClassMap hc Λ₂ x' y := by
  classical
  set L := S.L (S.xi y)
  obtain ⟨ρ, P, hP, gP, D, hρ, hD, hρy, hcoef⟩ := exists_conj_pointClass_coeff_mem_closureField hN y L
  have hρS : ρ ∈ S.Gp := (hc.2.2.1 ρ).2 hρ
  have hres1 : S.res ρ = 1 := S.Gp_res ρ hρS
  have hxi1 : S.xi (pointClass v P hP gP) = S.xi y := by
    rw [← hρy, S.xi_smul, S.Gp_xi ρ hρS]
  have hu1 : ∀ l ∈ Λ₁ ++ Λ₂, aeval (x ∘ l.1) (St.reducedDenominator hc (pointClass v P hP gP)) ≠ 0 := fun l hl => by
    rw [St.aeval_reducedDenominator_eq_of_index_eq hc hxi1]; exact hu l hl
  have hu1' : ∀ l ∈ Λ₁ ++ Λ₂, aeval (x' ∘ l.1) (St.reducedDenominator hc (pointClass v P hP gP)) ≠ 0 := fun l hl => by
    rw [St.aeval_reducedDenominator_eq_of_index_eq hc hxi1]; exact hu' l hl
  have sub₁ : ∀ l ∈ Λ₁, l ∈ Λ₁ ++ Λ₂ := fun l hl => List.mem_append_left _ hl
  have sub₂ : ∀ l ∈ Λ₂, l ∈ Λ₁ ++ Λ₂ := fun l hl => List.mem_append_right _ hl
  suffices H1 : St.wordClassMap hc Λ₁ x' (pointClass v P hP gP) = St.wordClassMap hc Λ₂ x' (pointClass v P hP gP) by
    rw [← hρy, St.wordClassMap_smul_of_toAut_eq_one hc Λ₁ x' y (fun l hl => hu' l (sub₁ l hl)) ρ hres1,
      St.wordClassMap_smul_of_toAut_eq_one hc Λ₂ x' y (fun l hl => hu' l (sub₂ l hl)) ρ hres1] at H1
    exact smul_left_cancel ρ H1
  have heq1 : St.wordClassMap hc Λ₁ x (pointClass v P hP gP) = St.wordClassMap hc Λ₂ x (pointClass v P hP gP) := by
    rw [← hρy, St.wordClassMap_smul_of_toAut_eq_one hc Λ₁ x y (fun l hl => hu l (sub₁ l hl)) ρ hres1,
      St.wordClassMap_smul_of_toAut_eq_one hc Λ₂ x y (fun l hl => hu l (sub₂ l hl)) ρ hres1, heq]
  set κ₀ := Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField L D
  have hinf₀ : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).IsRkFinite univ := not_isRkFinite_closureField (S.L_fin _) hinf hD
  obtain ⟨τ, hτ⟩ := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.exists_algEquiv_specializes_over_intermediateField κ₀ hinf₀ x x' hsp
  let τk : κ ≃ₐ[ι₀.fieldRange] κ := τ.restrictScalars ι₀.fieldRange
  have hfix : ∀ c ∈ S.L (S.xi (pointClass v P hP gP)), τk c = c := fun c hc' => by
    rw [hxi1] at hc'
    exact τ.commutes ⟨c, hc'⟩
  obtain ⟨σ, hgy, hgres⟩ := S.lift (pointClass v P hP gP) τk hfix
  have hτx : ∀ Λ : List (LetterSetup.Letter ι (M * N)), (∀ l ∈ Λ, l ∈ Λ₁ ++ Λ₂) →
      St.wordClassMap hc Λ (fun i => τ (x i)) (pointClass v P hP gP) = σ • St.wordClassMap hc Λ x (pointClass v P hP gP) :=
    fun Λ hΛ => by
    have := St.wordClassMap_smul hc Λ x (pointClass v P hP gP) (fun l hl => hu1 l (hΛ l hl)) σ
    rw [hgy, hgres] at this
    exact this
  have heqτ : St.wordClassMap hc Λ₁ (fun i => τ (x i)) (pointClass v P hP gP) =
      St.wordClassMap hc Λ₂ (fun i => τ (x i)) (pointClass v P hP gP) := by
    rw [hτx Λ₁ sub₁, hτx Λ₂ sub₂, heq1]
  let Gl : LetterSetup.Letter ι (M * N) → MvPolynomial ι κ₀ := fun l =>
    rename l.1 (MvPolynomial.map (algebraMap L κ₀) (St.reducedDenominator hc y))
  have hGl : ∀ (z : ι → κ) (l : LetterSetup.Letter ι (M * N)),
      aeval z (Gl l) = aeval (z ∘ l.1) (St.reducedDenominator hc y) := fun z l => by
    simp only [Gl, aeval_rename, aeval_map_algebraMap]
  have hτa : ∀ l : LetterSetup.Letter ι (M * N),
      aeval ((fun i => τ (x i)) ∘ l.1) (St.reducedDenominator hc y) = τ (aeval (x ∘ l.1) (St.reducedDenominator hc y)) :=
    fun l => (MvPolynomial.comp_aeval_apply (f := x ∘ l.1) τ.toAlgHom (St.reducedDenominator hc y)).symm
  let G : Set (MvPolynomial ι κ₀) := {q | ∃ l ∈ Λ₁ ++ Λ₂, q = Gl l}
  have hG : ∀ q ∈ G, aeval (fun i => τ (x i)) q ≠ 0 ∧ aeval x' q ≠ 0 := by
    rintro _ ⟨l, hl, rfl⟩
    rw [hGl, hGl, hτa]
    exact ⟨(map_ne_zero _).2 (hu l hl), hu' l hl⟩
  obtain ⟨Rs, φ, hφc, hφz, hφG⟩ := exists_subring_ringHom_of_specialization (fun i => τ (x i)) x' hτ G hG
  have hφk : ∀ a : k, ∃ hm : algebraMap k κ a ∈ Rs, φ ⟨_, hm⟩ = algebraMap k κ a := fun a => by
    obtain ⟨h1, h2⟩ := hφc (algebraMap L κ₀ (algebraMap ι₀.fieldRange L (algebraMap k ι₀.fieldRange a)))
    have e : algebraMap κ₀ κ (algebraMap L κ₀ (algebraMap ι₀.fieldRange L (algebraMap k ι₀.fieldRange a))) =
        algebraMap k κ a := rfl
    refine ⟨e ▸ h1, ?_⟩
    have : (⟨algebraMap k κ a, e ▸ h1⟩ : Rs) = ⟨_, h1⟩ := Subtype.ext e.symm
    rw [this, h2, e]
  have hPR : ∀ f γ, (P f).coeff γ ∈ Rs := fun f γ => by
    obtain ⟨c, hc'⟩ := hcoef f γ
    rw [← hc']; exact (hφc c).1
  have hPφ : ∀ f γ (h : (P f).coeff γ ∈ Rs), φ ⟨_, h⟩ = (P f).coeff γ := fun f γ h => by
    obtain ⟨c, hc'⟩ := hcoef f γ
    obtain ⟨h', e⟩ := hφc c
    have : (⟨(P f).coeff γ, h⟩ : Rs) = ⟨algebraMap κ₀ κ c, h'⟩ := Subtype.ext hc'.symm
    rw [this, e, hc']
  have hPlc : ∀ f : K, f ≠ 0 → ∃ d ∈ Rs, d * (P f).coeff (P f).order = 1 := fun f hf => by
    obtain ⟨c, hc'⟩ := hcoef f (P f).order
    have hP0 : P f ≠ 0 := by rw [← norm_ne_zero_iff, hP f]; simpa using hf
    have hc0 : c ≠ 0 := by
      rintro rfl; rw [map_zero] at hc'; exact Desingularization.AbsorbingWords.RealHahnSeries.coeff_order_ne_zero hP0 hc'.symm
    refine ⟨algebraMap κ₀ κ c⁻¹, (hφc c⁻¹).1, ?_⟩
    rw [← hc', ← map_mul, inv_mul_cancel₀ hc0, map_one]
  have hxR : ∀ i, τ (x i) ∈ Rs := fun i => (hφz i).1
  have hxφ : ∀ i, φ ⟨τ (x i), hxR i⟩ = x' i := fun i => (hφz i).2
  have hue : ∀ Λ : List (LetterSetup.Letter ι (M * N)), (∀ l ∈ Λ, l ∈ Λ₁ ++ Λ₂) →
      ∀ l ∈ Λ, ∃ e ∈ Rs, e * aeval ((fun i => τ (x i)) ∘ l.1) (St.reducedDenominator hc (pointClass v P hP gP)) = 1 :=
    fun Λ hΛ l hl => by
      obtain ⟨e, he, he1⟩ := hφG (Gl l) ⟨l, hΛ l hl, rfl⟩
      refine ⟨e, he, ?_⟩
      rw [St.aeval_reducedDenominator_eq_of_index_eq hc hxi1, ← hGl]; exact he1
  obtain ⟨hm₁, -, hφ₁⟩ := St.exists_mapCoeffsComp_wordPointMap_eq hc Rs φ hφk hP gP rfl hPR hPφ hPlc _ x' hxR hxφ Λ₁
    (hue Λ₁ sub₁) (fun l hl => hu1' l (sub₁ l hl))
  obtain ⟨hm₂, -, hφ₂⟩ := St.exists_mapCoeffsComp_wordPointMap_eq hc Rs φ hφk hP gP rfl hPR hPφ hPlc _ x' hxR hxφ Λ₂
    (hue Λ₂ sub₂) (fun l hl => hu1' l (sub₂ l hl))
  have huτ : ∀ l ∈ Λ₁ ++ Λ₂, aeval ((fun i => τ (x i)) ∘ l.1) (St.reducedDenominator hc (pointClass v P hP gP)) ≠ 0 :=
    fun l hl => by
      rw [St.aeval_reducedDenominator_eq_of_index_eq hc hxi1, hτa]; exact (map_ne_zero _).2 (hu l hl)
  rw [St.wordClassMap_eq_pointClass_wordPointMap hc Λ₁ _ (fun l hl => huτ l (sub₁ l hl)) hP gP rfl,
    St.wordClassMap_eq_pointClass_wordPointMap hc Λ₂ _ (fun l hl => huτ l (sub₂ l hl)) hP gP rfl] at heqτ
  rw [St.wordClassMap_eq_pointClass_wordPointMap hc Λ₁ _ (fun l hl => hu1' l (sub₁ l hl)) hP gP rfl,
    St.wordClassMap_eq_pointClass_wordPointMap hc Λ₂ _ (fun l hl => hu1' l (sub₂ l hl)) hP gP rfl]
  have hnear : Desingularization.AbsorbingWords.IsNear (St.wordPointMap Λ₁ (fun i => τ (x i)) P) (St.wordPointMap Λ₂ (fun i => τ (x i)) P) :=
    Desingularization.AbsorbingWords.embeddingClass_eq_iff.1 (congrArg (fun z : PointClassOver K v ι₀ => z.1.1) heqτ)
  have hn' := LetterSetup.WordSetup.isNear_mapCoeffsComp Rs φ hφk (St.wordPointMap_mem_pointsOver Λ₁ _ hP) (St.wordPointMap_mem_pointsOver Λ₂ _ hP) hm₁ hm₂ hnear
    (by rw [hφ₁]; exact St.wordPointMap_mem_pointsOver Λ₁ x' hP)
  rw [hφ₁, hφ₂] at hn'
  exact Subtype.ext (Subtype.ext (Desingularization.AbsorbingWords.embeddingClass_eq_iff.2 hn'))

end ClassMapData

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
