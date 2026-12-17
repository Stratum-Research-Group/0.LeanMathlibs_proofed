import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.LetterActionProduct
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.LetterLipschitzBounds
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.EquivariantLipschitzLetters
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.LetterComposition
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [IsUltrametricDist F] [Algebra k F]

def IsInverse {e : ℕ} (ℓ ℓi : ParametrizedPointMap k v F e) : Prop :=
  ∀ P s, IsIsometricPoint v P → (∀ i, ‖s i‖ ≤ 1) → ℓi.act (ℓ.act P s) s = P ∧ ℓ.act (ℓi.act P s) s = P

noncomputable def idLetter (γ : Subfield K) (hγ : IsFFiniteSubfield γ ∧ ∀ c ∈ γ, v c ≤ 1) (e : ℕ) : ParametrizedPointMap k v F e where
  act P _ := P
  gr := γ
  gr_ok := hγ
  lnk _ _ _ _ := ⟨0, zero_lt_one, fun c _ => by simp⟩
  hf _ _ := ⟨1, by simp, fun _ => 1, IsPresentedFunction.congr (IsPresentedFunction.const (C 1)) (fun π _ => by simp), fun P s _ _ => by simp⟩

variable [CompleteSpace F]

noncomputable def compLetter [IsAlgClosed F] {a b n : ℕ} (ℓA : ParametrizedPointMap k v F a) (ℓB : ParametrizedPointMap k v F b) (hA : PreservesGroundClass ℓA)
    (hg : ℓB.gr = ℓA.gr) (σA : Fin a → Fin n) (σB : Fin b → Fin n) : ParametrizedPointMap k v F n where
  act P s := ℓB.act (ℓA.act P (fun i => s (σA i))) (fun i => s (σB i))
  gr := ℓA.gr
  gr_ok := ℓA.gr_ok
  lnk P s hP hs := by
    have hsA : ∀ i, ‖s (σA i)‖ ≤ 1 := fun i => hs _
    have hsB : ∀ i, ‖s (σB i)‖ ≤ 1 := fun i => hs _
    obtain ⟨θA, hA1, hA2⟩ := ℓA.lnk P _ hP hsA
    obtain ⟨θB, hB1, hB2⟩ := ℓB.lnk _ _ (isIsometricPoint_of_sameGraded hP (hA P _ hP hsA)) hsB
    refine ⟨max θB θA, max_lt hB1 hA1, fun c hc => ?_⟩
    have e : ℓB.act (ℓA.act P (fun i => s (σA i))) (fun i => s (σB i)) c - P c =
        (ℓB.act (ℓA.act P (fun i => s (σA i))) (fun i => s (σB i)) c - ℓA.act P (fun i => s (σA i)) c) +
          (ℓA.act P (fun i => s (σA i)) c - P c) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le_max (hB2 c (by rw [hg]; exact hc)) (hA2 c hc))
  hf f hf := exists_act_act_eq_mul_isPresentedFunctionWithResidue ℓA ℓB hA hg σA σB f hf

theorem sameGraded_trans {P Q R : K →ₐ[k] F} (h1 : Desingularization.AbsorbingWords.SameGraded P Q) (h2 : Desingularization.AbsorbingWords.SameGraded Q R) : Desingularization.AbsorbingWords.SameGraded P R := by
  intro f hf
  have hQ : ‖Q f‖ = ‖P f‖ := h1.norm_eq f
  have hQ0 : Q f ≠ 0 := by
    intro h0
    have : ‖P f‖ = 0 := by rw [← hQ, h0, norm_zero]
    have h3 := h1 f hf
    rw [this, h0, zero_sub, norm_neg] at h3
    exact absurd h3 (not_lt.2 (norm_nonneg _))
  have e : R f - P f = (R f - Q f) + (Q f - P f) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (h1 f hf))
  rw [← hQ]; exact h2 f (fun h0 => hQ0 (by rw [h0, map_zero]))

theorem preservesGroundClass_idLetter (γ : Subfield K) (hγ : IsFFiniteSubfield γ ∧ ∀ c ∈ γ, v c ≤ 1) (e : ℕ) :
    PreservesGroundClass (idLetter (k := k) (v := v) (F := F) γ hγ e) :=
  fun P _ _ _ => Desingularization.AbsorbingWords.SameGraded.refl P

theorem preservesGroundClass_compLetter [IsAlgClosed F] {a b n : ℕ} (ℓA : ParametrizedPointMap k v F a) (ℓB : ParametrizedPointMap k v F b)
    (hA : PreservesGroundClass ℓA) (hB : PreservesGroundClass ℓB) (hg : ℓB.gr = ℓA.gr) (σA : Fin a → Fin n) (σB : Fin b → Fin n) :
    PreservesGroundClass (compLetter ℓA ℓB hA hg σA σB) := by
  intro P s hP hs
  have h1 := hA P _ hP fun i => hs (σA i)
  exact sameGraded_trans h1 (hB _ _ (isIsometricPoint_of_sameGraded hP h1) fun i => hs (σB i))

theorem exists_letter_eq_foldr_and_inverse [IsAlgClosed F] (γ : Subfield K) (hγ : IsFFiniteSubfield γ ∧ ∀ c ∈ γ, v c ≤ 1) :
    ∀ (e : ℕ) (ℓ ℓi : Fin e → ParametrizedPointMap k v F 1), (∀ i, (ℓ i).gr = γ ∧ (ℓi i).gr = γ) →
    (∀ i, PreservesGroundClass (ℓ i) ∧ PreservesGroundClass (ℓi i) ∧ IsInverse (ℓ i) (ℓi i)) →
    ∃ Θ Θi : ParametrizedPointMap k v F e, PreservesGroundClass Θ ∧ PreservesGroundClass Θi ∧ IsInverse Θ Θi ∧ Θ.gr = γ ∧ Θi.gr = γ ∧ ∀ P s,
      Θ.act P s = (List.finRange e).foldr (fun i Q => (ℓ i).act Q ![s i]) P ∧
      Θi.act P s = (List.finRange e).foldl (fun Q i => (ℓi i).act Q ![s i]) P := by
  intro e
  induction e with
  | zero =>
    intro ℓ ℓi _ _
    exact ⟨idLetter γ hγ 0, idLetter γ hγ 0, preservesGroundClass_idLetter γ hγ 0, preservesGroundClass_idLetter γ hγ 0, fun P s _ _ => ⟨rfl, rfl⟩, rfl, rfl,
      fun P s => by simp [idLetter]⟩
  | succ e ih =>
    intro ℓ ℓi hgr hl
    obtain ⟨Θ', Θi', h1, h2, h3, hg1, hg2, h4⟩ := ih (fun i => ℓ i.succ) (fun i => ℓi i.succ)
      (fun i => hgr i.succ) (fun i => hl i.succ)
    have hv : ∀ (s : Fin (e+1) → F), (fun _ : Fin 1 => s 0) = ![s 0] := fun s => by
      ext i; fin_cases i; rfl
    refine ⟨compLetter Θ' (ℓ 0) h1 (by rw [(hgr 0).1, hg1]) Fin.succ (fun _ => 0),
      compLetter (ℓi 0) Θi' (hl 0).2.1 (by rw [hg2, (hgr 0).2]) (fun _ => 0) Fin.succ,
      preservesGroundClass_compLetter _ _ h1 (hl 0).1 _ _ _, preservesGroundClass_compLetter _ _ (hl 0).2.1 h2 _ _ _, ?_, hg1, (hgr 0).2, fun P s => ⟨?_, ?_⟩⟩
    · intro P s hP hs
      have hs1 : ∀ i : Fin 1, ‖(fun _ : Fin 1 => s 0) i‖ ≤ 1 := fun _ => hs 0
      have hst : ∀ i, ‖(fun i : Fin e => s i.succ) i‖ ≤ 1 := fun i => hs _
      constructor
      · show Θi'.act ((ℓi 0).act ((ℓ 0).act (Θ'.act P (fun i => s i.succ)) (fun _ => s 0))
          (fun _ => s 0)) (fun i => s i.succ) = P
        have hQ := isIsometricPoint_of_sameGraded hP (h1 P _ hP hst)
        rw [((hl 0).2.2 _ _ hQ hs1).1, (h3 P _ hP hst).1]
      · show (ℓ 0).act (Θ'.act (Θi'.act ((ℓi 0).act P (fun _ => s 0)) (fun i => s i.succ))
          (fun i => s i.succ)) (fun _ => s 0) = P
        have hQ := isIsometricPoint_of_sameGraded hP ((hl 0).2.1 P _ hP hs1)
        rw [(h3 _ _ hQ hst).2, ((hl 0).2.2 P _ hP hs1).2]
    · show (ℓ 0).act (Θ'.act P (fun i => s i.succ)) (fun _ => s 0) = _
      rw [(h4 P _).1, List.finRange_succ, List.foldr_cons, List.foldr_map, hv]
    · show Θi'.act ((ℓi 0).act P (fun _ => s 0)) (fun i => s i.succ) = _
      rw [(h4 _ _).2, List.finRange_succ, List.foldl_cons, List.foldl_map, hv]

theorem act_algEquiv_comp {e : ℕ} (ℓ : ParametrizedPointMap k v F e) (g : F ≃ₐ[k] F)
    (hg : ∀ z, ‖g z‖ = ‖z‖) (P : K →ₐ[k] F) (s : Fin e → F) (hP : IsIsometricPoint v P)
    (hs : ∀ i, ‖s i‖ ≤ 1) :
    ℓ.act ((g : F →ₐ[k] F).comp P) (fun i => g (s i)) = (g : F →ₐ[k] F).comp (ℓ.act P s) := by
  ext f
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨c, -, gf, hgf, hact⟩ := ℓ.hf f hf
  have hP' : IsIsometricPoint v ((g : F →ₐ[k] F).comp P) :=
    isIsometricPoint_of_norm_eq hP fun f => by simp [hg]
  have hs' : ∀ i, ‖g (s i)‖ ≤ 1 := fun i => by rw [hg]; exact hs i
  rw [hact _ _ hP' hs', AlgHom.comp_apply, AlgHom.comp_apply, hact P s hP hs]
  let σ : F →+* F := ((g : F →ₐ[k] F) : F →+* F)
  have hσ : ∀ z, ‖σ z‖ = ‖z‖ := fun z => hg z
  have hpt : Desingularization.HenselianFunctions.evalPoint (restrictPoint ((g : F →ₐ[k] F).comp P) v.integer) (fun i => g (s i)) =
      σ.comp (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) := by
    ext <;> simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint, σ]
  rw [hpt, IsPresentedFunction.comp_isometry hgf σ hσ _ (isAdmissible_evalPoint_restrictPoint hP hs), map_mul]
  rfl

theorem norm_act_sub_act_le {e : ℕ} (ℓ : ParametrizedPointMap k v F e) (θ : ℝ) (P Q : K →ₐ[k] F)
    (s s' : Fin e → F) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hP : IsIsometricPoint v P)
    (hQP : ∀ f, ‖Q f - P f‖ ≤ θ * ‖P f‖) (hs : ∀ i, ‖s i‖ ≤ 1) (hs' : ∀ i, ‖s' i - s i‖ ≤ θ)
    (f : K) : ‖ℓ.act Q s' f - ℓ.act P s f‖ ≤ θ * ‖P f‖ := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨c, -, gf, hgf, hact⟩ := ℓ.hf f hf
  have hQ : IsIsometricPoint v Q := isIsometricPoint_of_norm_eq hP fun f => Desingularization.AbsorbingWords.HahnSeriesApproximation.norm_eq_of_norm_sub_le_mul hθ1 (hQP f)
  have hs'b : ∀ i, ‖s' i‖ ≤ 1 := fun i => by
    have e : s' i = (s' i - s i) + s i := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hs' i).trans hθ1.le) (hs i))
  rw [hact Q s' hQ hs'b, hact P s hP hs]
  have hd : ∀ a, ‖Desingularization.HenselianFunctions.evalPoint (restrictPoint Q v.integer) s' a - Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s a‖ ≤ θ := fun a => by
    simp only [Desingularization.HenselianFunctions.evalPoint, coe_eval₂Hom]
    refine EvalNormBounds.norm_eval₂_sub_eval₂_le (restrictPoint P v.integer) (restrictPoint Q v.integer) (norm_restrictPoint_le_one hP) s s' hs hs'b (fun r => ?_) hs' a
    refine (hQP r).trans ?_
    exact mul_le_of_le_one_right hθ0 (norm_restrictPoint_le_one hP r)
  have hgl := norm_sub_le_of_isPresentedFunctionWithResidue hgf _ _ (isAdmissible_evalPoint_restrictPoint hP hs) (isAdmissible_evalPoint_restrictPoint hQ hs'b) hθ0 hθ1 hd
  have hb := (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hgf _ (isAdmissible_evalPoint_restrictPoint hQ hs'b)).2
  have e : Q f * gf (Desingularization.HenselianFunctions.evalPoint (restrictPoint Q v.integer) s') - P f * gf (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) =
      (Q f - P f) * gf (Desingularization.HenselianFunctions.evalPoint (restrictPoint Q v.integer) s') +
        P f * (gf (Desingularization.HenselianFunctions.evalPoint (restrictPoint Q v.integer) s') - gf (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s)) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans (hQP f)
  · rw [norm_mul, mul_comm θ]; exact mul_le_mul_of_nonneg_left hgl (norm_nonneg _)

end Desingularization.LogResolution.AdditiveWords.LetterComposition

namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.AdditiveWords.LetterComposition
universe u

theorem lettersEquivariantLipschitzComposable : LettersEquivariantLipschitzComposable.{u} := by
  intro k K κ _ _ _ _ _ _ v
  haveI : CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete (Desingularization.AbsorbingWords.hahnSeriesSphericallyComplete κ)
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  refine ⟨fun e ℓ => ⟨fun g hg P s hP hs => act_algEquiv_comp ℓ g hg P s hP hs,
    fun θ P Q s s' h0 h1 hP hQ hs hs' f => norm_act_sub_act_le ℓ θ P Q s s' h0 h1 hP hQ hs hs' f⟩,
    fun γ hγ hv e ℓ ℓi hgr hl => ?_⟩
  obtain ⟨Θ, Θi, a, b, c, d1, d2, d⟩ := exists_letter_eq_foldr_and_inverse γ ⟨hγ, hv⟩ e ℓ ℓi hgr hl
  exact ⟨Θ, Θi, a, b, c, d1, d2, fun P s _ _ => d P s⟩

end Desingularization.LogResolution.AdditiveWords
