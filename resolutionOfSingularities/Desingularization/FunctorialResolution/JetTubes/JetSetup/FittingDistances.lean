import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoactionProperties
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

theorem _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.norm_pow {κ : Type u} [Field κ] (x : HahnRing κ) (n : ℕ) : hahnNorm (x ^ n) = hahnNorm x ^ n := by
  unfold hahnNorm
  by_cases hx : x = 0
  · subst hx
    cases n with
    | zero => simp
    | succ n => simp
  · have hxn : x ^ n ≠ 0 := pow_ne_zero n hx
    rw [if_neg hxn, if_neg hx, HahnSeries.order_pow, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

theorem exists_norm_eq_distance {κ : Type u} [Field κ] (y y' : (Fin S.jetData.rank ⊕ Fin S.dim) → HahnRing κ) (σ σ' : powerSubalgebra k Q.baseIdeal q → HahnRing κ)
    (hpos : 0 < S.jetDistance y y' σ σ') : ∃ lam : HahnRing κ, hahnNorm lam = S.jetDistance y y' σ σ' := by
  unfold jetDistance at hpos ⊢
  split_ifs at hpos ⊢ with h
  · have hne : Nonempty (Fin S.jetData.rank ⊕ Fin S.dim) := by
      by_contra hem
      rw [not_nonempty_iff] at hem
      rw [Real.iSup_of_isEmpty] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => hahnNorm (y i - y' i))
    exact ⟨y i - y' i, hi⟩
  · refine ⟨1, ?_⟩
    unfold hahnNorm
    rw [if_neg one_ne_zero, HahnSeries.order_one]
    simp

private theorem hahnNorm_nonneg_aux {κ : Type u} [Field κ] (x : HahnRing κ) : 0 ≤ hahnNorm x := by
  unfold hahnNorm
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

private theorem jetDistance_nonneg_aux {κ : Type u} [Field κ] (y y' : (Fin S.jetData.rank ⊕ Fin S.dim) → HahnRing κ)
    (σ σ' : powerSubalgebra k Q.baseIdeal q → HahnRing κ) : 0 ≤ S.jetDistance y y' σ σ' := by
  unfold jetDistance
  split_ifs
  · exact Real.iSup_nonneg fun i => hahnNorm_nonneg_aux _
  · exact zero_le_one

private theorem exists_hahnNorm_eq_aux {κ : Type u} [Field κ] {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) :
    ∃ lam : HahnRing κ, hahnNorm lam = r := by
  have hx : 0 ≤ -Real.log r := by
    have := Real.log_nonpos h0.le h1
    linarith
  have hne : (HahnSeries.single (Real.toNNReal (-Real.log r)) (1 : κ) : HahnRing κ) ≠ 0 :=
    HahnSeries.single_ne_zero one_ne_zero
  refine ⟨(HahnSeries.single (Real.toNNReal (-Real.log r)) (1 : κ) : HahnRing κ), ?_⟩
  unfold hahnNorm
  rw [if_neg hne, HahnSeries.order_single one_ne_zero, Real.coe_toNNReal _ hx, neg_neg, Real.exp_log h0]

theorem max_fittingDistance_le (hL : S.NearbyFormalPointsTransport) {κ : Type u} [Field κ] [Algebra k κ] (hκ : IsAlgClosed κ)
    (ξ₁ ξ₂ : S.ParameterRing →ₐ[k] HahnRing κ) (g₀ : GL (Fin S.jetData.rank) (HahnRing κ)) (u v : (HahnRing κ)ˣ) (t₁ : Fin S.L → HahnRing κ)
    (tx : Fin S.jetData.rank → HahnRing κ) (h0 : 0 < hahnNorm (S.tValue ξ₁)) (h1 : hahnNorm (S.tValue ξ₁) < 1)
    (hT : S.tValue ξ₂ = u * S.tValue ξ₁)
    (hc : S.constantValues ξ₂ = (representationEval S.ρ g₀ u v).mulVec (S.constantValues ξ₁) + ((u : HahnRing κ) * S.tValue ξ₁) ^ S.M • t₁)
    (hx : S.xValues ξ₂ = Matrix.vecMul (S.xValues ξ₁) ((g₀⁻¹ : GL (Fin S.jetData.rank) (HahnRing κ)) : Matrix _ _ (HahnRing κ)) +
      ((u : HahnRing κ) * S.tValue ξ₁) ^ S.M • tx)
    (P₀ : Q.FibrePoint (HahnRing κ)) (hP₀T : P₀.HasParameter (S.tValue ξ₁))
    (hP₀k : ∀ c : k, P₀.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c)
    (hP₀d : S.jetDistance (S.arcCoordinates ξ₁) (S.formalPointCoordinates P₀) (S.arcSectionValues ξ₁) (S.formalPointSectionValues P₀) ≤ hahnNorm (S.tValue ξ₁) ^ (S.innerBound - S.fittingExponent)) :
    max (S.formalFiberDistance ξ₂) (hahnNorm (S.tValue ξ₁) ^ S.M) ≤ max (S.formalFiberDistance ξ₁) (hahnNorm (S.tValue ξ₁) ^ S.M) := by
  classical
  let Z : (S.ParameterRing →ₐ[k] HahnRing κ) → Set ℝ := fun ξ =>
    (fun P => S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ)
      (S.formalPointSectionValues P)) ''
      {P : Q.FibrePoint (HahnRing κ) | P.HasParameter (S.tValue ξ) ∧
        ∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c}
  have hZ : ∀ ξ, S.formalFiberDistance ξ = sInf (Z ξ) := fun ξ => rfl
  have hbdd : ∀ ξ, BddBelow (Z ξ) := fun ξ => ⟨0, by
    rintro _ ⟨P, _, rfl⟩
    exact jetDistance_nonneg_aux S _ _ _ _⟩
  have hP₀mem : S.jetDistance (S.arcCoordinates ξ₁) (S.formalPointCoordinates P₀) (S.arcSectionValues ξ₁)
      (S.formalPointSectionValues P₀) ∈ Z ξ₁ := ⟨P₀, ⟨hP₀T, hP₀k⟩, rfl⟩
  have hd₁T : S.formalFiberDistance ξ₁ ≤ hahnNorm (S.tValue ξ₁) ^ (S.innerBound - S.fittingExponent) := by
    rw [hZ]
    exact (csInf_le (hbdd ξ₁) hP₀mem).trans hP₀d
  have hMT : hahnNorm (S.tValue ξ₁) ^ S.M ≤ hahnNorm (S.tValue ξ₁) ^ (S.innerBound - S.fittingExponent) :=
    pow_le_pow_of_le_one h0.le h1.le ((Nat.sub_le _ _).trans S.innerBound_le)
  have hT1 : hahnNorm (S.tValue ξ₁) ^ (S.innerBound - S.fittingExponent) ≤ 1 := pow_le_one₀ h0.le h1.le
  have htM0 : 0 < hahnNorm (S.tValue ξ₁) ^ S.M := pow_pos h0 _
  refine max_le ?_ (le_max_right _ _)
  have hRT : max (S.formalFiberDistance ξ₁) (hahnNorm (S.tValue ξ₁) ^ S.M) ≤
      hahnNorm (S.tValue ξ₁) ^ (S.innerBound - S.fittingExponent) := max_le hd₁T hMT
  refine le_of_forall_gt_imp_ge_of_dense fun s hs => ?_
  have hRs' : max (S.formalFiberDistance ξ₁) (hahnNorm (S.tValue ξ₁) ^ S.M) ≤
      min s (hahnNorm (S.tValue ξ₁) ^ (S.innerBound - S.fittingExponent)) := le_min hs.le hRT
  obtain ⟨P, hP, hPd⟩ : ∃ P : Q.FibrePoint (HahnRing κ), (P.HasParameter (S.tValue ξ₁) ∧
      ∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) ∧
      S.jetDistance (S.arcCoordinates ξ₁) (S.formalPointCoordinates P) (S.arcSectionValues ξ₁)
        (S.formalPointSectionValues P) ≤ min s (hahnNorm (S.tValue ξ₁) ^ (S.innerBound - S.fittingExponent)) := by
    by_cases hlt : S.formalFiberDistance ξ₁ < min s (hahnNorm (S.tValue ξ₁) ^ (S.innerBound - S.fittingExponent))
    · rw [hZ] at hlt
      obtain ⟨_, ⟨P, hP, rfl⟩, hlt'⟩ := exists_lt_of_csInf_lt ⟨_, hP₀mem⟩ hlt
      exact ⟨P, hP, hlt'.le⟩
    · refine ⟨P₀, ⟨hP₀T, hP₀k⟩, ?_⟩
      rcases min_choice s (hahnNorm (S.tValue ξ₁) ^ (S.innerBound - S.fittingExponent)) with h | h
      · exfalso
        apply hlt
        rw [h]
        exact lt_of_le_of_lt (le_max_left _ _) hs
      · rw [h]
        exact hP₀d
  obtain ⟨lam, hlam⟩ := exists_hahnNorm_eq_aux (κ := κ) (lt_of_lt_of_le htM0 ((le_max_right _ _).trans hRs'))
    ((min_le_right _ _).trans hT1)
  obtain ⟨P', hP'T, hP'k, hP'd, -⟩ := hL κ hκ ξ₁ ξ₂ g₀ u v t₁ tx h0 h1 hT hc hx P lam hP.1 hP.2
    (by rw [hlam]; exact (le_max_right _ _).trans hRs') (by rw [hlam]; exact min_le_right _ _)
    (by rw [hlam]; exact hPd)
  calc S.formalFiberDistance ξ₂ ≤ S.jetDistance (S.arcCoordinates ξ₂) (S.formalPointCoordinates P')
        (S.arcSectionValues ξ₂) (S.formalPointSectionValues P') := by
        rw [hZ]
        exact csInf_le (hbdd ξ₂) ⟨P', ⟨hP'T, hP'k⟩, rfl⟩
    _ ≤ hahnNorm lam := hP'd
    _ = min s (hahnNorm (S.tValue ξ₁) ^ (S.innerBound - S.fittingExponent)) := hlam
    _ ≤ s := min_le_left _ _

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
