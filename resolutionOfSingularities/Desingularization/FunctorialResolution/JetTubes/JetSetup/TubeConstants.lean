import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeNormBound
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra

variable {κ : Type u} [Field κ] [Algebra k κ]

lemma exists_norm_eq_max_distance_pow (y y' : (Fin S.jetData.rank ⊕ Fin S.dim) → HahnRing κ) (σ σ' : powerSubalgebra k Q.baseIdeal q → HahnRing κ) (t : HahnRing κ) (n : ℕ)
    (hd : S.jetDistance y y' σ σ' < 1) : ∃ lam : HahnRing κ, hahnNorm lam = max (S.jetDistance y y' σ σ') (hahnNorm t ^ n) := by
  have hcond : (∀ i, residue (y i) = residue (y' i)) ∧ ∀ c, residue (σ c) = residue (σ' c) := by
    by_contra hne
    unfold JetSetup.jetDistance at hd
    rw [if_neg hne] at hd
    exact lt_irrefl _ hd
  have hD : S.jetDistance y y' σ σ' = ⨆ i, hahnNorm (y i - y' i) := by
    unfold JetSetup.jetDistance
    rw [if_pos hcond]
  have h0 : ∃ l : HahnRing κ, hahnNorm l = S.jetDistance y y' σ σ' := by
    rw [hD]
    rcases isEmpty_or_nonempty (Fin S.jetData.rank ⊕ Fin S.dim) with he | hne
    · exact ⟨0, by rw [HahnNorm.hahnNorm_zero, Real.iSup_of_isEmpty]⟩
    · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => hahnNorm (y i - y' i))
      exact ⟨y i - y' i, hi⟩
  obtain ⟨l, hl⟩ := h0
  have htn : ∀ n : ℕ, hahnNorm (t ^ n) = hahnNorm t ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, HahnNorm.hahnNorm_one]
    | succ n ih => rw [pow_succ, HahnNorm.hahnNorm_mul, ih, pow_succ]
  rcases le_total (S.jetDistance y y' σ σ') (hahnNorm t ^ n) with h | h
  · exact ⟨t ^ n, by rw [max_eq_right h, htn]⟩
  · exact ⟨l, by rw [max_eq_left h, hl]⟩

lemma exists_chart_with_unit_product (P : Q.FibrePoint (HahnRing κ)) : ∃ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
    IsUnit (P.eval (Q.generator h₁ * Q.generator h₂)) := by
  obtain ⟨n, n', m₁, m₂, h₁, h₂, hu⟩ := P.eval_spec
  exact ⟨n, n', m₁, m₂, h₁, h₂, by rwa [map_mul]⟩

lemma tube_constants_ordered : S.fittingExponent < S.innerBound - S.fittingExponent ∧ S.innerBound - S.fittingExponent ≤ S.M ∧ S.fittingExponent < S.M := by
  obtain ⟨h1, h2, h3⟩ := S.consts
  have h4 := S.innerBound_le
  exact ⟨by omega, by omega, by omega⟩

theorem eq_of_equal_tube_coordinates (T6 : S.TubeCover) (hL : S.NearbyFormalPointsTransport) (hκ : IsAlgClosed κ) (ξ₁ ξ₂ : S.ParameterRing →ₐ[k] HahnRing κ)
    (ht0 : S.tValue ξ₁ ≠ 0) (ht1 : hahnNorm (S.tValue ξ₁) < 1) (ht0' : S.tValue ξ₂ ≠ 0) (ht1' : hahnNorm (S.tValue ξ₂) < 1)
    (hT : S.tValue ξ₂ = S.tValue ξ₁) (hc : S.constantValues ξ₂ = S.constantValues ξ₁) (hx : S.xValues ξ₂ = S.xValues ξ₁)
    {i₁ j₁ : Fin S.jetData.rank} {a₁ b₁ : ℕ} (hi₁ : S.jetData.degree i₁ = (a₁ + 1, 0)) (hj₁ : S.jetData.degree j₁ = (0, b₁ + 1))
    (h₁₁ : S.jetElements i₁ ∈ Q.piece (a₁ + 1, 0)) (h₂₁ : S.jetElements j₁ ∈ Q.piece (0, b₁ + 1)) (hxu₁ : IsUnit (S.uValues ξ₁ i₁ * S.uValues ξ₁ j₁))
    (hI₁ : supNorm (S.tubePoint T6 hi₁ hj₁ h₁₁ h₂₁ ξ₁ ht0 ht1 hxu₁) ((T6.chart i₁ j₁ a₁ b₁ hi₁ hj₁ h₁₁ h₂₁).embeddingData.vanishingIdeal S.innerBound) ≤
      hahnNorm (S.tValue ξ₁) ^ S.innerBound)
    {i₂ j₂ : Fin S.jetData.rank} {a₂ b₂ : ℕ} (hi₂ : S.jetData.degree i₂ = (a₂ + 1, 0)) (hj₂ : S.jetData.degree j₂ = (0, b₂ + 1))
    (h₁₂ : S.jetElements i₂ ∈ Q.piece (a₂ + 1, 0)) (h₂₂ : S.jetElements j₂ ∈ Q.piece (0, b₂ + 1)) (hxu₂ : IsUnit (S.uValues ξ₂ i₂ * S.uValues ξ₂ j₂))
    (hI₂ : supNorm (S.tubePoint T6 hi₂ hj₂ h₁₂ h₂₂ ξ₂ ht0' ht1' hxu₂) ((T6.chart i₂ j₂ a₂ b₂ hi₂ hj₂ h₁₂ h₂₂).embeddingData.vanishingIdeal S.innerBound) ≤
      hahnNorm (S.tValue ξ₂) ^ S.innerBound) :
    supNorm (S.tubePoint T6 hi₂ hj₂ h₁₂ h₂₂ ξ₂ ht0' ht1' hxu₂) ((T6.chart i₂ j₂ a₂ b₂ hi₂ hj₂ h₁₂ h₂₂).embeddingData.jacobianIdeal S.tubeLevel) =
        supNorm (S.tubePoint T6 hi₁ hj₁ h₁₁ h₂₁ ξ₁ ht0 ht1 hxu₁) ((T6.chart i₁ j₁ a₁ b₁ hi₁ hj₁ h₁₁ h₂₁).embeddingData.jacobianIdeal S.tubeLevel) ∧
      max (S.formalFiberDistance ξ₂) (hahnNorm (S.tValue ξ₂) ^ S.M) ≤ max (S.formalFiberDistance ξ₁) (hahnNorm (S.tValue ξ₁) ^ S.M) := by
  obtain ⟨hJ₁, hfit₁, -, P₀, hP₀t, hP₀c, hP₀d, hP₀max⟩ :=
    S.tube_norm_bound T6 hκ ξ₁ ht0 ht1 hi₁ hj₁ h₁₁ h₂₁ hxu₁ hI₁
  obtain ⟨hJ₂, hfit₂, -, -⟩ := S.tube_norm_bound T6 hκ ξ₂ ht0' ht1' hi₂ hj₂ h₁₂ h₂₂ hxu₂ hI₂
  have hcon := S.tube_constants_ordered
  have hpos : 0 < hahnNorm (S.tValue ξ₁) := by
    rcases (HahnNorm.hahnNorm_nonneg (S.tValue ξ₁)).lt_or_eq with h | h
    · exact h
    · exact absurd (HahnNorm.hahnNorm_eq_zero_iff.mp h.symm) ht0
  have hlt : ∀ {a b : ℕ}, a < b → hahnNorm (S.tValue ξ₁) ^ b < hahnNorm (S.tValue ξ₁) ^ a :=
    fun h => pow_lt_pow_right_of_lt_one₀ hpos ht1 h
  have hle : ∀ {a b : ℕ}, a ≤ b → hahnNorm (S.tValue ξ₁) ^ b ≤ hahnNorm (S.tValue ξ₁) ^ a :=
    fun h => pow_le_pow_of_le_one hpos.le ht1.le h
  have hτ0 : 0 ≤ hahnNorm (S.tValue ξ₁) ^ S.M := pow_nonneg hpos.le _
  have hd1 : S.jetDistance (S.arcCoordinates ξ₁) (S.formalPointCoordinates P₀) (S.arcSectionValues ξ₁)
      (S.formalPointSectionValues P₀) < 1 :=
    hP₀d.trans_lt (pow_lt_one₀ hpos.le ht1 (by omega))
  obtain ⟨lam, hlam⟩ := S.exists_norm_eq_max_distance_pow (S.arcCoordinates ξ₁) (S.formalPointCoordinates P₀)
    (S.arcSectionValues ξ₁) (S.formalPointSectionValues P₀) (S.tValue ξ₁) S.M hd1
  have hlam_le : hahnNorm lam ≤ hahnNorm (S.tValue ξ₁) ^ (S.innerBound - S.fittingExponent) := by
    rw [hlam]; exact max_le hP₀d (hle hcon.2.1)
  have hR : representationEval S.ρ (1 : GL (Fin S.jetData.rank) (HahnRing κ)) 1 1 = 1 := by
    obtain ⟨-, -, hRep, -⟩ := S.quotient
    rw [(hRep (HahnRing κ)).2.1 1, Units.val_one, one_smul]
  obtain ⟨P', hP't, hP'c, hP'd, hfitT⟩ := hL κ hκ ξ₁ ξ₂ 1 1 1 0 0 hpos ht1
    (by rw [hT, Units.val_one, one_mul])
    (by rw [hc, hR, Matrix.one_mulVec, smul_zero, add_zero])
    (by rw [hx, inv_one, Units.val_one, Matrix.vecMul_one, smul_zero, add_zero])
    P₀ lam hP₀t hP₀c (by rw [hlam]; exact le_max_right _ _) hlam_le (by rw [hlam]; exact le_max_left _ _)
  have hnn : ∀ P : Q.FibrePoint (HahnRing κ), 0 ≤ S.jetDistance (S.arcCoordinates ξ₂)
      (S.formalPointCoordinates P) (S.arcSectionValues ξ₂) (S.formalPointSectionValues P) := by
    intro P
    unfold JetSetup.jetDistance
    split_ifs
    · exact Real.iSup_nonneg fun _ => HahnNorm.hahnNorm_nonneg _
    · exact zero_le_one
  have hF₂ : S.formalFiberDistance ξ₂ ≤ hahnNorm lam := by
    unfold JetSetup.formalFiberDistance
    refine le_trans (csInf_le ⟨0, ?_⟩ ⟨P', ⟨hP't, hP'c⟩, rfl⟩) hP'd
    rintro _ ⟨P, -, rfl⟩
    exact hnn P
  refine ⟨?_, ?_⟩
  swap
  · have hτ : hahnNorm (S.tValue ξ₂) ^ S.M ≤ hahnNorm lam := by
      rw [hT, hlam]; exact le_max_right _ _
    calc max (S.formalFiberDistance ξ₂) (hahnNorm (S.tValue ξ₂) ^ S.M) ≤ hahnNorm lam := max_le hF₂ hτ
      _ = _ := hlam.trans hP₀max
  obtain ⟨n₀, n₀', m₀, m₀', g₀, g₀', hu₀⟩ := exists_chart_with_unit_product P₀
  obtain ⟨n₃, n₃', m₃, m₃', g₃, g₃', hu₃⟩ := exists_chart_with_unit_product P'
  have hdist₀ := hP₀d.trans_lt (hlt hcon.1)
  have hdist' : S.jetDistance (S.arcCoordinates ξ₂) (S.formalPointCoordinates P') (S.arcSectionValues ξ₂)
      (S.formalPointSectionValues P') < hahnNorm (S.tValue ξ₂) ^ S.fittingExponent := by
    rw [hT]; exact (hP'd.trans hlam_le).trans_lt (hlt hcon.1)
  obtain ⟨hF₀d, hF₀z⟩ := hfit₁ P₀ hP₀t hP₀c hdist₀ g₀ g₀' hu₀
  obtain ⟨hF'd, hF'z⟩ := hfit₂ P' hP't hP'c hdist' g₃ g₃' hu₃
  have hT' := fun D => hfitT D g₀ g₀' g₃ g₃' hu₀ hu₃
  have hmono₀ := fun {j j' : ℕ} (h : j ≤ j') =>
    ChartFittingNorms.fittingNorm_mono S.finiteType S.reesAlgebra_fg P₀ g₀ g₀' hu₀ h
  have hmono' := fun {j j' : ℕ} (h : j ≤ j') =>
    ChartFittingNorms.fittingNorm_mono S.finiteType S.reesAlgebra_fg P' g₃ g₃' hu₃ h
  have hτJ₁ := (hlt hcon.2.2).trans_le hJ₁
  have hJ₂' := hJ₂
  rw [hT] at hJ₂'
  have hτJ₂ := (hlt hcon.2.2).trans_le hJ₂'
  generalize (T6.chart i₁ j₁ a₁ b₁ hi₁ hj₁ h₁₁ h₂₁).fiberData.relativeDimension = d₁ at hF₀d hF₀z
  generalize (T6.chart i₂ j₂ a₂ b₂ hi₂ hj₂ h₁₂ h₂₂).fiberData.relativeDimension = d₂ at hF'd hF'z
  have hd : d₁ = d₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have h1 := hmono' (show d₁ ≤ d₂ - 1 by omega)
      rw [hF'z (by omega)] at h1
      have h2 := hT' d₁
      rw [hF₀d, max_eq_right (h1.trans hτ0), max_eq_left hτJ₁.le] at h2
      linarith
    · have h1 := hmono₀ (show d₂ ≤ d₁ - 1 by omega)
      rw [hF₀z (by omega)] at h1
      have h2 := hT' d₂
      rw [hF'd, max_eq_right (h1.trans hτ0), max_eq_left hτJ₂.le] at h2
      linarith
  subst hd
  have h2 := hT' d₁
  rw [hF₀d, hF'd, max_eq_left hτJ₁.le, max_eq_left hτJ₂.le] at h2
  exact h2

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
