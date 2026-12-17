import Desingularization.LogResolution.StableChartRefinement.MatchingCenteredPoint
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem norm_imageOnBase_monomial (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) (e : Ω) (he : e ∈ X.C₂.R) (he1 : normValuation Ω e = 1)
    (β : Fin X.C₂.r → ℤ) (f : K) (hf : (f : Ω) = e * ∏ j, X.C₂.x j ^ β j) : ‖imageOnBase Y f‖ = ‖(f : Ω)‖ := by
  have heK : e ∈ K := mem_of_mem_centerRing X.C₂ he
  have hxK : ∀ l, X.C₂.x l ∈ K := fun l => mem_of_mem_centerRing X.C₂ (X.C₂.x_mem l).1
  have hfe : f = ⟨e, heK⟩ * ∏ l, (⟨X.C₂.x l, hxK l⟩ : K) ^ β l :=
    Subtype.ext (by rw [hf]; push_cast; rfl)
  have hQe : ‖imageOnBase Y ⟨e, heK⟩‖ = 1 := by
    have h1 : ‖e‖ = 1 := norm_eq_one_of_normValuation_eq_one he1
    have := (norm_imageOnBase_of_mem_thirdChart Y hY ⟨e, heK⟩ (secondChart_centerRing_le_thirdChart X he)).2.2
    rw [← h1]; exact norm_eq_of_norm_sub_lt (by rw [h1]; exact this)
  have hQx : ∀ l, ‖imageOnBase Y ⟨X.C₂.x l, hxK l⟩‖ = ‖X.C₂.x l‖ := fun l => norm_imageOnBase_monomialCoords Y hY l _ rfl
  rw [hfe, map_mul, map_prod, norm_mul, norm_prod, hQe, one_mul]
  simp only [map_zpow₀, norm_zpow, hQx]
  rw [show ((⟨e, heK⟩ * ∏ l, (⟨X.C₂.x l, hxK l⟩ : K) ^ β l : K) : Ω)
      = e * ∏ l, X.C₂.x l ^ β l by push_cast; rfl]
  rw [norm_mul, norm_eq_one_of_normValuation_eq_one he1, one_mul, norm_prod]
  simp only [norm_zpow]

theorem logNormalizer_mem_centerRing_and_ne_zero (C : ValuationChart (normValuation Ω) K) (i : C.CoordinateIndex) : C.logNormalizer i ∈ C.R ∧ C.logNormalizer i ≠ 0 := by
  rcases i with i | i
  · exact ⟨(C.x_mem i).1, C.monomialCoords_ne_zero i⟩
  · exact ⟨by simp [ValuationChart.logNormalizer], by simp [ValuationChart.logNormalizer]⟩

theorem coords_mem_centerRing (C : ValuationChart (normValuation Ω) K) (i : C.CoordinateIndex) : C.coords i ∈ C.R := by
  rcases i with i | i | i
  · exact (C.x_mem i).1
  · exact (C.y_mem i).1
  · exact C.W_mem i

theorem norm_isCentredPoint_apply_le_contractionBound_mul [Desingularization.LogResolution.IsPerfectPrimeField k] (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) {M : ℕ} {b : Fin M → Ω} (S' : Subalgebra k Ω) (Pt : S' →ₐ[k] Ω)
    (hS' : (S' : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ b)) (hPt : IsCentredPoint S' ![] Pt)
    (hPtK : ∀ (f : K) (f' : S'), (f : Ω) ∈ X.C₂.R → (f' : Ω) = f → Pt f' = imageOnBase Y f)
    (ϖ : Ω) (hϖ : X.C₂.IsMonomial ϖ) (hϖθ : ‖ϖ‖₊ ≤ X.θ) (i : X.C₁.CoordinateIndex) (ν : K) (hν : (ν : Ω) = X.C₁.logNormalizer i) (D : S')
    (hD : (D : Ω) / (ϖ * X.C₁.logNormalizer i) ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ b)) :
    ‖Pt D‖ ≤ X.θ * ‖imageOnBase Y ν‖ := by
  obtain ⟨e, he, he1, α, hα⟩ := hϖ
  have hC12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  have hx0 : ∀ j, X.C₂.x j ≠ 0 := X.C₂.monomialCoords_ne_zero
  have he0 : e ≠ 0 := by rintro rfl; simp at he1
  have hϖ0 : ϖ ≠ 0 := by
    rw [hα]; exact mul_ne_zero he0 (Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hx0 j))
  obtain ⟨hνR, hν0⟩ := logNormalizer_mem_centerRing_and_ne_zero X.C₁ i
  set q : Ω := ∏ j, X.C₂.x j ^ (-α j).toNat with hqdef
  have hq : q ∈ X.C₂.R := prod_mem fun j _ => pow_mem (X.C₂.x_mem j).1 _
  have hq0 : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hx0 j)
  have hϖq : ϖ * q = e * ∏ j, X.C₂.x j ^ (α j).toNat := by
    rw [hα, hqdef, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx0 j)]
    congr 1
    have := Int.toNat_sub_toNat_neg (α j)
    omega
  have hϖqR : ϖ * q ∈ X.C₂.R := by
    rw [hϖq]; exact mul_mem he (prod_mem fun j _ => pow_mem (X.C₂.x_mem j).1 _)
  have hR' : ∀ z ∈ X.C₂.R, z ∈ S' := fun z hz => by
    rw [← SetLike.mem_coe, hS']; exact mem_localHenselization_of_mem_centerSubalgebraAdjoin X (mem_centerSubalgebraAdjoin_of_mem_centerRing X.C₂ b hz)
  have hh : (D : Ω) / (ϖ * X.C₁.logNormalizer i) ∈ S' := by rw [← SetLike.mem_coe, hS']; exact hD
  have eq : D * ⟨q, hR' q hq⟩ = ⟨_, hh⟩ * ⟨ϖ * q, hR' _ hϖqR⟩ * ⟨X.C₁.logNormalizer i, hR' _ (hC12 hνR)⟩ :=
    Subtype.ext (by
      simp only [Subalgebra.coe_mul]
      field_simp)
  have eqn := congrArg (fun z => ‖Pt z‖) eq
  simp only [map_mul, norm_mul] at eqn
  have hqK : q ∈ K := mem_of_mem_centerRing X.C₂ hq
  have hϖK : ϖ ∈ K := by
    have : ϖ = (ϖ * q) / q := by field_simp
    rw [this]; exact K.div_mem (mem_of_mem_centerRing X.C₂ hϖqR) hqK
  have p1 : Pt ⟨q, hR' q hq⟩ = imageOnBase Y ⟨q, hqK⟩ := hPtK ⟨q, hqK⟩ _ hq rfl
  have p2 : Pt ⟨ϖ * q, hR' _ hϖqR⟩ = imageOnBase Y ⟨ϖ, hϖK⟩ * imageOnBase Y ⟨q, hqK⟩ := by
    rw [← map_mul]; exact hPtK (⟨ϖ, hϖK⟩ * ⟨q, hqK⟩) ⟨ϖ * q, hR' _ hϖqR⟩ hϖqR rfl
  have p3 : Pt ⟨X.C₁.logNormalizer i, hR' _ (hC12 hνR)⟩ = imageOnBase Y ν := hPtK ν _ (hν ▸ hC12 hνR) hν.symm
  have nq : ‖imageOnBase Y ⟨q, hqK⟩‖ = ‖q‖ :=
    norm_imageOnBase_monomial Y hY 1 X.C₂.R.one_mem (by simp) (fun j => ((-α j).toNat : ℤ)) _ (by
      show q = 1 * ∏ j, X.C₂.x j ^ (((-α j).toNat : ℕ) : ℤ)
      rw [one_mul, hqdef]; simp only [zpow_natCast])
  have nϖ : ‖imageOnBase Y ⟨ϖ, hϖK⟩‖ = ‖ϖ‖ := norm_imageOnBase_monomial Y hY e he he1 α _ hα
  rw [p1, p2, p3, norm_mul, nq, nϖ] at eqn
  have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq0
  have key : ‖Pt D‖ = ‖Pt ⟨_, hh⟩‖ * ‖ϖ‖ * ‖imageOnBase Y ν‖ := by
    have := eqn
    field_simp at this ⊢
    nlinarith [this]
  rw [key]
  have h1 : ‖Pt ⟨_, hh⟩‖ ≤ 1 := (hPt.1 _).1
  have h2 : ‖ϖ‖ ≤ X.θ := by exact_mod_cast hϖθ
  calc ‖Pt ⟨_, hh⟩‖ * ‖ϖ‖ * ‖imageOnBase Y ν‖ ≤ 1 * X.θ * ‖imageOnBase Y ν‖ := by gcongr
    _ = X.θ * ‖imageOnBase Y ν‖ := by ring

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
