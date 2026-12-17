import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.JacobianDerivations
import Desingularization.LogResolution.StableChartRefinement.JacobianDeterminantMonomial
import Desingularization.LogResolution.StableChartRefinement.PBasisOfGaussTuple
import Desingularization.HenselianFunctions.DeterminantNormBound
import Desingularization.LogResolution.StableChartRefinement.AdjoinTupleCenterRing
import Desingularization.LogResolution.HahnFieldEmbeddings.LargeHahnField
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace JacobianBound

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem nnnorm_div_le_inv_of_mul_le {x y n : Ω} {δ : ℝ≥0} (hδ : 0 < δ) (h : ‖x‖₊ * δ ≤ ‖y‖₊) (hy : ‖y‖₊ ≤ ‖n‖₊) :
    ‖x / n‖₊ ≤ δ⁻¹ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : 0 < ‖n‖₊ := nnnorm_pos.2 hn
  rw [nnnorm_div, div_le_iff₀ hn']
  have h1 : ‖x‖₊ ≤ ‖y‖₊ * δ⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hδ]; exact h
  calc ‖x‖₊ ≤ ‖y‖₊ * δ⁻¹ := h1
    _ ≤ ‖n‖₊ * δ⁻¹ := mul_le_mul_of_nonneg_right hy (by positivity)
    _ = δ⁻¹ * ‖n‖₊ := mul_comm _ _

theorem le_of_forall_mul_pow_le {x y : ℝ≥0} (N : ℕ) (θ₀ : ℝ≥0) (hθ₀ : θ₀ < 1)
    (h : ∀ θ : ℝ≥0, θ₀ < θ → θ < 1 → x * θ ^ N ≤ y) : x ≤ y := by
  refine NNReal.le_of_forall_lt_one_mul_le fun a ha => ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨θ, h1, h2⟩ := exists_between hθ₀
    have := h θ h1 h2
    rw [pow_zero, mul_one] at this
    calc a * x ≤ 1 * x := mul_le_mul_of_nonneg_right ha.le (by positivity)
      _ = x := one_mul x
      _ ≤ y := this
  · set c : ℝ≥0 := a ^ ((N : ℝ)⁻¹) with hc
    have hc1 : c < 1 := NNReal.rpow_lt_one ha (by positivity)
    have hcN : c ^ N = a := NNReal.rpow_inv_natCast_pow a hN.ne'
    obtain ⟨θ, h1, h2⟩ := exists_between (max_lt hθ₀ hc1)
    have hθ := h θ (lt_of_le_of_lt (le_max_left _ _) h1) h2
    have hcθ : c ≤ θ := (le_max_right _ _).trans h1.le
    calc a * x = x * c ^ N := by rw [hcN, mul_comm]
      _ ≤ x * θ ^ N := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bot_le hcθ N) bot_le
      _ ≤ y := hθ

theorem coords_mem_centerRing {F : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) F) (i : C.CoordinateIndex) : C.coords i ∈ C.R := by
  rcases i with i | i | i
  · exact (C.x_mem i).1
  · exact (C.y_mem i).1
  · exact C.W_mem i

theorem nnnorm_coords_le_logNormalizer {F : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) F) (i : C.CoordinateIndex) : ‖C.coords i‖₊ ≤ ‖C.logNormalizer i‖₊ := by
  rcases i with i | i
  · simp [ValuationChart.coords, ValuationChart.logNormalizer]
  · have := LogNormalizer.nnnorm_le_one_of_mem_centerRing C _ (coords_mem_centerRing C (Sum.inr i))
    simpa [ValuationChart.logNormalizer] using this

theorem nnnorm_det_le_of_chain_rule {F : IntermediateField k Ω} (R₁ : ValuationChart (normValuation Ω) F) (d : R₁.CoordinateIndex → Derivation k F Ω)
    (hdf : ∀ (D : Derivation k F Ω) (τ : R₁.CoordinateIndex → F), (∀ i, (τ i : Ω) = R₁.coords i) →
      ∀ f, D f = ∑ i, D (τ i) / R₁.logNormalizer i * d i f)
    {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ R₁.CoordinateIndex) (D : I → Derivation k F Ω) (δ : ℝ≥0) (hδ : 0 < δ)
    (hD : ∀ i (f : F), ‖D i f‖₊ * δ ≤ ‖(f : Ω)‖₊) (τ ν : I → F) :
    ‖Matrix.det (Matrix.of fun i j => D i (τ j) / (ν j : Ω))‖₊ ≤
      δ⁻¹ ^ Fintype.card I * ‖Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω))‖₊ := by
  let τ' : R₁.CoordinateIndex → F := fun l => ⟨R₁.coords l, LogNormalizer.mem_of_mem_centerRing R₁ _ (coords_mem_centerRing R₁ l)⟩
  let A : Matrix I R₁.CoordinateIndex Ω := Matrix.of fun i l => D i (τ' l) / R₁.logNormalizer l
  let B : Matrix R₁.CoordinateIndex I Ω := Matrix.of fun l j => d l (τ j) / (ν j : Ω)
  have hP : (Matrix.of fun i j => D i (τ j) / (ν j : Ω)) = A * B := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, hdf (D i) τ' (fun _ => rfl) (τ j), Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [A, B, Matrix.of_apply]
    ring
  have hAB : A * B = A.submatrix id e * B.submatrix e id := by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have hBt : B.submatrix e id = (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω)).transpose := by
    ext i j; rfl
  rw [hP, hAB, hBt, Matrix.det_mul, Matrix.det_transpose, nnnorm_mul]
  refine mul_le_mul_of_nonneg_right (Desingularization.HenselianFunctions.DeterminantNorm.nnnorm_det_le _ δ⁻¹ fun i j => ?_) (by positivity)
  exact nnnorm_div_le_inv_of_mul_le hδ (hD i (τ' (e j))) (nnnorm_coords_le_logNormalizer R₁ (e j))

section
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

theorem pushedJacobianBoundAt_of_jacobianDerivationsExist [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hw : Henselization.IsTrivialOn k Ω (normValuation Ω)) (hE : HasLocalMonomialization κg (normValuation Ω) K) (hD : JacobianDerivationsExist p K a FF ℓA) :
    PushedJacobianBoundAt p K a FF ℓA := by
  intro X Y m b r hr hb Qb hQ hQb R₁ h3 hMu hMb A₁ _ hC1 hDen
  have hKE : ∀ f ∈ K, f ∈ adjoinTuple (adjoinTuple K ![Y.u]) b := fun f hf => le_sup_left (b := adjoin k (Set.range b))
    (le_sup_left (b := adjoin k (Set.range ![Y.u])) hf)
  have huE : Y.u ∈ adjoinTuple (adjoinTuple K ![Y.u]) b := le_sup_left (b := adjoin k (Set.range b))
    (le_sup_right (a := K) (subset_adjoin k _ ⟨0, rfl⟩))
  have hbE : ∀ i, b i ∈ adjoinTuple (adjoinTuple K ![Y.u]) b := fun i => le_sup_right (a := adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨i, rfl⟩)
  have huK : Y.u ∈ adjoinTuple K ![Y.u] := le_sup_right (a := K) (subset_adjoin k _ ⟨0, rfl⟩)
  have hQu : Qb ⟨Y.u, huE⟩ = Y.u := by
    rw [hQ ⟨Y.u, huK⟩ ⟨Y.u, huE⟩ rfl]; exact Y.Q_u _ rfl
  have hcons : ∀ j, (Fin.cons Y.u b : Fin (m + 1) → Ω) j ∈ Qb.fieldRange := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact ⟨⟨Y.u, huE⟩, hQu⟩
    · exact ⟨⟨b i, hbE i⟩, hQb i _ rfl⟩
  have htK : ∀ i, X.C₁.coords i ∈ adjoinTuple (adjoinTuple K ![Y.u]) b := fun i => hKE _ (LogNormalizer.mem_of_mem_centerRing X.C₁ _ (coords_mem_centerRing X.C₁ i))
  have hnK : ∀ i, X.C₁.logNormalizer i ∈ adjoinTuple (adjoinTuple K ![Y.u]) b := by
    intro i
    rcases i with i | i
    · exact htK (Sum.inl i)
    · exact (adjoinTuple (adjoinTuple K ![Y.u]) b).one_mem
  let τ : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Qb.fieldRange :=
    Sum.elim (fun i => ⟨Qb ⟨X.C₁.coords i, htK i⟩, _, rfl⟩) (fun j => ⟨_, hcons j⟩)
  let ν : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Qb.fieldRange :=
    Sum.elim (fun i => ⟨Qb ⟨X.C₁.logNormalizer i, hnK i⟩, _, rfl⟩) (fun j => ⟨_, hcons j⟩)
  have hτ : ∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = X.C₁.coords i → (τ (Sum.inl i) : Ω) = Qb f := by
    intro i f hf
    show Qb ⟨X.C₁.coords i, htK i⟩ = Qb f
    congr 1; exact Subtype.ext hf.symm
  have hν : ∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = X.C₁.logNormalizer i → (ν (Sum.inl i) : Ω) = Qb f := by
    intro i f hf
    show Qb ⟨X.C₁.logNormalizer i, hnK i⟩ = Qb f
    congr 1; exact Subtype.ext hf.symm
  have hj : ∀ j, (τ (Sum.inr j) : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j ∧
      (ν (Sum.inr j) : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j := fun j => ⟨rfl, rfl⟩
  obtain ⟨_, _⟩ := LogNormalizer.ringExpChar_prime_and_charP k Ω
  have hcE : ∀ j, (Fin.cons Y.u b : Fin (m + 1) → Ω) j ∈ adjoinTuple (adjoinTuple K ![Y.u]) b := fun j =>
    Fin.cases (by simpa using huE) (fun i => by simpa using hbE i) j
  have hpbτ : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar Ω) τ :=
    isPBasis_fieldRange_of_isPBasis Qb (isPBasis_coords_gaussVariable_append X Y b r hr hb (Sum.elim (fun i => ⟨_, htK i⟩) fun j => ⟨_, hcE j⟩)
      (by rintro (i | j) <;> rfl)) τ (by
        rintro (i | j)
        · rfl
        · refine Fin.cases ?_ (fun i => ?_) j
          · exact hQu.symm
          · exact (hQb i _ rfl).symm)
  have hDF := (Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.dualDerivationsExistUnique_of_isTrivialOn hw) Qb.fieldRange R₁
  obtain ⟨d, hd⟩ := hDF.1
  have hdf := ((hDF.2 d hd).2.2.2.2)
  let e : X.C₁.CoordinateIndex ⊕ Fin (m + 1) ≃ R₁.CoordinateIndex := Fintype.equivOfCardEq (card_sum_fin_eq_card_coordinateIndex X τ hpbτ R₁)
  refine ⟨e, d, τ, ν, hd, hτ, hν, hj, ?_,
    DerivationTransport.jacobian_det_mem_centerRing_and_isMonomial hw X Y b r hr hb Qb hQ hQb R₁ h3 hMu hMb A₁ hC1 hDen e d τ ν hd hτ hν hj⟩
  have hF := X.full
  obtain ⟨θ₀, hθ₀, hJacobianDerivs⟩ := hD X Y m b r hr hb Qb hQ hQb hF
  refine le_of_forall_mul_pow_le (2 * Fintype.card (X.C₁.CoordinateIndex ⊕ Fin (m + 1))) θ₀ hθ₀ fun θ h1 h2 => ?_
  obtain ⟨C'', hLE, hC''⟩ := ((Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.expNegEpsProperties_of_isTrivialOn hw) κg K hE X.C₁ X.G₁).2.2.2 hF θ h2
  have hθC : θ₀ < C''.infLogJacobianNorm := h1.trans hC''
  obtain ⟨D, hDb, hDdet⟩ := hJacobianDerivs C'' hLE hθC
  have hδ : 0 < C''.infLogJacobianNorm ^ 2 := pow_pos (lt_of_le_of_lt bot_le hθC) 2
  have hlow := hDdet τ ν hτ hν hj
  have hch := nnnorm_det_le_of_chain_rule R₁ d hdf e D (C''.infLogJacobianNorm ^ 2) hδ hDb τ ν
  set M := ‖Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω))‖₊
  set c := Fintype.card (X.C₁.CoordinateIndex ⊕ Fin (m + 1))
  have h3 : X.C₁.infLogJacobianNorm ≤ ((C''.infLogJacobianNorm ^ 2)⁻¹) ^ c * M := hlow.trans hch
  have h4 : θ ^ (2 * c) ≤ (C''.infLogJacobianNorm ^ 2) ^ c := by
    rw [pow_mul]; exact pow_le_pow_left₀ bot_le (pow_le_pow_left₀ bot_le hC''.le 2) c
  calc X.C₁.infLogJacobianNorm * θ ^ (2 * c) ≤ (((C''.infLogJacobianNorm ^ 2)⁻¹) ^ c * M) * (C''.infLogJacobianNorm ^ 2) ^ c :=
        mul_le_mul h3 h4 bot_le bot_le
    _ = M := by
        rw [inv_pow, mul_comm _ M, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hδ.ne'), mul_one]
end

theorem pushedJacobianBound_of_jacobianDerivationsAmbient (hD : JacobianDerivationsAmbient.{u}) : PushedJacobianBound.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk κg K hvff hE N a ha n FF nA ℓA
  have hB := (Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p hrk).1
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  exact pushedJacobianBoundAt_of_jacobianDerivationsExist (LogNormalizer.isTrivialOn_of_isLargeHahnField hB) hE (hD k κ p hrk κg K hvff hE N a ha n FF nA ℓA)

end JacobianBound
end Desingularization.LogResolution.PushedBall
