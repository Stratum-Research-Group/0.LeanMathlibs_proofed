import Desingularization.LogResolution.HahnFieldEmbeddings.PointThroughImage
import Desingularization.LogResolution.StableChartRefinement.UniformlyNearOfCloseStatements
import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaDefs
import Desingularization.LogResolution.StableChartRefinement.NormValuationCompleteness
open Set IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.PointThroughImage
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem uniformlyNearOfClose_of_hasLocalMonomialization [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]
    (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) (hEps : Desingularization.LogResolution.LocalUniformizationCharts.ExpNegEpsProperties k Ω (normValuation Ω))
    (hCor : Desingularization.LogResolution.LocalUniformizationCharts.ExistsExtensionOfNearPoint k Ω (normValuation Ω)) (hEK : HasLocalMonomialization κg (normValuation Ω) K)
    (hJ : PushedJacobianBoundAt p K a FF ℓA) (hB : PushedBallLemmaOfMemAt p K a FF ℓA)
    (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) (hE₁ : HasLocalMonomialization Y.pushedGround (normValuation Ω) Y.Q.fieldRange) (hF₁ : IsFull (normValuation Ω) Y.Q.fieldRange) :
    PushedFamilies.UniformNearness.UniformlyNearOfClose Y := by
  classical
  intro Q' hQ' π ⟨θu, hθu, hπ1⟩ hπ2
  have hE₁' : HasLocalMonomialization Y.pushedGround (normValuation Ω) (imageOnEmptyAdjoin Y).fieldRange := by rw [fieldRange_imageOnEmptyAdjoin]; exact hE₁
  have hF₁' : IsFull (normValuation Ω) (imageOnEmptyAdjoin Y).fieldRange := by rw [fieldRange_imageOnEmptyAdjoin]; exact hF₁
  obtain ⟨A₁, hA₁, hA₁R⟩ := X.G₁
  have hε1 : X.C₁.infLogJacobianNorm ≤ 1 := (hEps κg K hEK X.C₁ X.G₁).1
  have hεpos : 0 < X.C₁.infLogJacobianNorm := pos_of_lt_pow_four X.θ_lt
  have hθε : X.θ / X.C₁.infLogJacobianNorm < 1 := by
    rw [div_lt_one hεpos]
    calc X.θ < X.C₁.infLogJacobianNorm ^ 4 := X.θ_lt
      _ ≤ X.C₁.infLogJacobianNorm := pow_le_of_le_one zero_le hε1 (by norm_num)
  have hθ₀1 : NNReal.sqrt (X.θ / X.C₁.infLogJacobianNorm) < 1 := by
    calc _ < NNReal.sqrt 1 := NNReal.sqrt_lt_sqrt.2 hθε
      _ = 1 := NNReal.sqrt_one
  obtain ⟨R₁, hDen, hAbove, huM, hR₁ε, hR₁G⟩ :=
    exists_valuationChart_of_isAffineModel hw hEps Y hY hE₁' hF₁' A₁ hA₁ hA₁R _ hθ₀1
  obtain ⟨e, d, τ, ν, hdual, hτ, hν, hτν, hE, hJmem, hJmono⟩ :=
    hJ X Y 0 ![] (fun _ => 0) (fun i => Fin.elim0 i) (isGaussTuple_empty _ _) (imageOnEmptyAdjoin Y) (imageOnEmptyAdjoin_eq_embedding Y)
      (fun i => Fin.elim0 i) R₁ hAbove huM (fun i => Fin.elim0 i) A₁ hA₁ hA₁R hDen
  set Jv := Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω)) with hJv
  have hK : R₁.R ≤ (imageOnEmptyAdjoin Y).fieldRange.toSubalgebra := fun f hf => MonomialElements.mem_of_mem_centerRing R₁ hf
  set P : R₁.R →ₐ[k] Ω := (pointThroughImage Y Q').comp (Subalgebra.inclusion hK) with hPdef
  have hPn : ∀ f : R₁.R, ‖P f‖ = ‖(f : Ω)‖ := fun f => norm_pointThroughImage Y Q' hQ' (Subalgebra.inclusion hK f)
  have hPnn : ∀ f : R₁.R, ‖P f‖₊ = ‖(f : Ω)‖₊ := fun f => nnnorm_pointThroughImage Y Q' hQ' (Subalgebra.inclusion hK f)
  have hP : IsCentredPoint R₁.R R₁.x P := by
    refine ⟨fun f => ⟨?_, fun h => by rw [hPn]; exact h⟩, fun i f hf => by rw [hPn, hf]⟩
    rw [hPn, ← coe_nnnorm]; exact_mod_cast MonomialElements.nnnorm_le_one_of_mem_centerRing R₁ f.2
  let J : R₁.R := ⟨Jv, hJmem⟩
  have hPJ : ‖P J‖₊ = ‖Jv‖₊ := hPnn J
  have hPJpos : 0 < ‖P J‖₊ := by rw [hPJ]; exact hεpos.trans_le hE
  have hPJle : ‖P J‖₊ ≤ 1 := by rw [hPJ]; exact MonomialElements.nnnorm_le_one_of_mem_centerRing R₁ hJmem
  have hδ : X.θ < ‖P J‖₊ ^ 2 := by
    calc X.θ < X.C₁.infLogJacobianNorm ^ 4 := X.θ_lt
      _ ≤ X.C₁.infLogJacobianNorm ^ 2 := pow_le_pow_of_le_one zero_le hε1 (by norm_num)
      _ ≤ ‖Jv‖₊ ^ 2 := pow_le_pow_left₀ zero_le hE 2
      _ = ‖P J‖₊ ^ 2 := by rw [hPJ]
  have hR : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω), (f : Ω) ∈ X.C₁.R → imageOnEmptyAdjoin Y f ∈ R₁.R :=
    fun f hf => (hAbove f (MonomialElements.firstChart_centerRing_le_thirdChart X hf)).1
  have hmonoC : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω), (f : Ω) ∈ X.C₁.R → X.C₁.IsMonomial f →
      R₁.IsMonomial (imageOnEmptyAdjoin Y f) :=
    fun f hf hm => (hAbove f (MonomialElements.firstChart_centerRing_le_thirdChart X hf)).2 (MonomialElements.isMonomial_thirdChart_of_firstChart X hm)
  have hPG : ∀ (g : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω)) (G : R₁.R), (G : Ω) = imageOnEmptyAdjoin Y g →
      P G = Q' (IntermediateField.inclusion (adjoinTuple_empty_le K Y.u) g) :=
    fun g G hG => pointThroughImage_apply_of_eq_imageOnEmptyAdjoin Y Q' _ g hG
  have hnear : ∀ (f : X.C₁.R) (g : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω)) (g' : R₁.R), (g : Ω) = f →
      (g' : Ω) = imageOnEmptyAdjoin Y g → ‖π f - P g'‖ ≤ θu := by
    intro f g g' hg hg'
    rw [hPG g g' hg']; exact hπ1 f _ ((coe_inclusion_adjoinTuple_empty Y g).trans hg)
  have ht : ∀ i (f : X.C₁.R) (n : X.C₁.R) (g g' : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω)) (G G' : R₁.R),
      (f : Ω) = X.C₁.coords i → (n : Ω) = X.C₁.logNormalizer i → (g : Ω) = f → (g' : Ω) = n → (G : Ω) = imageOnEmptyAdjoin Y g →
      (G' : Ω) = imageOnEmptyAdjoin Y g' → ‖π f - P G‖₊ ≤ X.θ * ‖P G'‖₊ := by
    intro i f n g g' G G' hf hn hg hg' hG hG'
    have hnm := MonomialElements.logNormalizer_mem_centerRing X.C₁ i
    have hnK : X.C₁.logNormalizer i ∈ K := MonomialElements.mem_of_mem_centerRing X.C₁ hnm
    have hq := DerivationExtension.norm_embedding_eq_of_isMonomial Y ⟨⟨X.C₁.logNormalizer i, hnK⟩, MonomialElements.firstChart_centerRing_le_thirdChart X hnm⟩ (MonomialElements.isMonomial_thirdChart_of_firstChart X (MonomialElements.isMonomial_logNormalizer _ i))
      (IntermediateField.inclusion (adjoinTuple_empty_le K Y.u) g') ((coe_inclusion_adjoinTuple_empty Y g').trans (hg'.trans hn))
    have h2 : ‖P G'‖₊ = ‖X.C₁.logNormalizer i‖₊ := by
      rw [hPnn, hG', imageOnEmptyAdjoin_apply, ← NNReal.coe_inj, coe_nnnorm, coe_nnnorm]; exact hq
    rw [hPG g G hG, h2]
    exact hπ2 i f _ hf ((coe_inclusion_adjoinTuple_empty Y g).trans hg)
  let ζ : Fin (0 + 1) → Ω := fun j =>
    if h : (Fin.cons Y.u ![] : Fin (0 + 1) → Ω) j ∈ R₁.R then P ⟨_, h⟩ else 0
  have hζ : ∀ j (G : R₁.R), (G : Ω) = (Fin.cons Y.u ![] : Fin (0 + 1) → Ω) j →
      ‖ζ j - P G‖₊ ≤ X.θ * ‖P G‖₊ := by
    intro j G hG
    have hmem : (Fin.cons Y.u ![] : Fin (0 + 1) → Ω) j ∈ R₁.R := hG ▸ G.2
    have e' : ζ j = P G := by
      show (if h : (Fin.cons Y.u ![] : Fin (0 + 1) → Ω) j ∈ R₁.R then P ⟨_, h⟩ else 0) = P G
      rw [dif_pos hmem]; exact congrArg P (Subtype.ext hG.symm)
    rw [e', sub_self, nnnorm_zero]; exact zero_le
  have huR : Y.u ∈ R₁.R := by
    have h1 : Y.u ∈ adjoinTuple K ![Y.u] := (le_sup_right : adjoin k _ ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)
    refine hDen.1 ⟨⟨Y.u, (le_sup_left : adjoinTuple K ![Y.u] ≤ _) h1⟩,
      (le_sup_right : Algebra.adjoin k _ ≤ A₁ ⊔ _) (Algebra.subset_adjoin (Set.mem_insert _ _)), ?_⟩
    exact (imageOnEmptyAdjoin_eq_embedding Y ⟨Y.u, h1⟩ _ rfl).trans (Y.Q_u _ rfl)
  obtain ⟨P', hP'1, -, ⟨θv, hθv, hP'3⟩, hP'4⟩ := hB X Y 0 ![] (imageOnEmptyAdjoin Y) R₁ hR e d τ ν hdual hτ hν hτν hmonoC huM
    (fun i => Fin.elim0 i) huR (fun i => Fin.elim0 i) J rfl P hP π ζ X.θ ⟨θu, hθu, hnear⟩ ht hζ hδ
  set δ' : ℝ≥0 := X.θ / ‖P J‖₊ with hδ'
  have hNear : Desingularization.LogResolution.LocalUniformizationCharts.IsNear (normValuation Ω) R₁ ((pointThroughImage Y Q').comp (Subalgebra.inclusion hK)) P' δ' := by
    refine ⟨⟨θv.toNNReal, Real.toNNReal_lt_one.2 hθv, fun f =>
      NNReal.coe_le_coe.1 ((hP'3 f).trans (Real.le_coe_toNNReal θv))⟩, fun i f n hf hn => ?_⟩
    show ‖P' f - P f‖₊ ≤ δ' * ‖P n‖₊
    rw [hδ', div_mul_eq_mul_div, le_div_iff₀ hPJpos]
    exact hP'4 i f n hf hn
  have hε₁L : R₁.infLogJacobianNorm ≤ 1 := (hEps _ _ hE₁' R₁ hR₁G).1
  have hR₁pos : 0 < R₁.infLogJacobianNorm := lt_of_le_of_lt zero_le hR₁ε
  have hδ'2 : δ' < R₁.infLogJacobianNorm ^ 2 := by
    calc δ' ≤ X.θ / X.C₁.infLogJacobianNorm := by
          rw [hδ']; exact div_le_div_of_nonneg_left zero_le hεpos (hE.trans_eq hPJ.symm)
      _ = NNReal.sqrt (X.θ / X.C₁.infLogJacobianNorm) ^ 2 := (NNReal.sq_sqrt _).symm
      _ < R₁.infLogJacobianNorm ^ 2 := pow_lt_pow_left₀ hR₁ε zero_le two_ne_zero
  obtain ⟨Q'', hQ''1, hQ''2⟩ := hCor _ (imageOnEmptyAdjoin Y).fieldRange hE₁' R₁ hR₁G hK Ω (normValuation Ω) NormValuationCompleteness.isCompleteValuation_normValuation (pointThroughImage Y Q') P' δ'
    (fun f => nnnorm_pointThroughImage Y Q' hQ' f) hNear hδ'2
  have hδ'ε : δ' < R₁.infLogJacobianNorm := hδ'2.trans_le (pow_le_of_le_one zero_le hε₁L (by norm_num))
  refine ⟨((δ' / R₁.infLogJacobianNorm : ℝ≥0) : ℝ), ?_, fun f g hg => ?_⟩
  · have : δ' / R₁.infLogJacobianNorm < 1 := (div_lt_one hR₁pos).2 hδ'ε
    exact_mod_cast this
  · let g₀ : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω) := ⟨g, (le_sup_left : adjoinTuple K ![Y.u] ≤ _) g.2⟩
    have hg₀ : (g₀ : Ω) = f := hg
    let G : R₁.R := ⟨imageOnEmptyAdjoin Y g₀, hR g₀ (hg₀ ▸ f.2)⟩
    have h1 : P' G = π f := hP'1 f g₀ G hg₀ rfl
    have h2 := hQ''2 ⟨(G : Ω), hK G.2⟩
    rw [show Q'' ⟨(G : Ω), hK G.2⟩ = π f from (hQ''1 G).trans h1] at h2
    have h3 : pointThroughImage Y Q' ⟨(G : Ω), hK G.2⟩ = Q' g := pointThroughImage_apply_of_eq_embedding Y Q' _ g (imageOnEmptyAdjoin_eq_embedding Y g g₀ rfl)
    rw [h3] at h2
    have h4 : ‖π f - Q' g‖₊ ≤ δ' / R₁.infLogJacobianNorm * ‖Q' g‖₊ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hR₁pos]; exact h2
    have h5 : ((‖π f - Q' g‖₊ : ℝ≥0) : ℝ) ≤ ((δ' / R₁.infLogJacobianNorm * ‖Q' g‖₊ : ℝ≥0) : ℝ) := by
      exact_mod_cast h4
    rw [NNReal.coe_mul, coe_nnnorm, coe_nnnorm] at h5
    exact h5

end
end Desingularization.LogResolution.AdditiveWords.PointThroughImage
