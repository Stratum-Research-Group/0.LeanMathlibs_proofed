import Desingularization.LogResolution.StableChartRefinement.ImageHomToRange
import Desingularization.LogResolution.StableChartRefinement.MonomialDenominators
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

theorem isNear_of_norm_sub_le [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1)
    (hEps : Desingularization.LogResolution.LocalUniformizationCharts.ExpNegEpsProperties k Ω (normValuation Ω)) (hCor : Desingularization.LogResolution.LocalUniformizationCharts.ExistsExtensionOfNearPoint k Ω (normValuation Ω))
    (hJ : PushedJacobianBoundAt p K a FF ℓA) (hBQ : PushedBallLemmaOfMemAt p K a FF ℓA)
    (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) (hE₁ : HasLocalMonomialization Y.pushedGround (normValuation Ω) Y.Q.fieldRange) (hF₁ : IsFull (normValuation Ω) Y.Q.fieldRange)
    (Q₂ Q₃ : Y.Q.fieldRange →ₐ[k] Ω) (h₂ : ∀ z, ‖Q₂ z‖ = ‖(z : Ω)‖)
    (hu₂ : ∀ z : Y.Q.fieldRange, (z : Ω) = Y.u → Q₂ z = Y.u)
    (hu₃ : ∀ z : Y.Q.fieldRange, (z : Ω) = Y.u → Q₃ z = Y.u)
    (hlt : ∃ θu : ℝ, θu < 1 ∧ ∀ x : K, (x : Ω) ∈ X.C₁.R → ‖Q₃ (imageInField Y x) - Q₂ (imageInField Y x)‖ ≤ θu)
    (hco : ∀ i (x ν : K), (x : Ω) = X.C₁.coords i → (ν : Ω) = X.C₁.logNormalizer i →
      ‖Q₃ (imageInField Y x) - Q₂ (imageInField Y x)‖ ≤ X.θ * ‖imageOnBase Y ν‖) :
    IsNear Q₂ Q₃ := by
  classical
  have hLK : (imageOnEmptyAdjoin Y).fieldRange = Y.Q.fieldRange := fieldRange_imageOnEmptyAdjoin Y
  have hE : HasLocalMonomialization Y.pushedGround (normValuation Ω) (imageOnEmptyAdjoin Y).fieldRange := by rw [hLK]; exact hE₁
  have hF : IsFull (normValuation Ω) (imageOnEmptyAdjoin Y).fieldRange := by rw [hLK]; exact hF₁
  let incL : (imageOnEmptyAdjoin Y).fieldRange →ₐ[k] Y.Q.fieldRange := IntermediateField.inclusion hLK.le
  have hincl : ∀ (z : (imageOnEmptyAdjoin Y).fieldRange) (x : K), (z : Ω) = imageOnBase Y x → incL z = imageInField Y x := fun z x h =>
    Subtype.ext (by rw [IntermediateField.coe_inclusion]; exact h)
  obtain ⟨B₁, hA₁, hA₁R⟩ := X.G₁
  obtain ⟨R₀, hR₀den, hR₀ab, hR₀u, -⟩ := exists_valuationChart_of_isAffineModel hw hEps Y hY hE hF B₁ hA₁ hA₁R 0 zero_lt_one
  obtain ⟨e0, d0, τ0, ν0, -, -, -, -, hdet0, hdetR0, -⟩ := hJ X Y 0 ![] ![] (fun i => Fin.elim0 i)
    (isGaussTuple_empty _ _) (imageOnEmptyAdjoin Y) (imageOnEmptyAdjoin_eq_embedding Y) (fun i => Fin.elim0 i) R₀ hR₀ab hR₀u (fun i => Fin.elim0 i)
    B₁ hA₁ hA₁R hR₀den
  have he1 : X.C₁.infLogJacobianNorm ≤ 1 := hdet0.trans (MonomialElements.nnnorm_le_one_of_mem_centerRing R₀ hdetR0)
  have he1p : 0 < X.C₁.infLogJacobianNorm := pos_of_lt_pow_four X.θ_lt
  set e₁ := X.C₁.infLogJacobianNorm with he₁def
  have hθe : X.θ / e₁ < 1 := by
    rw [div_lt_one he1p]
    calc X.θ < e₁ ^ 4 := X.θ_lt
      _ ≤ e₁ ^ 1 := pow_le_pow_of_le_one (by positivity) he1 (by norm_num)
      _ = e₁ := pow_one _
  set θ₀ := NNReal.sqrt (X.θ / e₁) with hθ₀def
  have hθ₀ : θ₀ < 1 := by
    rw [hθ₀def, ← NNReal.sqrt_one]; exact NNReal.sqrt_lt_sqrt.2 hθe
  obtain ⟨R₁, hR₁den, hR₁ab, hR₁u, hR₁e, hR₁G⟩ := exists_valuationChart_of_isAffineModel hw hEps Y hY hE hF B₁ hA₁ hA₁R θ₀ hθ₀
  obtain ⟨e, d, τ, ν, hdual, hτ, hν, hτν, hdet, hdetR, hdetM⟩ := hJ X Y 0 ![] ![] (fun i => Fin.elim0 i)
    (isGaussTuple_empty _ _) (imageOnEmptyAdjoin Y) (imageOnEmptyAdjoin_eq_embedding Y) (fun i => Fin.elim0 i) R₁ hR₁ab hR₁u (fun i => Fin.elim0 i)
    B₁ hA₁ hA₁R hR₁den
  have hR₁L : R₁.R ≤ (imageOnEmptyAdjoin Y).fieldRange.toSubalgebra := fun f hf => MonomialElements.mem_of_mem_centerRing R₁ hf
  let P : R₁.R →ₐ[k] Ω := (Q₂.comp incL).comp (Subalgebra.inclusion hR₁L)
  have hPn : ∀ f : R₁.R, ‖P f‖ = ‖(f : Ω)‖ := fun f => h₂ _
  have hPapp : ∀ (g' : R₁.R) (x : K), (g' : Ω) = imageOnBase Y x → P g' = Q₂ (imageInField Y x) := fun g' x h =>
    congrArg Q₂ (hincl _ x h)
  have hPt : IsCentredPoint R₁.R R₁.x P := by
    refine ⟨fun f => ⟨?_, fun h => ?_⟩, fun i f hf => ?_⟩
    · rw [hPn]; exact_mod_cast MonomialElements.nnnorm_le_one_of_mem_centerRing R₁ f.2
    · rw [hPn]; exact h
    · rw [hPn, hf]
  have hC₁K : X.C₁.R ≤ K.toSubalgebra := fun f hf => mem_of_mem_centerRing X.C₁ hf
  let π : X.C₁.R →ₐ[k] Ω := Q₃.comp ((imageHomToRange Y).comp (Subalgebra.inclusion hC₁K))
  have hπ : ∀ f : X.C₁.R, π f = Q₃ (imageInField Y ⟨f, mem_of_mem_centerRing X.C₁ f.2⟩) := fun f => rfl
  have hQg : ∀ (f : X.C₁.R) (g : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω)), (g : Ω) = f →
      imageOnEmptyAdjoin Y g = imageOnBase Y ⟨f, mem_of_mem_centerRing X.C₁ f.2⟩ := fun f g hg =>
    imageOnEmptyAdjoin_eq_embedding Y (IntermediateField.inclusion le_sup_left ⟨f, mem_of_mem_centerRing X.C₁ f.2⟩) g hg.symm
  let J : R₁.R := ⟨_, hdetR⟩
  have hPJ : e₁ ≤ ‖P J‖₊ := by
    have : ‖P J‖₊ = ‖(J : Ω)‖₊ := Subtype.ext (hPn J)
    rw [this]; exact hdet
  have hPJ1 : ‖P J‖₊ ≤ 1 := by
    have : ‖P J‖₊ = ‖(J : Ω)‖₊ := Subtype.ext (hPn J)
    rw [this]; exact MonomialElements.nnnorm_le_one_of_mem_centerRing R₁ hdetR
  obtain ⟨P', hP'π, hP'ζ, hP'1, hP'co⟩ := hBQ X Y 0 ![] (imageOnEmptyAdjoin Y) R₁
    (fun f hf => (hR₁ab f (MonomialElements.firstChart_centerRing_le_thirdChart X hf)).1) e d τ ν hdual hτ hν hτν
    (fun f hf hm => (hR₁ab f (MonomialElements.firstChart_centerRing_le_thirdChart X hf)).2 (MonomialElements.isMonomial_thirdChart_of_firstChart X hm)) hR₁u (fun i => Fin.elim0 i)
    (mem_centerRing_of_hasMonomialDenominators (imageOnEmptyAdjoin Y) (extension_apply_eq_of_apply_eq Y.Q (imageOnEmptyAdjoin Y) Y.Q_u (imageOnEmptyAdjoin_eq_embedding Y)) (fun i => Fin.elim0 i) hR₁den).1 (fun i => Fin.elim0 i) J rfl P hPt π
    ![Y.u] X.θ
    (hlt.elim fun θu h => ⟨θu, h.1, fun f g g' hg hg' => by
      rw [hπ, hPapp g' _ (hg'.trans (hQg f g hg))]; exact h.2 _ f.2⟩)
    (fun i f n g g' G G' hf hn hg hg' hG hG' => by
      rw [hπ, hPapp G _ (hG.trans (hQg f g hg)), hPapp G' _ (hG'.trans (hQg n g' hg'))]
      have h1 := hco i ⟨f, mem_of_mem_centerRing X.C₁ f.2⟩ ⟨n, mem_of_mem_centerRing X.C₁ n.2⟩ hf hn
      have h2 : ‖Q₂ (imageInField Y ⟨n, mem_of_mem_centerRing X.C₁ n.2⟩)‖ = ‖imageOnBase Y ⟨n, mem_of_mem_centerRing X.C₁ n.2⟩‖ := h₂ _
      rw [← NNReal.coe_le_coe]; push_cast
      rw [h2]; exact h1)
    (fun j G hG => by
      fin_cases j
      have hG' : (G : Ω) = Y.u := hG
      have : P G = Y.u := hu₂ _ hG'
      simp [this])
    (lt_sq_of_lt_pow_four_of_le X.θ_lt hPJ hPJ1)
  have hPJpos : 0 < ‖P J‖₊ := lt_of_lt_of_le he1p hPJ
  set δ' : ℝ≥0 := X.θ / ‖P J‖₊ with hδ'def
  have hNear : Desingularization.LogResolution.LocalUniformizationCharts.IsNear (normValuation Ω) R₁ ((Q₂.comp incL).comp (Subalgebra.inclusion hR₁L)) P' δ' := by
    refine ⟨?_, fun i f n hf hn => ?_⟩
    · obtain ⟨θu, h1, h2⟩ := hP'1
      refine ⟨θu.toNNReal, Real.toNNReal_lt_one.2 h1, fun f => ?_⟩
      rw [MonomialElements.normValuation_eq_nnnorm, ← NNReal.coe_le_coe, coe_nnnorm]; exact (h2 f).trans (Real.le_coe_toNNReal _)
    · rw [MonomialElements.normValuation_eq_nnnorm, MonomialElements.normValuation_eq_nnnorm]
      have := hP'co i f n hf hn
      rw [hδ'def, div_mul_eq_mul_div, le_div_iff₀ hPJpos]; exact this
  have hδe : δ' ≤ X.θ / e₁ := div_le_div_of_nonneg_left (by positivity) he1p hPJ
  have hδ' : δ' < R₁.infLogJacobianNorm ^ 2 := by
    calc δ' ≤ X.θ / e₁ := hδe
      _ = θ₀ ^ 2 := by rw [hθ₀def, NNReal.sq_sqrt]
      _ < R₁.infLogJacobianNorm ^ 2 := pow_lt_pow_left₀ hR₁e (by positivity) two_ne_zero
  have hiso : ∀ f : (imageOnEmptyAdjoin Y).fieldRange, normValuation Ω ((Q₂.comp incL) f) = normValuation Ω (f : Ω) := fun f => by
    rw [MonomialElements.normValuation_eq_nnnorm, MonomialElements.normValuation_eq_nnnorm, AlgHom.comp_apply]
    exact NNReal.eq (by rw [coe_nnnorm, coe_nnnorm, h₂, IntermediateField.coe_inclusion])
  obtain ⟨Q', hQ'P', hQ'b⟩ := hCor _ (imageOnEmptyAdjoin Y).fieldRange hE R₁ hR₁G hR₁L Ω (normValuation Ω) (Desingularization.LogResolution.ThickLocalUniformization.ValuationTransport.isCompleteValuation_nnnormValuation Ω) (Q₂.comp incL) P' δ' hiso hNear hδ'
  have hKL : ∀ x ∈ K, x ∈ adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω) := fun x hx =>
    (le_sup_left : adjoinTuple K ![Y.u] ≤ _) ((le_sup_left : K ≤ adjoinTuple K ![Y.u]) hx)
  have hag : Q' = Q₃.comp incL := by
    refine algHom_ext_of_eqOn_affineModel_gaussVariable hw Y hY B₁ hA₁ hA₁R Q' (Q₃.comp incL) (fun z x hx hz => ?_) (fun z hz => ?_)
    · have hxR : (x : Ω) ∈ X.C₁.R := by
        rw [← SetLike.mem_coe, hA₁R]; exact ⟨x, hx, 1, one_mem _, by simp, by simp⟩
      let g : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω) := ⟨(x : Ω), hKL x x.2⟩
      have hgQ : imageOnEmptyAdjoin Y g = imageOnBase Y x :=
        imageOnEmptyAdjoin_eq_embedding Y (IntermediateField.inclusion le_sup_left x) g (by rw [IntermediateField.coe_inclusion])
      have hzR : (z : Ω) ∈ R₁.R := by rw [hz, ← hgQ]; exact (hR₁ab g (MonomialElements.firstChart_centerRing_le_thirdChart X hxR)).1
      have h1 := hQ'P' ⟨z, hzR⟩
      have h2 := hP'π ⟨x, hxR⟩ g ⟨z, hzR⟩ rfl (hz.trans hgQ.symm)
      replace h1 : Q' z = P' ⟨z, hzR⟩ := h1
      rw [h1, h2, hπ]
      rw [AlgHom.comp_apply, hincl z x hz]
    · have huA : Y.u ∈ adjoinTuple K ![Y.u] := (le_sup_right : IntermediateField.adjoin k _ ≤ adjoinTuple K ![Y.u])
        (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)
      have huL : Y.u ∈ adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω) := (le_sup_left : adjoinTuple K ![Y.u] ≤ _) huA
      have huB : Y.u ∈ B₁ ⊔ Algebra.adjoin k (insert Y.u (range (![] : Fin 0 → Ω))) :=
        (le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin (Set.mem_insert _ _))
      have hzR : (z : Ω) ∈ R₁.R := by
        rw [hz]
        have : imageOnEmptyAdjoin Y ⟨Y.u, huL⟩ = Y.u := by rw [imageOnEmptyAdjoin_eq_embedding Y ⟨Y.u, huA⟩ _ rfl, Y.Q_u ⟨Y.u, huA⟩ rfl]
        have hm : imageOnEmptyAdjoin Y ⟨Y.u, huL⟩ ∈ R₁.R := hR₁den.1 ⟨⟨Y.u, huL⟩, huB, rfl⟩
        rw [this] at hm; exact hm
      have h1 := hQ'P' ⟨z, hzR⟩
      have h2 := hP'ζ 0 ⟨z, hzR⟩ (by show (z : Ω) = _; rw [Fin.cons_zero]; exact hz)
      replace h1 : Q' z = P' ⟨z, hzR⟩ := h1
      rw [h1, h2]
      rw [AlgHom.comp_apply, hu₃ (incL z) (by rw [IntermediateField.coe_inclusion]; exact hz)]; rfl
  have heR1 : R₁.infLogJacobianNorm ≤ 1 := (hEps _ _ hE R₁ hR₁G).1
  have heRp : 0 < R₁.infLogJacobianNorm := lt_of_le_of_lt (by positivity) hR₁e
  have hlt1 : δ' / R₁.infLogJacobianNorm < 1 := by
    rw [div_lt_one heRp]
    calc δ' < R₁.infLogJacobianNorm ^ 2 := hδ'
      _ ≤ R₁.infLogJacobianNorm ^ 1 := pow_le_pow_of_le_one (by positivity) heR1 (by norm_num)
      _ = R₁.infLogJacobianNorm := pow_one _
  refine ⟨((δ' / R₁.infLogJacobianNorm : ℝ≥0) : ℝ), by exact_mod_cast hlt1, fun f => ?_⟩
  have hfL : (f : Ω) ∈ (imageOnEmptyAdjoin Y).fieldRange := by rw [hLK]; exact f.2
  have hb := hQ'b ⟨f, hfL⟩
  rw [hag] at hb
  have e2 : incL ⟨f, hfL⟩ = f := Subtype.ext (by rw [IntermediateField.coe_inclusion])
  rw [MonomialElements.normValuation_eq_nnnorm, MonomialElements.normValuation_eq_nnnorm, AlgHom.comp_apply, AlgHom.comp_apply, e2] at hb
  have : ‖Q₃ f - Q₂ f‖₊ ≤ δ' / R₁.infLogJacobianNorm * ‖Q₂ f‖₊ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ heRp]; exact hb
  exact_mod_cast this

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
