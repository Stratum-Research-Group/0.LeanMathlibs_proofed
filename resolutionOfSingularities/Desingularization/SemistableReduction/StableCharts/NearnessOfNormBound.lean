import Desingularization.SemistableReduction.StableCharts.ImageAlgHom
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.CompatibleFamilyGroupLaw
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem isNear_of_norm_sub_le [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1)
    (hEps : Desingularization.SemistableReduction.Charts.ExpNegEpsMonotoneTendstoOne k Ω (normValuation Ω)) (hCor : Desingularization.SemistableReduction.Charts.ExistsLiftOfNearPoint k Ω (normValuation Ω))
    (hJ : JacobianBoundAt p K a FF ℓA) (hBQ : BallLemmaAcrossValuationsAt p K a FF ℓA)
    (Y : PushedEmbedding X) (hY : PushedEmbeddingSpec Y) (hE₁ : HasLocalMonomialization (normValuation Ω) Y.Q.fieldRange) (hF₁ : IsFullValuation (normValuation Ω) Y.Q.fieldRange)
    (Q₂ Q₃ : Y.Q.fieldRange →ₐ[k] Ω) (h₂ : ∀ z, ‖Q₂ z‖ = ‖(z : Ω)‖)
    (hu₂ : ∀ z : Y.Q.fieldRange, (z : Ω) = Y.u → Q₂ z = Y.u)
    (hu₃ : ∀ z : Y.Q.fieldRange, (z : Ω) = Y.u → Q₃ z = Y.u)
    (hlt : ∀ x : K, (x : Ω) ∈ X.C₁.R → ‖Q₃ (imageInFieldRange Y x) - Q₂ (imageInFieldRange Y x)‖ < 1)
    (hco : ∀ i (x ν : K), (x : Ω) = X.C₁.coordinates i → (ν : Ω) = X.C₁.logNormalizer i →
      ‖Q₃ (imageInFieldRange Y x) - Q₂ (imageInFieldRange Y x)‖ ≤ X.θ * ‖restrictQ Y ν‖) :
    IsNear Q₂ Q₃ := by
  classical
  have hLK : (restrictAdjoinEmpty Y).fieldRange = Y.Q.fieldRange := fieldRange_restrictAdjoinEmpty Y
  have hE : HasLocalMonomialization (normValuation Ω) (restrictAdjoinEmpty Y).fieldRange := by rw [hLK]; exact hE₁
  have hF : IsFullValuation (normValuation Ω) (restrictAdjoinEmpty Y).fieldRange := by rw [hLK]; exact hF₁
  let incL : (restrictAdjoinEmpty Y).fieldRange →ₐ[k] Y.Q.fieldRange := IntermediateField.inclusion hLK.le
  have hincl : ∀ (z : (restrictAdjoinEmpty Y).fieldRange) (x : K), (z : Ω) = restrictQ Y x → incL z = imageInFieldRange Y x := fun z x h =>
    Subtype.ext (by rw [IntermediateField.coe_inclusion]; exact h)
  obtain ⟨B₁, hA₁, hA₁R⟩ := X.C₁.aff
  obtain ⟨R₀, hR₀den, hR₀ab, hR₀u, -⟩ := exists_monomialChart_hasMonomialDenominatorsOver hw hEps Y hY hE hF B₁ hA₁ hA₁R 0 zero_lt_one
  obtain ⟨e0, d0, τ0, ν0, -, -, -, -, hdet0, hdetR0, -⟩ := hJ X Y 0 ![] ![] (fun i => Fin.elim0 i)
    (isGaussTuple_empty _ _) (restrictAdjoinEmpty Y) (restrictAdjoinEmpty_eq_embedding_of_coe_eq Y) (fun i => Fin.elim0 i) R₀ hR₀ab hR₀u (fun i => Fin.elim0 i)
    B₁ hA₁ hA₁R hR₀den
  have he1 : X.C₁.infLogJacobianValuation ≤ 1 := hdet0.trans (MonomialElements.nnnorm_le_one_of_mem_localRing R₀ hdetR0)
  have he1p : 0 < X.C₁.infLogJacobianValuation := pos_of_lt_pow_four X.θ_lt
  set e₁ := X.C₁.infLogJacobianValuation with he₁def
  have hθe : X.θ / e₁ < 1 := by
    rw [div_lt_one he1p]
    calc X.θ < e₁ ^ 4 := X.θ_lt
      _ ≤ e₁ ^ 1 := pow_le_pow_of_le_one (by positivity) he1 (by norm_num)
      _ = e₁ := pow_one _
  set θ₀ := NNReal.sqrt (X.θ / e₁) with hθ₀def
  have hθ₀ : θ₀ < 1 := by
    rw [hθ₀def, ← NNReal.sqrt_one]; exact NNReal.sqrt_lt_sqrt.2 hθe
  obtain ⟨R₁, hR₁den, hR₁ab, hR₁u, hR₁e⟩ := exists_monomialChart_hasMonomialDenominatorsOver hw hEps Y hY hE hF B₁ hA₁ hA₁R θ₀ hθ₀
  obtain ⟨e, d, τ, ν, hdual, hτ, hν, hτν, hdet, hdetR, hdetM⟩ := hJ X Y 0 ![] ![] (fun i => Fin.elim0 i)
    (isGaussTuple_empty _ _) (restrictAdjoinEmpty Y) (restrictAdjoinEmpty_eq_embedding_of_coe_eq Y) (fun i => Fin.elim0 i) R₁ hR₁ab hR₁u (fun i => Fin.elim0 i)
    B₁ hA₁ hA₁R hR₁den
  have hR₁L : R₁.R ≤ (restrictAdjoinEmpty Y).fieldRange.toSubalgebra := fun f hf => MonomialElements.mem_of_mem_localRing R₁ hf
  let P : R₁.R →ₐ[k] Ω := (Q₂.comp incL).comp (Subalgebra.inclusion hR₁L)
  have hPn : ∀ f : R₁.R, ‖P f‖ = ‖(f : Ω)‖ := fun f => h₂ _
  have hPapp : ∀ (g' : R₁.R) (x : K), (g' : Ω) = restrictQ Y x → P g' = Q₂ (imageInFieldRange Y x) := fun g' x h =>
    congrArg Q₂ (hincl _ x h)
  have hPt : IsCentredPoint R₁.R R₁.x P := by
    refine ⟨fun f => ⟨?_, fun h => ?_⟩, fun i f hf => ?_⟩
    · rw [hPn]; exact_mod_cast MonomialElements.nnnorm_le_one_of_mem_localRing R₁ f.2
    · rw [hPn]; exact h
    · rw [hPn, hf]
  have hC₁K : X.C₁.R ≤ K.toSubalgebra := fun f hf => mem_of_mem_localRing X.C₁ hf
  let π : X.C₁.R →ₐ[k] Ω := Q₃.comp ((imageAlgHom Y).comp (Subalgebra.inclusion hC₁K))
  have hπ : ∀ f : X.C₁.R, π f = Q₃ (imageInFieldRange Y ⟨f, mem_of_mem_localRing X.C₁ f.2⟩) := fun f => rfl
  have hQg : ∀ (f : X.C₁.R) (g : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω)), (g : Ω) = f →
      restrictAdjoinEmpty Y g = restrictQ Y ⟨f, mem_of_mem_localRing X.C₁ f.2⟩ := fun f g hg =>
    restrictAdjoinEmpty_eq_embedding_of_coe_eq Y (IntermediateField.inclusion le_sup_left ⟨f, mem_of_mem_localRing X.C₁ f.2⟩) g hg.symm
  let J : R₁.R := ⟨_, hdetR⟩
  have hPJ : e₁ ≤ ‖P J‖₊ := by
    have : ‖P J‖₊ = ‖(J : Ω)‖₊ := Subtype.ext (hPn J)
    rw [this]; exact hdet
  have hPJ1 : ‖P J‖₊ ≤ 1 := by
    have : ‖P J‖₊ = ‖(J : Ω)‖₊ := Subtype.ext (hPn J)
    rw [this]; exact MonomialElements.nnnorm_le_one_of_mem_localRing R₁ hdetR
  obtain ⟨P', hP'π, hP'ζ, hP'1, hP'co⟩ := hBQ X Y 0 ![] (restrictAdjoinEmpty Y) R₁
    (fun f hf => (hR₁ab f (MonomialElements.firstChart_localRing_le_thirdChart_localRing X hf)).1) e d τ ν hdual hτ hν hτν
    (fun f hf hm => (hR₁ab f (MonomialElements.firstChart_localRing_le_thirdChart_localRing X hf)).2 (MonomialElements.isMonomial_thirdChart_of_isMonomial_firstChart X hm)) hR₁u (fun i => Fin.elim0 i) J rfl P hPt π
    ![Y.u] X.θ
    (fun f g g' hg hg' => by
      rw [hπ, hPapp g' _ (hg'.trans (hQg f g hg))]; exact hlt _ f.2)
    (fun i f n g g' G G' hf hn hg hg' hG hG' => by
      rw [hπ, hPapp G _ (hG.trans (hQg f g hg)), hPapp G' _ (hG'.trans (hQg n g' hg'))]
      have h1 := hco i ⟨f, mem_of_mem_localRing X.C₁ f.2⟩ ⟨n, mem_of_mem_localRing X.C₁ n.2⟩ hf hn
      have h2 : ‖Q₂ (imageInFieldRange Y ⟨n, mem_of_mem_localRing X.C₁ n.2⟩)‖ = ‖restrictQ Y ⟨n, mem_of_mem_localRing X.C₁ n.2⟩‖ := h₂ _
      rw [← NNReal.coe_le_coe]; push_cast
      rw [h2]; exact h1)
    (fun j G hG => by
      fin_cases j
      have hG' : (G : Ω) = Y.u := hG
      have : P G = Y.u := hu₂ _ hG'
      simp [this])
    (lt_sq_of_lt_pow_four X.θ_lt hPJ hPJ1)
  have hPJpos : 0 < ‖P J‖₊ := lt_of_lt_of_le he1p hPJ
  set δ' : ℝ≥0 := X.θ / ‖P J‖₊ with hδ'def
  have hNear : Desingularization.SemistableReduction.Charts.IsNear (normValuation Ω) R₁ ((Q₂.comp incL).comp (Subalgebra.inclusion hR₁L)) P' δ' := by
    refine ⟨fun f => ?_, fun i f n hf hn => ?_⟩
    · rw [MonomialElements.normValuation_eq_nnnorm, ← NNReal.coe_lt_coe, coe_nnnorm]; exact hP'1 f
    · rw [MonomialElements.normValuation_eq_nnnorm, MonomialElements.normValuation_eq_nnnorm]
      have := hP'co i f n hf hn
      rw [hδ'def, div_mul_eq_mul_div, le_div_iff₀ hPJpos]; exact this
  have hδe : δ' ≤ X.θ / e₁ := div_le_div_of_nonneg_left (by positivity) he1p hPJ
  have hδ' : δ' < R₁.infLogJacobianValuation ^ 2 := by
    calc δ' ≤ X.θ / e₁ := hδe
      _ = θ₀ ^ 2 := by rw [hθ₀def, NNReal.sq_sqrt]
      _ < R₁.infLogJacobianValuation ^ 2 := pow_lt_pow_left₀ hR₁e (by positivity) two_ne_zero
  have hiso : ∀ f : (restrictAdjoinEmpty Y).fieldRange, normValuation Ω ((Q₂.comp incL) f) = normValuation Ω (f : Ω) := fun f => by
    rw [MonomialElements.normValuation_eq_nnnorm, MonomialElements.normValuation_eq_nnnorm, AlgHom.comp_apply]
    exact NNReal.eq (by rw [coe_nnnorm, coe_nnnorm, h₂, IntermediateField.coe_inclusion])
  obtain ⟨Q', hQ'P', hQ'b⟩ := hCor (restrictAdjoinEmpty Y).fieldRange hE R₁ hR₁L Ω (normValuation Ω) (Q₂.comp incL) P' δ' hiso hNear hδ'
  have hKL : ∀ x ∈ K, x ∈ adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω) := fun x hx =>
    (le_sup_left : adjoinTuple K ![Y.u] ≤ _) ((le_sup_left : K ≤ adjoinTuple K ![Y.u]) hx)
  have hag : Q' = Q₃.comp incL := by
    refine algHom_ext_fieldRange_restrictAdjoinEmpty hw Y hY B₁ hA₁ hA₁R Q' (Q₃.comp incL) (fun z x hx hz => ?_) (fun z hz => ?_)
    · have hxR : (x : Ω) ∈ X.C₁.R := by
        rw [← SetLike.mem_coe, hA₁R]; exact ⟨x, hx, 1, one_mem _, by simp, by simp⟩
      let g : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω) := ⟨(x : Ω), hKL x x.2⟩
      have hgQ : restrictAdjoinEmpty Y g = restrictQ Y x :=
        restrictAdjoinEmpty_eq_embedding_of_coe_eq Y (IntermediateField.inclusion le_sup_left x) g (by rw [IntermediateField.coe_inclusion])
      have hzR : (z : Ω) ∈ R₁.R := by rw [hz, ← hgQ]; exact (hR₁ab g (MonomialElements.firstChart_localRing_le_thirdChart_localRing X hxR)).1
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
        have : restrictAdjoinEmpty Y ⟨Y.u, huL⟩ = Y.u := by rw [restrictAdjoinEmpty_eq_embedding_of_coe_eq Y ⟨Y.u, huA⟩ _ rfl, Y.Q_u ⟨Y.u, huA⟩ rfl]
        have hm : restrictAdjoinEmpty Y ⟨Y.u, huL⟩ ∈ R₁.R := hR₁den.1 ⟨⟨Y.u, huL⟩, huB, rfl⟩
        rw [this] at hm; exact hm
      have h1 := hQ'P' ⟨z, hzR⟩
      have h2 := hP'ζ 0 ⟨z, hzR⟩ (by show (z : Ω) = _; rw [Fin.cons_zero]; exact hz)
      replace h1 : Q' z = P' ⟨z, hzR⟩ := h1
      rw [h1, h2]
      rw [AlgHom.comp_apply, hu₃ (incL z) (by rw [IntermediateField.coe_inclusion]; exact hz)]; rfl
  have heR1 : R₁.infLogJacobianValuation ≤ 1 := (hEps _ hE R₁).1
  have heRp : 0 < R₁.infLogJacobianValuation := lt_of_le_of_lt (by positivity) hR₁e
  have hlt1 : δ' / R₁.infLogJacobianValuation < 1 := by
    rw [div_lt_one heRp]
    calc δ' < R₁.infLogJacobianValuation ^ 2 := hδ'
      _ ≤ R₁.infLogJacobianValuation ^ 1 := pow_le_pow_of_le_one (by positivity) heR1 (by norm_num)
      _ = R₁.infLogJacobianValuation := pow_one _
  refine ⟨((δ' / R₁.infLogJacobianValuation : ℝ≥0) : ℝ), by exact_mod_cast hlt1, fun f => ?_⟩
  have hfL : (f : Ω) ∈ (restrictAdjoinEmpty Y).fieldRange := by rw [hLK]; exact f.2
  have hb := hQ'b ⟨f, hfL⟩
  rw [hag] at hb
  have e2 : incL ⟨f, hfL⟩ = f := Subtype.ext (by rw [IntermediateField.coe_inclusion])
  rw [MonomialElements.normValuation_eq_nnnorm, MonomialElements.normValuation_eq_nnnorm, AlgHom.comp_apply, AlgHom.comp_apply, e2] at hb
  have : ‖Q₃ f - Q₂ f‖₊ ≤ δ' / R₁.infLogJacobianValuation * ‖Q₂ f‖₊ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ heRp]; exact hb
  exact_mod_cast this

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.CompatibleFamilyGroupLaw
