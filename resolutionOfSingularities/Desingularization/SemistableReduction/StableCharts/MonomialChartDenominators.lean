import Desingularization.SemistableReduction.StableCharts.RestrictAdjoinEmpty
import Desingularization.SemistableReduction.ChartsOfValuations.EpsilonNearness
import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.CompatibleFamilyGroupLaw
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem restrictAdjoinEmpty_eq_restrictQ (Y : PushedEmbedding X) (f : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω)) (hf : (f : Ω) ∈ K) :
    restrictAdjoinEmpty Y f = restrictQ Y ⟨f, hf⟩ :=
  restrictAdjoinEmpty_eq_embedding_of_coe_eq Y (IntermediateField.inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]) ⟨(f : Ω), hf⟩) f
    (by rw [IntermediateField.coe_inclusion])

theorem mem_adjoinTuple_adjoinTuple_empty_of_mem (Y : PushedEmbedding X) {z : Ω} (hz : z ∈ K) : z ∈ adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω) :=
  (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω)) ((le_sup_left : K ≤ adjoinTuple K ![Y.u]) hz)

theorem restrictQ_mem_fieldRange_restrictAdjoinEmpty (Y : PushedEmbedding X) {z : Ω} (hz : z ∈ K) : restrictQ Y ⟨z, hz⟩ ∈ (restrictAdjoinEmpty Y).fieldRange :=
  AlgHom.mem_fieldRange.2 ⟨⟨z, mem_adjoinTuple_adjoinTuple_empty_of_mem Y hz⟩, restrictAdjoinEmpty_eq_restrictQ Y ⟨z, mem_adjoinTuple_adjoinTuple_empty_of_mem Y hz⟩ hz⟩

theorem parameter_mem_adjoinTuple (Y : PushedEmbedding X) : Y.u ∈ adjoinTuple K ![Y.u] :=
  (le_sup_right : IntermediateField.adjoin k _ ≤ adjoinTuple K ![Y.u]) (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)

theorem parameter_mem_fieldRange (Y : PushedEmbedding X) : Y.u ∈ (restrictAdjoinEmpty Y).fieldRange :=
  AlgHom.mem_fieldRange.2 ⟨⟨Y.u, (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω)) (parameter_mem_adjoinTuple Y)⟩,
    by rw [restrictAdjoinEmpty_eq_embedding_of_coe_eq Y ⟨Y.u, parameter_mem_adjoinTuple Y⟩ _ rfl, Y.Q_u ⟨Y.u, parameter_mem_adjoinTuple Y⟩ rfl]⟩

theorem parameter_ne_zero (Y : PushedEmbedding X) : Y.u ≠ 0 := by
  have h := Y.gauss.1 (Fin.castAdd (X.e + X.e) 0)
  rw [Fin.append_left, Fin.append_left] at h
  simp only [Matrix.cons_val_zero] at h
  have : ‖Y.u‖₊ = Y.ru := h
  intro h0; rw [h0, nnnorm_zero] at this; exact Y.ru_pos.ne this

theorem nnnorm_restrictQ_eq_one_of_norm_eq_one (Y : PushedEmbedding X) (hY : PushedEmbeddingSpec Y) {e : Ω} (he : e ∈ X.C₃.R) (heK : e ∈ K) (he1 : ‖e‖ = 1) :
    ‖restrictQ Y ⟨e, heK⟩‖₊ = 1 := by
  have := (norm_restrictQ_of_mem_thirdChart Y hY ⟨e, heK⟩ he).2.2
  have h2 : ‖restrictQ Y ⟨e, heK⟩‖ = 1 := by
    rw [← he1]; exact norm_eq_of_norm_sub_lt (by rw [he1]; exact this)
  exact Subtype.ext h2

theorem restrictQ_mem_localRing_of_generators (Y : PushedEmbedding X) (hY : PushedEmbeddingSpec Y) (R : MonomialChart (normValuation Ω) (restrictAdjoinEmpty Y).fieldRange) (B : Subalgebra k Ω)
    (hB : (X.C₃.R : Set Ω) = localizationSetAtCenter (normValuation Ω) B) (s : Finset Ω) (hs : Algebra.adjoin k (s : Set Ω) = B)
    (hsR : ∀ z ∈ s, ∀ hz : z ∈ K, restrictQ Y ⟨z, hz⟩ ∈ R.R) :
    ∀ f (hf : f ∈ X.C₃.R), restrictQ Y ⟨f, mem_of_mem_localRing X.C₃ hf⟩ ∈ R.R := by
  have hBR : ∀ z ∈ B, z ∈ X.C₃.R := fun z hz => by
    rw [← SetLike.mem_coe, hB]; exact ⟨z, hz, 1, one_mem _, by simp, by simp⟩
  let T : Subalgebra k Ω := (R.R.comap (restrictQ Y)).map K.val
  have hBT : B ≤ T := by
    rw [← hs]; refine Algebra.adjoin_le ?_
    intro z hz
    have hzK : z ∈ K := mem_of_mem_localRing X.C₃ (hBR z (by rw [← hs]; exact Algebra.subset_adjoin hz))
    exact ⟨⟨z, hzK⟩, hsR z hz hzK, rfl⟩
  have hBq : ∀ z (hz : z ∈ B), restrictQ Y ⟨z, mem_of_mem_localRing X.C₃ (hBR z hz)⟩ ∈ R.R := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hBT hz
    have : y = ⟨z, mem_of_mem_localRing X.C₃ (hBR z hz)⟩ := Subtype.ext hyz
    rw [← this]; exact hy
  intro f hf
  have hf' : f ∈ localizationSetAtCenter (normValuation Ω) B := by rw [← hB]; exact hf
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf'
  have hgK := mem_of_mem_localRing X.C₃ (hBR g hg)
  have hhK := mem_of_mem_localRing X.C₃ (hBR h hh)
  have hfe : (⟨g / h, mem_of_mem_localRing X.C₃ hf⟩ : K) = ⟨g, hgK⟩ / ⟨h, hhK⟩ := Subtype.ext (by simp)
  rw [hfe, map_div₀, div_eq_mul_inv]
  exact R.R.mul_mem (hBq g hg) (MonomialElements.inv_mem_localRing_of_nnnorm_eq_one R (hBq h hh)
    (nnnorm_restrictQ_eq_one_of_norm_eq_one Y hY (hBR h hh) hhK (norm_eq_one_of_normValuation_eq_one hh1)))

theorem exists_monomialChart_hasMonomialDenominatorsOver (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) (hEps : Desingularization.SemistableReduction.Charts.ExpNegEpsMonotoneTendstoOne k Ω (normValuation Ω))
    (Y : PushedEmbedding X) (hY : PushedEmbeddingSpec Y) (hE₁ : HasLocalMonomialization (normValuation Ω) (restrictAdjoinEmpty Y).fieldRange) (hF₁ : IsFullValuation (normValuation Ω) (restrictAdjoinEmpty Y).fieldRange)
    (A₁ : Subalgebra k Ω) (hA₁ : IsAffineModel (normValuation Ω) K A₁) (hA₁R : (X.C₁.R : Set Ω) = localizationSetAtCenter (normValuation Ω) A₁)
    (θ₀ : ℝ≥0) (hθ₀ : θ₀ < 1) :
    ∃ R₁ : MonomialChart (normValuation Ω) (restrictAdjoinEmpty Y).fieldRange,
      R₁.HasMonomialDenominatorsOver (((A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range (![] : Fin 0 → Ω)))).comap
        (adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω)).val).map (restrictAdjoinEmpty Y)) ∧
      (∀ f : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω), (f : Ω) ∈ X.C₃.R →
        restrictAdjoinEmpty Y f ∈ R₁.R ∧ (X.C₃.IsMonomial f → R₁.IsMonomial (restrictAdjoinEmpty Y f))) ∧
      R₁.IsMonomial Y.u ∧ θ₀ < R₁.infLogJacobianValuation := by
  classical
  obtain ⟨B, hBaff, hB⟩ := X.C₃.aff
  obtain ⟨s, hs⟩ := hBaff.1
  have hBR : ∀ z ∈ B, z ∈ X.C₃.R := fun z hz => by
    rw [← SetLike.mem_coe, hB]; exact ⟨z, hz, 1, one_mem _, by simp, by simp⟩
  have hsR3 : ∀ z ∈ s, z ∈ X.C₃.R := fun z hz => hBR z (by rw [← hs]; exact Algebra.subset_adjoin hz)
  have hsK : ∀ z ∈ s, z ∈ K := fun z hz => mem_of_mem_localRing X.C₃ (hsR3 z hz)
  let gq : Ω → Ω := fun z => if h : z ∈ K then restrictQ Y ⟨z, h⟩ else 0
  have hgq : ∀ z (h : z ∈ K), gq z = restrictQ Y ⟨z, h⟩ := fun z h => dif_pos h
  have hxK : ∀ l, X.C₃.x l ∈ K := fun l => mem_of_mem_localRing X.C₃ (X.C₃.x_mem l).1
  let Ψ : Finset Ω := ((s.image gq ∪ Finset.univ.image (fun l => gq (X.C₃.x l))) ∪ {Y.u}).filter (· ≠ 0)
  have hΨ : ∀ ψ ∈ Ψ, ψ ∈ (restrictAdjoinEmpty Y).fieldRange ∧ ψ ≠ 0 := by
    intro ψ hψ
    simp only [Ψ, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
      Finset.mem_univ, true_and] at hψ
    refine ⟨?_, hψ.2⟩
    rcases hψ.1 with (⟨z, hz, rfl⟩ | ⟨l, rfl⟩) | rfl
    · rw [hgq z (hsK z hz)]; exact restrictQ_mem_fieldRange_restrictAdjoinEmpty Y _
    · rw [hgq _ (hxK l)]; exact restrictQ_mem_fieldRange_restrictAdjoinEmpty Y _
    · exact parameter_mem_fieldRange Y
  obtain ⟨R, hRA, hRS⟩ := hE₁ _ (isAffineModel_map_restrictAdjoinEmpty hw Y hY A₁ hA₁ hA₁R) Ψ hΨ
  have hsR : ∀ z ∈ s, ∀ hz : z ∈ K, restrictQ Y ⟨z, hz⟩ ∈ R.R := by
    intro z hz hzK
    by_cases h0 : restrictQ Y ⟨z, hzK⟩ = 0
    · rw [h0]; exact zero_mem _
    · have hin : restrictQ Y ⟨z, hzK⟩ ∈ Ψ := by
        simp only [Ψ, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
        exact ⟨Or.inl (Or.inl ⟨z, hz, hgq z hzK⟩), h0⟩
      refine (hRS _ hin).2.1 ?_
      have := (norm_restrictQ_of_mem_thirdChart Y hY ⟨z, hzK⟩ (hsR3 z hz)).1
      change ‖restrictQ Y ⟨z, hzK⟩‖₊ ≤ 1; exact_mod_cast this
  have hxM : ∀ l, R.IsMonomial (restrictQ Y ⟨X.C₃.x l, hxK l⟩) := by
    intro l
    have hne : restrictQ Y ⟨X.C₃.x l, hxK l⟩ ≠ 0 := by
      intro h0
      have := hY.2.1 l (IntermediateField.inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]) ⟨X.C₃.x l, hxK l⟩) rfl
      change ‖restrictQ Y ⟨X.C₃.x l, hxK l⟩‖ = _ at this
      rw [h0, norm_zero] at this
      exact MonomialElements.monomialCoordinates_ne_zero X.C₃ l (norm_eq_zero.1 this.symm)
    have hin : restrictQ Y ⟨X.C₃.x l, hxK l⟩ ∈ Ψ := by
      simp only [Ψ, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
        Finset.mem_univ, true_and]
      exact ⟨Or.inl (Or.inr ⟨l, hgq _ (hxK l)⟩), hne⟩
    exact (hRS _ hin).1
  have huM : R.IsMonomial Y.u := (hRS Y.u (by simp [Ψ, parameter_ne_zero Y])).1
  have hRq := restrictQ_mem_localRing_of_generators Y hY R B hB s hs hsR
  obtain ⟨R₁, hLE, hθ⟩ := (hEps _ hE₁ R).2.2.2 hF₁ θ₀ hθ₀
  refine ⟨R₁, hRA.of_isDominatedBy hLE, fun f hf => ?_, MonomialElements.isMonomial_of_isDominatedBy hLE huM, hθ⟩
  have hfK := mem_of_mem_localRing X.C₃ hf
  rw [restrictAdjoinEmpty_eq_restrictQ Y f hfK]
  refine ⟨hLE.1.1 (hRq _ hf), fun hM => MonomialElements.isMonomial_of_isDominatedBy hLE ?_⟩
  obtain ⟨e, he, he1, m, hm⟩ := hM
  have heK := mem_of_mem_localRing X.C₃ he
  have hfe : (⟨(f : Ω), hfK⟩ : K) = ⟨e, heK⟩ * ∏ l, (⟨X.C₃.x l, hxK l⟩ : K) ^ m l :=
    Subtype.ext (by show (f : Ω) = _; rw [hm]; push_cast; rfl)
  rw [hfe, map_mul, map_prod]
  refine MonomialElements.isMonomial_mul R (MonomialElements.isMonomial_of_nnnorm_eq_one R (hRq e he) (nnnorm_restrictQ_eq_one_of_norm_eq_one Y hY he heK (norm_eq_one_of_normValuation_eq_one he1)))
    (MonomialElements.isMonomial_prod R _ _ fun l _ => ?_)
  rw [map_zpow₀]; exact MonomialElements.isMonomial_zpow R (hxM l) _

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.CompatibleFamilyGroupLaw
