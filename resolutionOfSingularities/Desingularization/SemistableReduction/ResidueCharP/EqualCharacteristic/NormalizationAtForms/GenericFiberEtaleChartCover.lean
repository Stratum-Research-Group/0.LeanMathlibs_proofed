import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.HorizontalPoints
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FormModelFrame
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.AdjoinLevelGenerators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EtaleChartDescentLargeLevels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EtaleChartDescentToLevel
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LogChartNearGoodPoint
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

private theorem inclusion_finsuppProd_pow (L : FunctionFieldForm g K) {ι : Type*} (f : ι → L.FormField) (μ : ι →₀ ℕ) :
    L.incl (μ.prod fun i n => f i ^ n) = μ.prod fun i n => (L.incl ∘ f) i ^ n := by
  simp only [Finsupp.prod, map_prod, map_pow, Function.comp_apply]

private theorem linearIndependent_subfield_of_linearIndependent_inclusion (L : FunctionFieldForm g K) {ι : Type*} (f : ι → L.FormField)
    (h : LinearIndependent g.Eb (L.incl ∘ f)) : LinearIndependent L.E f := by
  classical
  rw [linearIndependent_iff'] at h ⊢
  intro s c hs i hi
  have h1 := congrArg L.incl hs
  rw [map_sum, map_zero] at h1
  have h2 : ∑ j ∈ s, ((c j : L.E) : g.Eb) • (L.incl ∘ f) j = 0 := by
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, L.compat]
    rfl
  have h3 := h s (fun j => ((c j : L.E) : g.Eb)) h2 i hi
  exact Subtype.ext h3

theorem isLogChart_of_isEtaleInclusion_of_linearIndependent (L : FunctionFieldForm g K) {c d : ℕ} (ys : Fin c → L.FormField) (Ws : Fin d → L.FormField) (A : Subalgebra L.valuation.integer L.FormField)
    (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (h : levelAdjoinBaseField L ys Ws ≤ A) (het : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsEtaleInclusion (levelAdjoinBaseField L ys Ws) A h)
    (hind : LinearIndependent g.Eb
      (fun μ : (Fin c ⊕ Fin d) →₀ ℕ => μ.prod fun i n => Sum.elim (L.incl ∘ ys) (L.incl ∘ Ws) i ^ n)) :
    IsLogChart L A := by
  classical
  let σ : Fin (c + d) ⊕ Fin 0 ≃ Fin c ⊕ Fin d := (Equiv.sumEmpty _ _).trans finSumFinEquiv.symm
  let z : Fin (c + d) → L.FormField := fun i => Sum.elim ys Ws (finSumFinEquiv.symm i)
  let t : Fin 0 → Fin 0 → g.Ebˣ := Fin.elim0
  let e : Fin 0 → L.FormFieldˣ := Fin.elim0
  have hterm : ∀ q : L.E × (Fin 0 → ℤ), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q = algebraMap L.E L.FormField q.1 := by
    intro q; simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm]
  have hmon : ∀ q : L.E × (Fin 0 → ℤ), q ∈ polytopeMonoid L.toDiscreteSubfieldOver t := by
    intro q; simp [polytopeMonoid, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid]
  have hz : ∀ i, z i ∈ Set.range ys ∪ Set.range Ws := by
    intro i
    simp only [z]
    rcases finSumFinEquiv.symm i with a | a
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨a, rfl⟩
  have hP : logChartAlgebra L t e z = levelAdjoinBaseField L ys Ws := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro f ((⟨q, -, rfl⟩ | ⟨i, rfl⟩) | ⟨i, -⟩)
      · rw [hterm]; exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨q.1, rfl⟩))
      · rcases hz i with hi | hi
        · exact Algebra.subset_adjoin (Or.inl (Or.inr hi))
        · exact Algebra.subset_adjoin (Or.inr hi)
      · exact i.elim0
    · refine Algebra.adjoin_le ?_
      rintro f ((⟨a, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨(a, 0), hmon _, by rw [hterm]⟩))
      · refine Algebra.subset_adjoin (Or.inl (Or.inr ⟨finSumFinEquiv (Sum.inl i), ?_⟩))
        simp [z]
      · refine Algebra.subset_adjoin (Or.inl (Or.inr ⟨finSumFinEquiv (Sum.inr i), ?_⟩))
        simp [z]
  have key : ∀ (P P' : Subalgebra L.valuation.integer L.FormField) (_ : P = P') (h' : P' ≤ A), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsEtaleInclusion P' A h' →
      ∃ h'' : P ≤ A, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsEtaleInclusion P A h'' := by
    rintro P _ rfl h' he; exact ⟨h', he⟩
  refine ⟨0, c + d, 0, t, e, z, hA, fun _ => rfl, key _ _ hP h het, ?_⟩
  let w : ((Fin c ⊕ Fin d) →₀ ℕ) → L.FormField := fun μ => μ.prod fun i n => Sum.elim ys Ws i ^ n
  have hw : LinearIndependent L.E w := by
    refine linearIndependent_subfield_of_linearIndependent_inclusion L w ?_
    convert hind using 1
    funext μ
    simp only [Function.comp_apply, w]
    rw [inclusion_finsuppProd_pow L (Sum.elim ys Ws) μ, Sum.comp_elim]
  let φ : (Fin 0 → ℤ) × ((Fin (c + d) ⊕ Fin 0) →₀ ℕ) → ((Fin c ⊕ Fin d) →₀ ℕ) := fun q => q.2.equivMapDomain σ
  have hφ : Function.Injective φ := by
    rintro ⟨a, μ⟩ ⟨b, ν⟩ hab
    have h1 : a = b := funext fun i => i.elim0
    have h2 : μ = ν := by
      ext i
      have := DFunLike.congr_fun hab (σ i)
      simpa [φ, Finsupp.equivMapDomain_apply] using this
    rw [h1, h2]
  have hcomp := hw.comp φ hφ
  unfold Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent
  convert hcomp using 1
  funext q
  simp only [Function.comp_apply, w, φ]
  rw [Finsupp.prod_equivMapDomain]
  have hm : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e q.1 = 1 := by simp [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial]
  rw [hm, one_mul]
  refine Finsupp.prod_congr fun a _ => ?_
  rcases a with a | a
  · simp [σ, z]
  · exact a.elim0

private theorem exists_away_genericFiberEtaleChart_cover_of_isAffineChart {j : ℕ} (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j) (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hGC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint g.vE)
    (hπ : ∀ R ∈ F.X, F.π R = groundConstantIdealOnBase g K R)
    {A : Subalgebra g.vE.integer K} (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hsub : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ F.X) :
    ∃ Γ : Finset K, (∀ s ∈ Γ, s ∈ A ∧ s ≠ 0 ∧ ∃ (c d : ℕ) (y : Fin c → K) (W : Fin d → K), IsEtaleChartOverPolynomial (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A s) c d y W) ∧
      ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, ¬ IsVertical g R → ∃ s ∈ Γ, R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A s) := by
  classical
  have hπ0 : algebraMap g.Eb K g.π ≠ 0 := (map_ne_zero _).2 g.π_ne
  let πA : A := ⟨algebraMap g.Eb K g.π, algebraMap_valuedField_mem_subalgebra_of_valuation_le_one A g.π_lt.le⟩
  let Γ₀ : Set A := {s | ∃ (c d : ℕ) (y : Fin c → K) (W : Fin d → K), IsEtaleChartOverPolynomial (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A (s : K)) c d y W}
  have hAle : ∀ P : Ideal A, A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A P := fun P x hx => Algebra.subset_adjoin (Or.inl hx)
  have hN : ∃ N : ℕ, πA ^ N ∈ Ideal.span Γ₀ := by
    by_contra hcon
    have hdis : Disjoint ((Ideal.span Γ₀ : Ideal A) : Set A) (Submonoid.powers πA : Set A) := by
      rw [Set.disjoint_left]
      rintro _ hx ⟨N, rfl⟩
      exact hcon ⟨N, hx⟩
    obtain ⟨P, hP, hle, hPd⟩ := Ideal.exists_le_prime_disjoint _ _ hdis
    have hπP : πA ∉ P := fun h => Set.disjoint_left.1 hPd h (Submonoid.mem_powers πA)
    have hR : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A P ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A := ⟨P, hP, rfl⟩
    have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A P) (algebraMap g.Eb K g.π) := ⟨hAle P πA.2, hπ0, inv_mem_localizationAt_rankOneBase hπP⟩
    have h1 : (1 : K) ∈ F.π (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A P) := by
      rw [hπ _ (hsub hR)]
      refine Submodule.mem_span_singleton.2 ⟨⟨_, hU.2.2⟩, ?_⟩
      show (algebraMap g.Eb K g.π)⁻¹ * algebraMap g.Eb K g.π = 1
      exact inv_mul_cancel₀ hπ0
    obtain ⟨s, hs, hUs, hch⟩ := exists_away_isEtaleChartOverPolynomial hGC hA hR (fun R' hR' => hπ R' (hsub hR')) (F.reg _ (hsub hR) h1) hU
    have hsP : (⟨s, hs⟩ : A) ∈ P := hle (Ideal.subset_span hch)
    exact (mem_nonunitsIn_localizationAt_of_mul_mem_rankOneBase hP hUs.1 (a := ⟨s, hs⟩) (b := 1) (fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h)) hsP (by simp)).2 hUs
  obtain ⟨N, hN⟩ := hN
  obtain ⟨T, hTΓ, hMemSpanFinite⟩ := Submodule.mem_span_finite_of_mem_span hN
  refine ⟨(T.image Subtype.val).filter (fun s => s ≠ 0), ?_, ?_⟩
  · intro s hs
    obtain ⟨hs, hs0⟩ := Finset.mem_filter.1 hs
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hs
    exact ⟨s'.2, hs0, hTΓ hs'⟩
  · rintro _ ⟨P, hP, rfl⟩ hV
    have hπP : πA ∉ P := by
      intro h
      exact hV (mem_nonunitsIn_localizationAt_of_mul_mem_rankOneBase hP (hAle P πA.2) (a := πA) (b := 1) (fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h)) h (by simp [πA]))
    have hex : ∃ s ∈ T, s ∉ P := by
      by_contra hcon
      push Not at hcon
      have : Submodule.span A (T : Set A) ≤ P := Submodule.span_le.2 fun s hs => hcon s hs
      exact hπP (hP.mem_of_pow_mem N (this hMemSpanFinite))
    obtain ⟨s, hsT, hsP⟩ := hex
    have hs0 : (s : K) ≠ 0 := by
      intro h0
      exact hsP (by rw [show s = 0 from Subtype.ext h0]; exact P.zero_mem)
    refine ⟨s, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hsT, hs0⟩, ?_⟩
    rw [(hB.away_chart hA s.2 hs0).2]
    exact ⟨⟨P, hP, rfl⟩, hAle P s.2, hs0, inv_mem_localizationAt_rankOneBase hsP⟩

theorem exists_genericFiberEtaleChart_cover_not_isVertical {j : ℕ} (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j) (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hGC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint g.vE)
    (hπ : ∀ R ∈ F.X, F.π R = groundConstantIdealOnBase g K R) :
    ∃ (n : ℕ) (B : Fin n → Subalgebra g.vE.integer K) (c d : Fin n → ℕ) (y : ∀ k, Fin (c k) → K) (W : ∀ k, Fin (d k) → K),
      (∀ k, IsEtaleChartOverPolynomial (B k) (c k) (d k) (y k) (W k)) ∧ (∀ k, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (B k) ⊆ F.X) ∧
      ∀ R ∈ F.X, ¬ IsVertical g R → ∃ k, R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (B k) := by
  classical
  obtain ⟨s₀, hfin, _, hch, hcov⟩ := F.var.1
  have hsub : ∀ A ∈ s₀, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ F.X := fun A hA => by
    rw [hcov]; exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) hA
  have h1 : ∀ A : Subalgebra g.vE.integer K, ∃ Γ : Finset K, A ∈ s₀ →
      ((∀ s ∈ Γ, s ∈ A ∧ s ≠ 0 ∧ ∃ (c d : ℕ) (y : Fin c → K) (W : Fin d → K), IsEtaleChartOverPolynomial (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A s) c d y W) ∧
      ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, ¬ IsVertical g R → ∃ s ∈ Γ, R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A s)) := by
    intro A
    by_cases hA : A ∈ s₀
    · obtain ⟨Γ, hΓ⟩ := exists_away_genericFiberEtaleChart_cover_of_isAffineChart F hB hGC hπ (hch A hA) (hsub A hA)
      exact ⟨Γ, fun _ => hΓ⟩
    · exact ⟨∅, fun h => absurd h hA⟩
  choose Γ hΓ using h1
  let I : Finset (Subalgebra g.vE.integer K × K) := hfin.toFinset.biUnion fun A => (Γ A).image fun s => (A, s)
  have hI : ∀ q ∈ I, q.1 ∈ s₀ ∧ q.2 ∈ Γ q.1 := by
    intro q hq
    obtain ⟨A, hA, hq⟩ := Finset.mem_biUnion.1 hq
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨hfin.mem_toFinset.1 hA, hs⟩
  let e := I.equivFin
  have h2 : ∀ k : Fin I.card, ∃ (c d : ℕ) (y : Fin c → K) (W : Fin d → K),
      IsEtaleChartOverPolynomial (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (e.symm k).1.1 (e.symm k).1.2) c d y W := fun k =>
    ((hΓ _ (hI _ (e.symm k).2).1).1 _ (hI _ (e.symm k).2).2).2.2
  choose c d y W hW using h2
  refine ⟨I.card, fun k => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (e.symm k).1.1 (e.symm k).1.2, c, d, y, W, hW, ?_, ?_⟩
  · intro k
    have hq := hI _ (e.symm k).2
    obtain ⟨hsA, hs0, -⟩ := (hΓ _ hq.1).1 _ hq.2
    intro R hR
    rw [(hB.away_chart (hch _ hq.1) hsA hs0).2] at hR
    exact hsub _ hq.1 hR.1
  intro R hR hV
  rw [hcov] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  obtain ⟨s, hs, hRs⟩ := (hΓ A hA).2 R hRA hV
  have hq : (A, s) ∈ I := Finset.mem_biUnion.2 ⟨A, hfin.mem_toFinset.2 hA, Finset.mem_image_of_mem _ hs⟩
  refine ⟨e ⟨(A, s), hq⟩, ?_⟩
  show R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (e.symm (e ⟨(A, s), hq⟩)).1.1 (e.symm (e ⟨(A, s), hq⟩)).1.2)
  rw [e.symm_apply_apply]
  exact hRs

theorem eventually_adjoin_isLogChart_of_genericFiberEtaleChart (B : Subalgebra g.vE.integer K) (c d : ℕ) (y : Fin c → K) (W : Fin d → K) (hB : IsEtaleChartOverPolynomial B c d y W)
    (L₀ : FunctionFieldForm g K) : ∃ L₁ : FunctionFieldForm g K, L₀ ≤ L₁ ∧ ∀ L : FunctionFieldForm g K, L₁ ≤ L →
      ∃ T : Finset L.FormField, B = Algebra.adjoin g.vE.integer (L.incl '' (T : Set L.FormField)) ∧
        IsLogChart L (Algebra.adjoin L.valuation.integer (T : Set L.FormField)) ∧
        ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec B, L.restrictSubalgebra R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Algebra.adjoin L.valuation.integer (T : Set L.FormField)) := by
  obtain ⟨L₁, h01, hL₁⟩ := etaleChartDescendsAtLargeLevels_of_descendsToLevel etaleChartDescendsToLevel kk g K B c d y W hB L₀
  refine ⟨L₁, h01, fun L hL => ?_⟩
  obtain ⟨ys, Ws, T, rfl, rfl, hBT, hle, het⟩ := hL₁ L hL
  obtain ⟨hch, hpts⟩ := adjoinLevelGeneratorsIsChart kk g K L B T hB.ch hBT
  exact ⟨T, hBT, isLogChart_of_isEtaleInclusion_of_linearIndependent L ys Ws _ hch hle het hB.ind, hpts⟩
end

end Desingularization.SemistableReduction.LevelIdeals
