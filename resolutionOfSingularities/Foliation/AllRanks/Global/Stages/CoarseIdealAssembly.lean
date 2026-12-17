import Foliation.AllRanks.Global.Stages.CoarseIdealGluingPieces

noncomputable section

namespace Foliation.AllRanks.Global.Stages.CoarseIdeal

open Desingularization.LogRegularModels Compat.Torification Stages Polynomial Pointwise

universe u

section C

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_finite_basicOpen_cover_of_maximal (At : Subalgebra k E) (P : E → Prop)
    (hP : ∀ m : Ideal At, m.IsMaximal → ∃ H ∈ At, H ∉ idealSet m ∧ P H) :
    ∃ (r : ℕ) (H : Fin r → E), (∀ i, H i ∈ At ∧ P (H i)) ∧ (1 : E) ∈ spanIn At (Set.range H) := by
  have h1 : (1 : E) ∈ Submodule.span At {H : E | H ∈ At ∧ P H} := by
    by_contra hns
    let I : Ideal At := (Submodule.span At {H : E | H ∈ At ∧ P H}).comap (Algebra.linearMap At E)
    have hI : I ≠ ⊤ := by
      intro htop
      apply hns
      have h2 : (1 : At) ∈ I := htop ▸ Submodule.mem_top
      simpa [I] using h2
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨H, hHA, hHm, hPH⟩ := hP m hm
    apply hHm
    refine ⟨⟨H, hHA⟩, hIm ?_, rfl⟩
    show (Algebra.linearMap At E) ⟨H, hHA⟩ ∈ Submodule.span At {H : E | H ∈ At ∧ P H}
    exact Submodule.subset_span ⟨hHA, hPH⟩
  obtain ⟨T, hTS, hT1⟩ := Submodule.mem_span_finite_of_mem_span h1
  refine ⟨T.card, fun i => (T.equivFin.symm i : E), fun i => hTS (T.equivFin.symm i).2, ?_⟩
  have hrange : Set.range (fun i => (T.equivFin.symm i : E)) = (T : Set E) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (T.equivFin.symm i).2
    · intro hy
      exact ⟨T.equivFin ⟨y, hy⟩, by simp⟩
  show (1 : E) ∈ ((Submodule.span At (Set.range fun i => (T.equivFin.symm i : E)) : Submodule At E) : Set E)
  rw [hrange]
  exact hT1

end C

section A

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem isIntegral_toE_aut_apply {A : Subalgebra k K} {x : E} (hx : IsIntegral (Statement.mapToExtension K A) x) (σ : E ≃ₐ[K] E) :
    IsIntegral (Statement.mapToExtension K A) (σ x) := by
  obtain ⟨q, hqm, hq⟩ := hx
  refine ⟨q, hqm, ?_⟩
  have h1 := Polynomial.hom_eval₂ q (algebraMap (Statement.mapToExtension K A) E) (σ : E →+* E) x
  rw [hq, _root_.map_zero] at h1
  have h2 : (σ : E →+* E).comp (algebraMap (Statement.mapToExtension K A) E) = algebraMap (Statement.mapToExtension K A) E := by
    ext c
    obtain ⟨a, -, ha⟩ := Subalgebra.mem_map.1 c.2
    show σ (c : E) = (c : E)
    rw [← ha]
    simpa using σ.commutes a
  rw [h2] at h1
  exact h1.symm

theorem mem_integralClosureIn_iff (A : Subalgebra k K) (L : IntermediateField K E) (x : E) :
    x ∈ integralClosureIn K A (L.restrictScalars k) ↔ IsIntegral (Statement.mapToExtension K A) x ∧ x ∈ L :=
  Iff.rfl

open Classical in
theorem exists_isCoarseIdealData_of_stableField [CharZero k] [IsAlgClosed E] [Algebra.IsAlgebraic K E] {CS : ChartSystem k E K} {n : ℕ}
    (Yi : Model k K) (sys : StageSystem K CS n) (j : Subalgebra k E → Set E) (L : IntermediateField K E)
    (hL : IsStableFieldContainingCharts K sys L) (hGl : IdealGluing.{u})
    (hOV : ∀ O : Subalgebra k E, Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra O → ∀ a b (σ τ : E ≃ₐ[K] E),
      autImage K σ (sys.chart K a) ≤ O → autImage K τ (sys.chart K b) ≤ O →
        Submodule.span O (σ '' j (sys.chart K a)) = Submodule.span O (τ '' j (sys.chart K b)))
    (hPc : ∀ A : Subalgebra k K, IsAffineChart A → spec A ⊆ Yi →
      ∀ m : Ideal (integralClosureIn K A (L.restrictScalars k)), m.IsMaximal →
        ∃ a, ∃ σ : E ≃ₐ[K] E, ∃ H ∈ integralClosureIn K A (L.restrictScalars k), H ∉ idealSet m ∧ H ≠ 0 ∧
          autImage K σ (sys.chart K a) ≤ awayE (integralClosureIn K A (L.restrictScalars k)) H)
    (hJg : ∀ a, j (sys.chart K a) ⊆ sys.chart K a ∧ (∃ f ∈ j (sys.chart K a), f ≠ 0) ∧
      ∃ G : Set E, G.Finite ∧ G ⊆ j (sys.chart K a) ∧ j (sys.chart K a) ⊆ spanIn (sys.chart K a) G) :
    ∃ (d : ℕ) (JJ : Subalgebra k K → Set E), IsCoarseIdealData K Yi sys j d JJ := by
  haveI : FiniteDimensional K L := hL.1
  have hAtσ : ∀ A : Subalgebra k K, ∀ τ : E ≃ₐ[K] E, ∀ x ∈ integralClosureIn K A (L.restrictScalars k),
      τ x ∈ integralClosureIn K A (L.restrictScalars k) := by
    intro A τ x hx
    rw [mem_integralClosureIn_iff] at hx ⊢
    exact ⟨isIntegral_toE_aut_apply K hx.1 τ, hL.2.1 τ x hx.2⟩
  have hAtO : ∀ (A R : Subalgebra k K), R ∈ spec A → ∀ O : Subalgebra k E, Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra O →
      Statement.mapToExtension K R ≤ O → integralClosureIn K A (L.restrictScalars k) ≤ O := by
    intro A R hR O hO hRO x hx
    have hAR : Statement.mapToExtension K A ≤ Statement.mapToExtension K R := by
      obtain ⟨p, -, rfl⟩ := hR
      exact Subalgebra.map_mono (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt A p)
    exact mem_of_isIntegral_of_isValuationSubalgebra hO (hAR.trans hRO) ((mem_integralClosureIn_iff K A L x).1 hx).1
  have hex : ∀ A : Subalgebra k K, IsAffineChart A → spec A ⊆ Yi → ∃ JJ : Set E, JJ.Finite ∧ (∃ f ∈ JJ, f ≠ 0) ∧
      JJ ⊆ integralClosureIn K A (L.restrictScalars k) ∧ (∀ τ : E ≃ₐ[K] E, ∀ f ∈ JJ, τ f ∈ JJ) ∧
      (∀ O : Subalgebra k E, Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra O → integralClosureIn K A (L.restrictScalars k) ≤ O →
        ∃ b, ∃ τ : E ≃ₐ[K] E, autImage K τ (sys.chart K b) ≤ O) ∧
      ∀ O : Subalgebra k E, Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra O → integralClosureIn K A (L.restrictScalars k) ≤ O →
        ∀ b (τ : E ≃ₐ[K] E), autImage K τ (sys.chart K b) ≤ O →
          Submodule.span O JJ = Submodule.span O (τ '' j (sys.chart K b)) := by
    intro A hA hAY
    obtain ⟨r, H, hHP, h1⟩ := exists_finite_basicOpen_cover_of_maximal (integralClosureIn K A (L.restrictScalars k))
      (fun H => H ≠ 0 ∧ ∃ a, ∃ σ : E ≃ₐ[K] E,
        autImage K σ (sys.chart K a) ≤ awayE (integralClosureIn K A (L.restrictScalars k)) H)
      (fun m hm => by
        obtain ⟨a, σ, H, hH, hHm, hH0, hc⟩ := hPc A hA hAY m hm
        exact ⟨H, hH, hHm, hH0, a, σ, hc⟩)
    choose hHA hH0 a σ hHc using hHP
    exact exists_autStable_finite_generators_of_basicOpenPieces K hGl sys j hOV hJg _ (hAtσ A) a σ H hHA hH0 hHc h1
  let JJ : Subalgebra k K → Set E := fun A =>
    if h : IsAffineChart A ∧ spec A ⊆ Yi then (hex A h.1 h.2).choose else ∅
  have hJJ : ∀ A (hA : IsAffineChart A) (hAY : spec A ⊆ Yi), JJ A = (hex A hA hAY).choose := by
    intro A hA hAY
    simp only [JJ, dif_pos (And.intro hA hAY)]
  refine ⟨Module.finrank K L, JJ, fun A hA hAY => ?_⟩
  obtain ⟨hfin, hnz, hsubAt, hσ, hchart, hmain⟩ := (hex A hA hAY).choose_spec
  rw [hJJ A hA hAY]
  refine ⟨hfin, hnz, fun f hf => ⟨?_, fun m => ?_⟩, hσ, ?_, ?_⟩
  · have hfL : f ∈ L := ((mem_integralClosureIn_iff K A L f).1 (hsubAt hf)).2
    have e : minpoly K f = minpoly K (⟨f, hfL⟩ : L) :=
      minpoly.algebraMap_eq (algebraMap L E).injective (⟨f, hfL⟩ : L)
    rw [e]
    exact minpoly.natDegree_le _
  · exact minpoly_coeff_mem_of_isIntegral_of_isChart K hA ((mem_integralClosureIn_iff K A L f).1 (hsubAt hf)).1 m
  · intro R hR a Q hQ hlies O hO hLO
    have hRL : Statement.mapToExtension K R ≤ locE (sys.chart K a) Q := by
      unfold LiesOverPoint Dominates at hlies
      exact hlies.1
    have hAtO' := hAtO A R hR O hO (hRL.trans hLO)
    have hc : autImage K 1 (sys.chart K a) ≤ O := by
      intro z hz
      rw [mem_autImage_iff K] at hz
      exact hLO (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt _ Q hz)
    rw [hmain O hO hAtO' a 1 hc]
    congr 1
    ext w
    simp
  · intro A' hA' hA'Y R hRA hRA' O hO hRO
    obtain ⟨-, -, -, -, -, hmain'⟩ := (hex A' hA' hA'Y).choose_spec
    rw [hJJ A' hA' hA'Y]
    have h1 := hAtO A R hRA O hO hRO
    have h2 := hAtO A' R hRA' O hO hRO
    obtain ⟨b, τ, hb⟩ := hchart O hO h1
    rw [hmain O hO h1 b τ hb, hmain' O hO h2 b τ hb]

end A

end Foliation.AllRanks.Global.Stages.CoarseIdeal

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification

universe u

theorem coarseIdealDataExists_of_inputs {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E)
    (hGl : IdealGluing.{u}) (hF : StableFieldContainingChartsExists Good) (hOV : ChartIdealsAgreeOnValuationRings Good) (hPc : BasicOpenPiecesCoverIntegralClosure Good) (hJ : ChartIdealFinitelyGenerated Good) :
    CoarseIdealDataExists Good := by
  intro hk h0 hE K halg F X π V Y CS hCP ρ n P hPr Yi sys hsys hopen v hmax hfin j e hj hjz
  obtain ⟨L, hL⟩ := hF hk h0 hE K halg F X π V Y CS hCP P hPr Yi sys hsys hopen v hmax hfin j e hj hjz
  have hOV' := hOV hk h0 hE K halg F X π V Y CS hCP P hPr Yi sys hsys hopen v hmax hfin j e hj hjz
  have hPc' := hPc hk h0 hE K halg F X π V Y CS hCP P hPr Yi sys hsys hopen v hmax hfin j e hj hjz L hL
  have hJ' := hJ hk h0 hE K halg F X π V Y CS hCP P hPr Yi sys hsys hopen v hmax hfin j e hj hjz
  haveI := h0
  haveI := hE
  haveI := halg
  exact CoarseIdeal.exists_isCoarseIdealData_of_stableField K Yi sys j L hL hGl hOV' hPc' hJ'

end Foliation.AllRanks.Global.Stages

end
