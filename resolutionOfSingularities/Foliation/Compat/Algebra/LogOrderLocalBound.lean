import Foliation.Compat.Algebra.LogCoordReparametrization
import Foliation.Compat.Algebra.IdealSheafAndBlowupProperties
open scoped BigOperators
open MvPowerSeries
namespace Foliation.Compat.Algebra.LogOrder
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Torification Desingularization.SemistableReduction.BirationalAlgebra Algebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
private lemma mem_nonUnits_of_not_isUnitIn {R : Subalgebra k K} {x : K} (h1 : x ∈ R) (h2 : ¬ IsUnitIn R x) :
    x ∈ nonUnits R := by
  simp only [nonUnits, Set.mem_ofPred_eq]
  exact ⟨h1, h2⟩
private lemma not_isUnitIn_of_mem_nonUnits {R : Subalgebra k K} {x : K} (h : x ∈ nonUnits R) : ¬ IsUnitIn R x := by
  simp only [nonUnits, Set.mem_ofPred_eq] at h
  exact h.2
theorem exists_chart_forall_logOrderLE (hB : SubalgebraSpectrumProperties k) (hMo : NormalizedBlowupModelProperties k) (hGC : LogCharts.ExistsLogChartNearPoint k) (hCG : LogCharts.LogChartPointHasLogCoord k) (hTP : LogCharts.ExistsUniqueTaylorMapAtPoint k)
    (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) {j : ℕ} (F : TorusInvariantPair k K j) {W V : Model k K} {I MI : IdealSheaf k K}
    (hW : F.IsNormalizedBlowupModel W) (hV : IsOpenSubspace V W) (hI : F.IsAdmissibleIdeal V I)
    (hM : ∀ R ∈ V, IsTaylorCoeffIdeal (pullback F.X F.π) I MI R) (h1 : ∀ R ∈ V, (1 : K) ∈ MI R) (R0 : Subalgebra k K)
    (hR0 : R0 ∈ V) : ∃ A : Subalgebra k K, IsAffineChart A ∧ R0 ∈ spec A ∧ spec A ⊆ V ∧
      ∃ n : ℕ, ∀ R ∈ spec A, LogOrderLE (pullback F.X F.π) R (I R) n := by
  classical
  obtain ⟨c, τ, hτ0, hτT, hMI⟩ := hM R0 hR0
  have hτD : LogCharts.IsTaylorMap (k := k) c.e c.y c.W 1 τ := ⟨hτ0, hτT.1, hτT.2.1, hτT.2.2⟩
  obtain ⟨hVW, hVop⟩ := hV
  obtain ⟨A1, hA1, hR0A1, hA1V⟩ := hVop R0 hR0
  obtain ⟨-, -, -, hπQ, -, -⟩ := hMo.var hW
  obtain ⟨S1, hS1f, hS1A, -, hS1eq⟩ := hπQ.1 A1 hA1 (hA1V.trans hVW)
  obtain ⟨s, hsA, hsU, a₀, hLC⟩ :=
    hGC K (pullback F.X F.π) A1 R0 hA1 hR0A1 ⟨S1, hS1f, hS1A, hS1eq⟩ c
  have hA2 := hB.away_chart hA1 hsA hsU.2.1
  have hR0A2 : R0 ∈ spec (away A1 s) := by rw [hA2.2]; exact ⟨hR0A1, hsU⟩
  have hA2V : spec (away A1 s) ⊆ V := fun R hR => hA1V (by rw [hA2.2] at hR; exact hR.1)
  obtain ⟨S, -, hSsub, -, hSeq⟩ := hI.1 (away A1 s) hA2.1 hA2V
  have hR0loc := hB.spec_iff.mp hR0A2
  have hSR0 : S ⊆ R0 := fun x hx => hR0loc.2.1 (hSsub hx)
  have hIR0 : I R0 ⊆ R0 := by rw [hSeq R0 hR0A2]; exact LogCharts.LogOrder.spanIn_subset_of_subset hSR0
  have hkeep0 : ∀ f ∈ R0, HasCoeffsIn (R0 : Set K) (τ f) :=
    LogCharts.LogOrder.hasCoeffsIn_taylor_of_isLogTranslation (π := pullback F.X F.π) hTP ⟨_, hA2.1, hR0A2⟩ c τ hτ0 hτT
  have hex : ∃ f ∈ I R0, ∃ d, IsUnitIn R0 (coeff d (τ f)) := by
    by_contra hno
    push Not at hno
    have hsub : {g | ∃ f ∈ I R0, ∃ d, g = coeff d (τ f)} ⊆ nonUnits R0 := by
      rintro g ⟨f, hf, d, rfl⟩
      exact mem_nonUnits_of_not_isUnitIn (hkeep0 f (hIR0 hf) d) (hno f hf d)
    have h1' := h1 R0 hR0
    rw [hMI] at h1'
    have h2 : (1 : K) ∈ spanIn R0 (nonUnits R0) := Submodule.span_mono hsub h1'
    rw [hB.nonU_add hR0loc.1] at h2
    exact not_isUnitIn_of_mem_nonUnits h2 isUnitIn_one
  obtain ⟨f0, hf0, d0, hu0⟩ := hex
  have hg : ∃ g ∈ S, ∃ d : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) →₀ ℕ,
      d.degree ≤ d0.degree ∧ IsUnitIn R0 (coeff d (τ g)) := by
    by_contra hno
    push Not at hno
    have hS' : ∀ g ∈ S, ∀ d : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) →₀ ℕ, d.degree ≤ d0.degree →
        coeff d (τ g) ∈ nonUnits R0 :=
      fun g hg d hd => mem_nonUnits_of_not_isUnitIn (hkeep0 g (hSR0 hg) d) (hno g hg d hd)
    have hf0' : f0 ∈ spanIn R0 S := by rw [← hSeq R0 hR0A2]; exact hf0
    exact not_isUnitIn_of_mem_nonUnits (coeff_mem_nonU_of_mem_spanIn_of_degree_le hB hR0loc.1 τ hkeep0 d0.degree S hS' f0 hf0' d0 le_rfl) hu0
  obtain ⟨g0, hg0S, d, hd, hu⟩ := hg
  obtain ⟨f, hfA, hfU, hT⟩ := hB.spread hR0A2 (Set.toFinite {coeff d (τ g0), (coeff d (τ g0))⁻¹})
    (by rintro x (rfl | rfl); exacts [hu.1, hu.2.2])
  have hA3 := hB.away_chart hA2.1 hfA hfU.2.1
  refine ⟨away (away A1 s) f, hA3.1, ?_, ?_, d.degree, ?_⟩
  · rw [hA3.2]; exact ⟨hR0A2, hfU⟩
  · intro R hR
    rw [hA3.2] at hR
    exact hA2V hR.1
  · intro R hRA3
    have hRloc := hB.spec_iff.mp hRA3
    have hR : R ∈ spec (away A1 s) := by rw [hA3.2] at hRA3; exact hRA3.1
    have huR : IsUnitIn R (coeff d (τ g0)) :=
      ⟨hRloc.2.1 (hT (Set.mem_insert _ _)), hu.2.1,
        hRloc.2.1 (hT (Set.mem_insert_of_mem _ rfl))⟩
    obtain ⟨CR, τR, hτR0, hτRT, hkeepR, cc, hcc, hsubst⟩ := LogCharts.LogOrder.exists_logCoord_isReparametrization_of_mem_spec hCG hTP hLC τ hτD R hR
    refine ⟨CR, τR, hτR0, hτRT, ?_⟩
    dsimp only
    by_contra hno
    push Not at hno
    have hg0R : g0 ∈ I R := by rw [hSeq R hR]; exact Submodule.subset_span hg0S
    have hA2R : away A1 s ≤ R := (hB.spec_iff.mp hR).2.1
    have hF : ∀ e : (Fin CR.r ⊕ Fin CR.c ⊕ Fin CR.d) →₀ ℕ, e.degree ≤ d.degree →
        coeff e (τR g0) ∈ nonUnits R :=
      fun e he => mem_nonUnits_of_not_isUnitIn (hkeepR g0 (hA2R (hSsub hg0S)) e) (hno g0 hg0R e he)
    have hlow := coeff_subst_mem_nonU_of_degree_le hB hRloc.1 hSA cc hcc.1 d.degree (τR g0) hF d le_rfl
    rw [← hsubst g0] at hlow
    exact not_isUnitIn_of_mem_nonUnits hlow huR
end Foliation.Compat.Algebra.LogOrder
