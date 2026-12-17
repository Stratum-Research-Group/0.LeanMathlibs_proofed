import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AdjoinMuUnit
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedAdjoinedUnits
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma mem_span_pow_of_subset_span {R S : Subalgebra vk.integer K} (hRS : R ≤ S) {T T' : Set K} (h : T ⊆ span S T') :
    ∀ n : ℕ, ∀ x ∈ (Submodule.span R T) ^ n, x ∈ (Submodule.span S T') ^ n := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero, Submodule.mem_one] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    exact ⟨⟨_, hRS y.2⟩, rfl⟩
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro y hy z hz
      exact Submodule.mul_mem_mul (ih y hy) (span_subset_span_of_le hRS h hz)
    · intro y z hy hz
      exact Submodule.add_mem _ hy hz

lemma mem_of_forall_mem_spec (hB : SpecLocalizationProperties vk) {C : Subalgebra vk.integer K} {x : K} (h : ∀ R ∈ spec C, x ∈ R) : x ∈ C :=
  hB.mem_local.mpr h
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

lemma inv_div_mem_of_isGeneratedOn (hB : SpecLocalizationProperties vk) {A : LocalizedFrame vk} {N M : ℕ} {a b : IdealSheaf vk A.K} {C₁ : Subalgebra vk.integer A.K}
    (hC₁U : spec C₁ ⊆ wallQuotientOpen A N M a b) {f₀ g₀ : A.K} (hg0 : g₀ ≠ 0)
    (hGa : IsGeneratedOn C₁ (pullback A.variety a) {f₀}) (hGb : IsGeneratedOn C₁ (pullback A.variety b) {g₀}) : (g₀ / f₀)⁻¹ ∈ C₁ := by
  rw [inv_div]
  apply mem_of_forall_mem_spec hB
  intro R hR
  have h1 : f₀ ∈ pullback A.variety a R := by rw [hGa.2 R hR]; exact subset_span rfl
  have h2 := (hC₁U hR).2.1 h1
  rw [hGb.2 R hR] at h2
  exact div_mem_of_mem_span_singleton hg0 h2

lemma exists_dominates_of_mem_spec_normalizedAdjoinUnit (hB : SpecLocalizationProperties vk) (hNF : NormalizationFinite vk) (hNI : NormalizationGradingInvariant vk) (hGrad : GradedSubalgebraProperties vk) (hGL : InvariantChartComapIsChart vk)
    (hI : IdealSheafProperties vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf vk A.K}
    (hc : IsCubeInOneVariable A B i μ N) (hM : 0 < M) (G : TorusGrading vk B.K 1)
    (hGpc : ∀ l, (G.pc l : Set B.K) = {x | HasWeight i μ (l 0) x}) {C₁ : Subalgebra vk.integer A.K} (hC₁ : GlobalPrincipalization.IsAffineChart C₁)
    (hC₁U : spec C₁ ⊆ wallQuotientOpen A N M a b) {f₀ g₀ : A.K} (hf0 : f₀ ≠ 0) (hg0 : g₀ ≠ 0)
    (hGa : IsGeneratedOn C₁ (pullback A.variety a) {f₀}) (hGb : IsGeneratedOn C₁ (pullback A.variety b) {g₀}) :
    ∀ P ∈ spec (normalizedAdjoinUnit i C₁ (μ ^ M * i (g₀ / f₀))), ∃ R₂ ∈ B.variety, Dominates P R₂ := by
  intro P hP
  have ht : Transcendental i.fieldRange μ := hc.indep.transcendental ()
  have hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤ := by
    have := hc.gen; rwa [Set.range_const] at this
  have hc0 : g₀ / f₀ ≠ 0 := div_ne_zero hg0 hf0
  have hcinv := inv_div_mem_of_isGeneratedOn hB hC₁U hg0 hGa hGb
  obtain ⟨hch, -, hu⟩ := isAffineChart_normalizedAdjoinUnit hB hNF hNI hGrad ht hgen hM G hGpc hC₁ hc0 hcinv
  obtain ⟨-, hsp⟩ := comap_normalizedAdjoinUnit_eq_and_comap_mem_spec hB hNF hNI hGrad hGL ht hgen hM G hGpc hC₁ hc0 hcinv
  have hPc := hsp P hP
  obtain ⟨hnblc, -, hπc⟩ := hC₁U hPc
  obtain ⟨R, hR, hdR, -, -⟩ := exists_of_mem_normalizedBlowup hB hnblc
  obtain ⟨hPl, hPn, -⟩ := hB.pt ⟨_, hch, hP⟩
  have hDP := le_of_mem_spec hP
  have hdP : Dominates P (R.map (i.restrictScalars vk.integer)) := dominates_map_of_dominates_comap i hdR
  have hμP : μ ∈ P := hDP (mem_normalizedAdjoinUnit_of_pow_mul hB hM hc0 hcinv)
  have hμ0 : μ ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hpP : ∀ p ∈ idealPow A.F.π N R, i p / μ ∈ P := by
    intro p hp
    apply mem_of_pow_mem hPn hM
    have hpM : p ^ M ∈ idealPow A.boundaryIdeal (N * M) (P.comap (i.restrictScalars vk.integer)) := by
      have h1 : p ^ M ∈ (Submodule.span R (A.F.π R)) ^ (N * M) := by
        rw [pow_mul]; exact Submodule.pow_mem_pow _ hp M
      have hpi : A.boundaryIdeal (P.comap (i.restrictScalars vk.integer)) = span (P.comap (i.restrictScalars vk.integer)) (A.F.π R) :=
        hI.pull_at A.F.var hR (isLocalSubalgebra_comap i hPl) (dominates_comap_of_dominates_map i hdP)
      show p ^ M ∈ ((Submodule.span (P.comap (i.restrictScalars vk.integer)) (A.boundaryIdeal (P.comap (i.restrictScalars vk.integer)))) ^ (N * M) : Submodule _ A.K)
      refine mem_span_pow_of_subset_span hdR.1 ?_ (N * M) _ h1
      rw [hpi]; exact subset_span.trans (span_mono le_rfl) |>.trans (fun x hx => subset_span hx)
    have hg : g₀ ∈ pullback A.variety b (P.comap (i.restrictScalars vk.integer)) := by rw [hGb.2 _ hPc]; exact subset_span rfl
    have hm : p ^ M * g₀ ∈ pullback A.variety a (P.comap (i.restrictScalars vk.integer)) := hπc (subset_span ⟨_, hpM, _, hg, rfl⟩)
    rw [hGa.2 _ hPc] at hm
    have hq : p ^ M * g₀ / f₀ ∈ P.comap (i.restrictScalars vk.integer) := div_mem_of_mem_span_singleton hf0 hm
    have hid : (i p / μ) ^ M = i (p ^ M * g₀ / f₀) * (μ ^ M * i (g₀ / f₀))⁻¹ := by
      have hf' : i f₀ ≠ 0 := (map_ne_zero i).mpr hf0
      have hg' : i g₀ ≠ 0 := (map_ne_zero i).mpr hg0
      rw [map_div₀, map_mul, map_pow, map_div₀]
      field_simp
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hμ0)]
    rw [hid]
    exact P.mul_mem hq (hDP hu.2.2)
  have hNle : GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((R.map (i.restrictScalars vk.integer) : Set B.K) ∪ Set.range (fun _ : Unit => μ) ∪
      ⋃ _ : Unit, (fun f => i f / μ) '' idealPow A.F.π N R)) ≤ P := by
    refine normalization_le hB hPn (Algebra.adjoin_le ?_)
    rintro x ((hx | ⟨_, rfl⟩) | hx)
    · exact hdP.1 hx
    · exact hμP
    · obtain ⟨_, p, hp, rfl⟩ := Set.mem_iUnion.mp hx
      exact hpP p hp
  obtain ⟨R₂, ⟨hR₂, hd₂⟩, -⟩ := hB.centre hPl hNle
  refine ⟨R₂, ?_, hd₂⟩
  have hle2 : R.map (i.restrictScalars vk.integer) ≤ R₂ := fun x hx =>
    le_of_mem_spec hR₂ (le_normalization _ (Algebra.subset_adjoin (Or.inl (Or.inl hx))))
  show R₂ ∈ B.F.X
  rw [hc.X_eq]
  refine ⟨R, hR, ⟨hle2, fun x hx => ⟨hle2 hx.1, fun hu => (hdP.2 hx).2 ⟨hd₂.1 hu.1, hu.2.1, hd₂.1 hu.2.2⟩⟩⟩, hR₂⟩
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedAdjoinedUnits
