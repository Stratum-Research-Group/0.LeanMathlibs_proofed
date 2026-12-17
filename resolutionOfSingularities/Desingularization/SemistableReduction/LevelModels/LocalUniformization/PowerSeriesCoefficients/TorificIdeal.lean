import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AdmissibleExpansion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma prod_mem_prod {ι : Type*} {R : Subalgebra vk.integer K} (s : Finset ι) (I : ι → Submodule R K) (a : ι → K)
    (h : ∀ l ∈ s, a l ∈ I l) : ∏ l ∈ s, a l ∈ ∏ l ∈ s, I l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact Submodule.mul_mem_mul (h j (Finset.mem_insert_self _ _))
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

lemma prod_mem_span_prod {ι : Type*} [Fintype ι] {R : Subalgebra vk.integer K} (S : ι → Set K) (a : ι → K)
    (h : ∀ l, a l ∈ span R (S l)) :
    ∏ l, a l ∈ span R {x | ∃ t : ι → K, (∀ l, t l ∈ S l) ∧ x = ∏ l, t l} := by
  have h1 := prod_mem_prod Finset.univ (fun l => Submodule.span R (S l)) a (fun l _ => h l)
  rw [Submodule.prod_span] at h1
  show _ ∈ ((Submodule.span R _ : Submodule R K) : Set K)
  refine Submodule.span_mono (fun x hx => ?_) h1
  obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetProd _ _ _).mp hx
  exact ⟨g, fun l => hg (Finset.mem_univ l), rfl⟩

lemma mapsCoeffsInto_span_mul_of_scalesByUnit (hK : CoeffPreservationProperties vk) (hS : CoeffSpanProperties vk) {σ : Type} {τ : K →ₐ[k] MvPowerSeries σ K} {R : Subalgebra vk.integer K}
    {ξ : K} {I T : Set K} (hR : MapsCoeffsInto τ (R : Set K)) (hI : I = span R {ξ}) (hsc : ScalesByUnit (R : Set K) τ ξ)
    (hT : MapsCoeffsInto τ (span R T)) :
    MapsCoeffsInto τ (span R {f | ∃ a ∈ I, ∃ b ∈ span R T, f = a * b}) := by
  intro f hf
  refine hK.kspan τ hR ?_ f hf
  rintro _ ⟨a, ha, b, hb, rfl⟩ d
  rw [hI] at ha
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨u, hu, -, hτ⟩ := hsc
  have e : τ ((r • ξ) * b) = C ξ * ((τ (r : K) * u) * τ b) := by
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_mul, hτ]; ring
  rw [e, coeff_C_mul]
  apply Submodule.subset_span
  refine ⟨ξ, ?_, _, hS.coefIn_mul (hasCoeffsIn_mul (hR _ r.2) hu) (hT b hb) d, rfl⟩
  rw [hI]; exact Submodule.subset_span (Set.mem_singleton ξ)
end

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma torificIdeal_eq_span_prod {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {R : Subalgebra vk.integer K'} (S : Fin M → Set K')
    (hS : ∀ l : Fin M, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.weightIdeal i μ l.1 R = span R (S l)) :
    torificIdeal i μ M R = span R {x | ∃ t : Fin M → K', (∀ l, t l ∈ S l) ∧ x = ∏ l, t l} := by
  apply Set.Subset.antisymm
  · show ((Submodule.span R _ : Submodule R K') : Set K') ⊆ ((Submodule.span R _ : Submodule R K') : Set K')
    rw [SetLike.coe_subset_coe]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    exact prod_mem_span_prod S a (fun l => by rw [← hS l]; exact ha l)
  · show ((Submodule.span R _ : Submodule R K') : Set K') ⊆ ((Submodule.span R _ : Submodule R K') : Set K')
    rw [SetLike.coe_subset_coe]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨t, ht, rfl⟩
    exact Submodule.subset_span ⟨t, fun l => by rw [hS l]; exact Submodule.subset_span (ht l), rfl⟩

lemma prod_mul_pow_mem_torificIdeal {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {R : Subalgebra vk.integer K'} (hμ : μ ∈ R) :
    ∏ l : Fin M, (i 1 * μ ^ l.1) ∈ torificIdeal i μ M R :=
  Submodule.subset_span ⟨_, fun l => Submodule.subset_span
    ⟨R.mul_mem (by rw [map_one]; exact R.one_mem) (R.pow_mem hμ _), 1, rfl⟩, rfl⟩

lemma mem_radical_torificIdeal_of_pow_mem_span {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {R : Subalgebra vk.integer K'} (hμ : μ ∈ R) {f : K'} (hf : f ∈ R)
    {n : ℕ} (hn : f ^ n ∈ span R {μ}) : f ∈ radical R (torificIdeal i μ M R) := by
  refine ⟨hf, n * ∑ l : Fin M, l.1, ?_⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hn
  have e : f ^ (n * ∑ l : Fin M, l.1) = ((r ^ (∑ l : Fin M, l.1) : R) : K') * ∏ l : Fin M, (i 1 * μ ^ l.1) := by
    rw [pow_mul, ← hr, Subalgebra.smul_def, smul_eq_mul, mul_pow]
    simp [Finset.prod_pow_eq_pow_sum]
  have hx : ((r ^ (∑ l : Fin M, l.1) : R) : K') * ∏ l : Fin M, (i 1 * μ ^ l.1) ∈ torificIdeal i μ M R := by
    have := Submodule.smul_mem (Submodule.span R _) (r ^ (∑ l : Fin M, l.1)) (prod_mul_pow_mem_torificIdeal (M := M) (i := i) hμ)
    rwa [Subalgebra.smul_def, smul_eq_mul] at this
  rw [e]
  exact Submodule.subset_span hx

lemma isAdmissible_of_extendsPresentationFixingVars {ι : Type} (i : K →ₐ[k] K') (v : ι → K') (a : ι) {p : LocalPresentation vk K} {p' : LocalPresentation vk K'}
    (h : ExtendsPresentationFixingVars i v p p') : IsAdmissible i (v a) p'.τ := by
  obtain ⟨⟨_, _, _, hc⟩, hv'⟩ := h
  refine ⟨fun g d => ?_, 1, hasCoeffsIn_one i.range, by rw [hv' a, mul_one]⟩
  obtain ⟨hf, e⟩ := hc ⟨g, Algebra.mem_top⟩ d
  change coeff d (p'.τ (i g)) = _ at e
  rw [e]
  exact (AlgHom.mem_range i).mpr ⟨_, rfl⟩
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

lemma isAdmissible_torusPresentation_of_isCubeInOneVariable (hS : CoeffSpanProperties vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ} (hc : IsCubeInOneVariable A B i μ N) :
    IsAdmissible i μ B.c.tor.τ := by
  obtain ⟨σ, hw⟩ := hc.wt
  refine ⟨hasCoeffsIn_range_expansion_of_components hS i B.c.tor.τ B.c.tor.id0 A.F.G fun l a ha => ?_, ?_⟩
  · have h1 := hw l (fun _ => 0) a ha
    have h2 : i a ∈ B.F.G.pc (fun b => Sum.elim l (fun _ => 0) (σ b)) := by convert h1 using 1; simp
    obtain ⟨U, hU⟩ := exists_expansion_eq_C_mul_map_of_mem_component B.c.isTor _ _ h2
    intro d
    rw [hU, coeff_C_mul, coeff_map]
    exact Subalgebra.mul_mem _ (AlgHom.mem_range_self i a) (Subalgebra.algebraMap_mem _ _)
  · have h1 := hw 0 (fun _ => 1) 1 A.F.G.one
    have h2 : μ ∈ B.F.G.pc (fun b => Sum.elim 0 (fun _ => 1) (σ b)) := by convert h1 using 1; simp
    obtain ⟨U, hU⟩ := exists_expansion_eq_C_mul_map_of_mem_component B.c.isTor _ _ h2
    exact ⟨_, hasCoeffsIn_map_algebraMap i.range U, hU⟩
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificIdeals
