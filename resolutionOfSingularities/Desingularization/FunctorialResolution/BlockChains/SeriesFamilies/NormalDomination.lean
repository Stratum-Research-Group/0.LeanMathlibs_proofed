import Desingularization.SemistableReduction.SeriesFamilies.NormalDomination
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.WeightZeroIdealMembership
namespace Desingularization.SemistableReduction.BallFamilies.NormalizedAdjoinUnit
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.NormalizedAdjoinUnit.le_of_dominates_of_isNormal (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) (hV : NormalVarietyProperties k) (hN : NormalizedBlowupChartDescription k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K}
    {N M : ℕ} {a b : Desingularization.LogRegularModels.IdealSheaf k A.K} {Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K} (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) (hM : 0 < M) (hΞ : Desingularization.LogRegularModels.IsCoherentIdeal B.space Ξ)
    {R₀ : Subalgebra k A.K} (hR₀U : R₀ ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen A N M a b) {f₀ g₀ : A.K} (hf0 : f₀ ≠ 0) (hg0 : g₀ ≠ 0)
    (hpa : Desingularization.LogRegularModels.pullback A.space a R₀ = Desingularization.LogRegularModels.spanIn R₀ {f₀}) (hpb : Desingularization.LogRegularModels.pullback A.space b R₀ = Desingularization.LogRegularModels.spanIn R₀ {g₀})
    {R' : Subalgebra k B.K} (hR' : R' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space Ξ) (hdq : Desingularization.LogRegularModels.Dominates (R'.comap i) R₀)
    {D : Subalgebra k B.K} (hDR : D ≤ R') {S : Set B.K}
    (hS : ∀ O : Subalgebra k B.K, IsLocalSubalgebra O → D ≤ O → Desingularization.LogRegularModels.pullback B.space Ξ O = Desingularization.LogRegularModels.spanIn O S)
    {y : B.K} (hyS : y ∈ S) (hy0 : y ≠ 0) (hgen : Desingularization.LogRegularModels.spanIn R' S = Desingularization.LogRegularModels.spanIn R' {y})
    {L : Subalgebra k B.K} (hLn : IsNormal L) (hLl : IsLocalSubalgebra L) (hdL : Desingularization.LogRegularModels.Dominates R' L) (hDL : D ≤ L)
    (hR₀L : ∀ x ∈ R₀, i x ∈ L) (hμL : μ ∈ L) (huL : (μ ^ M * i (g₀ / f₀))⁻¹ ∈ L)
    (hSL : ∀ t ∈ S, t / y ∈ L) : R' ≤ L := by
  have hμ0 : μ ≠ 0 := fun h => hc.indep.transcendental () (h ▸ isAlgebraic_zero)
  obtain ⟨R₁, hR₁, hd₁, hR'l, -⟩ := exists_dominated_of_mem_normalizedBlowup hB hR'
  have hR₁' : R₁ ∈ B.F.X := hR₁
  rw [hc.X_eq] at hR₁'
  obtain ⟨R, hR, hdR, hR₁spec⟩ := hR₁'
  obtain ⟨Rb, hRb, hdRb, hR₀l, -⟩ := exists_dominated_of_mem_normalizedBlowup hB hR₀U.1
  have hRq1 : Desingularization.LogRegularModels.Dominates (R'.comap i) R := dominates_comap_of_dominates_map i (dominates_trans hd₁ hdR)
  have hRq2 : Desingularization.LogRegularModels.Dominates (R'.comap i) Rb := dominates_trans hdq hdRb
  have hRe : R = Rb := hV.dom_eq A.F.var hR hRb (isLocalSubalgebra_comap i hR'l) hRq1 hRq2
  subst hRe
  have hNrL : Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R.map i : Set B.K) ∪ Set.range (fun _ : Unit => μ) ∪
      ⋃ _ : Unit, (fun f => i f / μ) '' powIdeal A.F.π N R)) ≤ L := by
    refine normalize_le_of_isNormal hB hLn (Algebra.adjoin_le ?_)
    rintro x ((⟨z, hz, rfl⟩ | ⟨_, rfl⟩) | hx)
    · exact hR₀L z (hdRb.1 hz)
    · exact hμL
    · obtain ⟨_, p, hp, rfl⟩ := Set.mem_iUnion.mp hx
      exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.NormalizedAdjoinUnit.map_div_param_mem_of_mem_powIdeal hI hM hR₀U hR hR₀l hdRb hf0 hg0 hpa hpb hLn hR₀L hμ0 huL p hp
  have hR₁L : R₁ ≤ L := le_of_mem_spec_of_dominates hB hR₁spec hNrL hdL hd₁.1
  have hLR : L ≤ R' := hdL.1
  have hdL1 : Desingularization.LogRegularModels.Dominates L R₁ :=
    ⟨hR₁L, fun x hx => ⟨hR₁L hx.1, fun hu => (hd₁.2 hx).2 ⟨hLR hu.1, hu.2.1, hLR hu.2.2⟩⟩⟩
  have hpL : Desingularization.LogRegularModels.pullback B.space Ξ L = Desingularization.LogRegularModels.spanIn L (Ξ R₁) := hI.pull_at B.F.var hR₁ hLl hdL1
  have hXiL : Ξ R₁ ⊆ Desingularization.LogRegularModels.spanIn L S := by
    rw [← hS L hLl hDL, hpL]; exact subset_spanIn
  have hdiv : ∀ x ∈ Ξ R₁, x / y ∈ L := by
    intro x hx
    refine spanIn_induction (p := fun x => x / y ∈ L) ?_ hSL ?_ ?_ (hXiL hx)
    · rw [zero_div]; exact L.zero_mem
    · intro x z hx hz; rw [add_div]; exact L.add_mem hx hz
    · intro r hr x hx; rw [mul_div_assoc]; exact L.mul_mem hr hx
  have hJR : Ξ R₁ = Desingularization.LogRegularModels.spanIn R₁ (Ξ R₁) := (hI.at_pt (isOpenIn_self hV B.F.var) hΞ hR₁).2.1.symm
  obtain ⟨s', hs', hs'0, hR'blc⟩ := (hN.at_pt B.F.var hΞ hR₁ hJR).mp ⟨hR', hd₁.1⟩
  have hblcR := le_of_mem_spec hR'blc
  have hqR : ∀ x ∈ Ξ R₁, x / s' ∈ R' := fun x hx =>
    hblcR (le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)))
  have hpR' : Desingularization.LogRegularModels.pullback B.space Ξ R' = Desingularization.LogRegularModels.spanIn R' (Ξ R₁) := hI.pull_at B.F.var hR₁ hR'l hd₁
  have hyR : y / s' ∈ R' := by
    have : y ∈ Desingularization.LogRegularModels.spanIn R' (Ξ R₁) := by rw [← hpR', hS R' hR'l hDR]; exact subset_spanIn hyS
    refine spanIn_induction (p := fun x => x / s' ∈ R') ?_ hqR ?_ ?_ this
    · rw [zero_div]; exact R'.zero_mem
    · intro x z hx hz; rw [add_div]; exact R'.add_mem hx hz
    · intro r hr x hx; rw [mul_div_assoc]; exact R'.mul_mem hr hx
  have hsR : s' / y ∈ R' := by
    have : s' ∈ Desingularization.LogRegularModels.spanIn R' {y} := by
      rw [← hgen, ← hS R' hR'l hDR, hpR']; exact subset_spanIn hs'
    exact div_mem_of_mem_spanIn_singleton hy0 this
  have hU : Desingularization.LogRegularModels.IsUnitIn R' (s' / y) := ⟨hsR, div_ne_zero hs'0 hy0, by rw [inv_div]; exact hyR⟩
  have hUL : Desingularization.LogRegularModels.IsUnitIn L (s' / y) := isUnit_of_dominates hdL (hdiv s' hs') hU
  have hblcL : normalizedBlowupChart R₁ (Ξ R₁) s' ≤ L := by
    refine normalize_le_of_isNormal hB hLn (Algebra.adjoin_le (Set.union_subset (fun x hx => hR₁L hx) ?_))
    rintro _ ⟨x, hx, rfl⟩
    have : x / s' = (x / y) * (s' / y)⁻¹ := by field_simp
    show x / s' ∈ L
    rw [this]
    exact L.mul_mem (hdiv x hx) hUL.2.2
  exact le_of_mem_spec_of_dominates hB hR'blc hblcL hdL le_rfl
end
end Desingularization.SemistableReduction.BallFamilies.NormalizedAdjoinUnit
