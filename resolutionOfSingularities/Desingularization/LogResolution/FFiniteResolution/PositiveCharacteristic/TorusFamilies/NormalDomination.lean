import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DescentIdealMonomials
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

lemma le_of_isNormal_of_dominates (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K}
    {N M : ℕ} {a b : IdealSheaf k A.K} {Ξ : IdealSheaf k B.K} (hc : IsCubeOneVariable A B i μ N) (hM : 0 < M) (hΞ : IsCoherentIdeal B.space Ξ)
    {R₀ : Subalgebra k A.K} (hR₀U : R₀ ∈ quotientOpen A N M a b) {f₀ g₀ : A.K} (hf0 : f₀ ≠ 0) (hg0 : g₀ ≠ 0)
    (hpa : pullback A.space a R₀ = spanIn R₀ {f₀}) (hpb : pullback A.space b R₀ = spanIn R₀ {g₀})
    {R' : Subalgebra k B.K} (hR' : R' ∈ normalizedBlowup B.space Ξ) (hdq : Dominates (R'.comap i) R₀)
    {D : Subalgebra k B.K} (hDR : D ≤ R') {S : Set B.K}
    (hS : ∀ O : Subalgebra k B.K, IsLocalSubalgebra O → D ≤ O → pullback B.space Ξ O = spanIn O S)
    {y : B.K} (hyS : y ∈ S) (hy0 : y ≠ 0) (hgen : spanIn R' S = spanIn R' {y})
    {L : Subalgebra k B.K} (hLn : IsNormal L) (hLl : IsLocalSubalgebra L) (hdL : Dominates R' L) (hDL : D ≤ L)
    (hR₀L : ∀ x ∈ R₀, i x ∈ L) (hμL : μ ∈ L) (huL : (μ ^ M * i (g₀ / f₀))⁻¹ ∈ L)
    (hSL : ∀ t ∈ S, t / y ∈ L) : R' ≤ L := by
  have hμ0 : μ ≠ 0 := fun h => hc.indep.transcendental () (h ▸ isAlgebraic_zero)
  obtain ⟨R₁, hR₁, hd₁, hR'l, -⟩ := exists_of_mem_normalizedBlowup hB hR'
  have hR₁' : R₁ ∈ B.F.X := hR₁
  rw [hc.X_eq] at hR₁'
  obtain ⟨R, hR, hdR, hR₁spec⟩ := hR₁'
  obtain ⟨Rb, hRb, hdRb, hR₀l, -⟩ := exists_of_mem_normalizedBlowup hB hR₀U.1
  have hRq1 : Dominates (R'.comap i) R := dominates_comap_of_dominates_map i (dominates_trans hd₁ hdR)
  have hRq2 : Dominates (R'.comap i) Rb := dominates_trans hdq hdRb
  have hRe : R = Rb := hV.dom_eq A.F.var hR hRb (isLocalSubalgebra_comap i hR'l) hRq1 hRq2
  subst hRe
  have hNrL : GlobalPresentations.normalization (Algebra.adjoin k ((R.map i : Set B.K) ∪ Set.range (fun _ : Unit => μ) ∪
      ⋃ _ : Unit, (fun f => i f / μ) '' powIdeal A.F.π N R)) ≤ L := by
    refine normalization_le hB hLn (Algebra.adjoin_le ?_)
    rintro x ((⟨z, hz, rfl⟩ | ⟨_, rfl⟩) | hx)
    · exact hR₀L z (hdRb.1 hz)
    · exact hμL
    · obtain ⟨_, p, hp, rfl⟩ := Set.mem_iUnion.mp hx
      exact map_div_mem_of_mem_powIdeal hI hM hR₀U hR hR₀l hdRb hf0 hg0 hpa hpb hLn hR₀L hμ0 huL p hp
  have hR₁L : R₁ ≤ L := le_of_mem_spec_of_dominates hB hR₁spec hNrL hdL hd₁.1
  have hLR : L ≤ R' := hdL.1
  have hdL1 : Dominates L R₁ :=
    ⟨hR₁L, fun x hx => ⟨hR₁L hx.1, fun hu => (hd₁.2 hx).2 ⟨hLR hu.1, hu.2.1, hLR hu.2.2⟩⟩⟩
  have hpL : pullback B.space Ξ L = spanIn L (Ξ R₁) := hI.pull_at B.F.var hR₁ hLl hdL1
  have hXiL : Ξ R₁ ⊆ spanIn L S := by
    rw [← hS L hLl hDL, hpL]; exact subset_spanIn
  have hdiv : ∀ x ∈ Ξ R₁, x / y ∈ L := by
    intro x hx
    refine spanIn_induction (p := fun x => x / y ∈ L) ?_ hSL ?_ ?_ (hXiL hx)
    · rw [zero_div]; exact L.zero_mem
    · intro x z hx hz; rw [add_div]; exact L.add_mem hx hz
    · intro r hr x hx; rw [mul_div_assoc]; exact L.mul_mem hr hx
  have hJR : Ξ R₁ = spanIn R₁ (Ξ R₁) := (hI.at_pt (isOpenIn_self hV B.F.var) hΞ hR₁).2.1.symm
  obtain ⟨s', hs', hs'0, hR'blc⟩ := (hN.at_pt B.F.var hΞ hR₁ hJR).mp ⟨hR', hd₁.1⟩
  have hblcR := le_of_mem_spec hR'blc
  have hqR : ∀ x ∈ Ξ R₁, x / s' ∈ R' := fun x hx =>
    hblcR (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)))
  have hpR' : pullback B.space Ξ R' = spanIn R' (Ξ R₁) := hI.pull_at B.F.var hR₁ hR'l hd₁
  have hyR : y / s' ∈ R' := by
    have : y ∈ spanIn R' (Ξ R₁) := by rw [← hpR', hS R' hR'l hDR]; exact subset_spanIn hyS
    refine spanIn_induction (p := fun x => x / s' ∈ R') ?_ hqR ?_ ?_ this
    · rw [zero_div]; exact R'.zero_mem
    · intro x z hx hz; rw [add_div]; exact R'.add_mem hx hz
    · intro r hr x hx; rw [mul_div_assoc]; exact R'.mul_mem hr hx
  have hsR : s' / y ∈ R' := by
    have : s' ∈ spanIn R' {y} := by
      rw [← hgen, ← hS R' hR'l hDR, hpR']; exact subset_spanIn hs'
    exact div_mem_of_mem_spanIn_singleton hy0 this
  have hU : IsUnitIn R' (s' / y) := ⟨hsR, div_ne_zero hs'0 hy0, by rw [inv_div]; exact hyR⟩
  have hUL : IsUnitIn L (s' / y) := isUnitIn_of_dominates hdL (hdiv s' hs') hU
  have hblcL : normalizedBlowupChart R₁ (Ξ R₁) s' ≤ L := by
    refine normalization_le hB hLn (Algebra.adjoin_le (Set.union_subset (fun x hx => hR₁L hx) ?_))
    rintro _ ⟨x, hx, rfl⟩
    have : x / s' = (x / y) * (s' / y)⁻¹ := by field_simp
    show x / s' ∈ L
    rw [this]
    exact L.mul_mem (hdiv x hx) hUL.2.2
  exact le_of_mem_spec_of_dominates hB hR'blc hblcL hdL le_rfl
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit
