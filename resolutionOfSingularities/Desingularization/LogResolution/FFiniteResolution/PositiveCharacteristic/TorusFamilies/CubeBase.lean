import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.EtaleAdjoinMapVariables
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TranscendenceDegreeAlgebraicIndependent
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegreeTrdegFormula
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def cubeBase (i : K →ₐ[k] K') (A1 : Subalgebra k K) {m : ℕ} (v : Fin m → K') : Subalgebra k K' :=
  Algebra.adjoin k ((A1.map i : Set K') ∪ Set.range v)

theorem isLogChart_cubeBase [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (i : K →ₐ[k] K') {m : ℕ} (v : Fin m → K') (hv : AlgebraicIndependent i.fieldRange v)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (hv0 : ∀ b, v b ≠ 0)
    {π₀ : IdealSheaf k K} {A1 : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
    {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ} (h : IsLogChart π₀ A1 e Q y W a₀) :
    IsLogChart (fun _ => {laurentMonomial (appendUnits i e v hv0) (Fin.append a₀ 1)}) (cubeBase i A1 v) (appendUnits i e v hv0) (prodNonnegExponents m Q)
      (i ∘ y) (i ∘ W) (Fin.append a₀ 1) := by
  obtain ⟨hch, hfg, hsat, hgen', hPG, hdeg, ha₀, hord, -⟩ := h
  have hPA : monomialAdjoin (k := k) e Q y W ≤ A1 := Algebra.adjoin_le hPG.2.1
  have hch' : GlobalPresentations.IsAffineChart (cubeBase i A1 v) := isAffineChart_adjoinMapVars i hch v hv hgen
  have hS'B : ({f | ∃ a ∈ prodNonnegExponents m Q, f = laurentMonomial (appendUnits i e v hv0) a} ∪ Set.range (i ∘ y) ∪ Set.range (i ∘ W)) ⊆
      Algebra.adjoin k (i '' (A1 : Set K) ∪ Set.range v) := by
    intro x hx
    have h1 : x ∈ monomialAdjoin (k := k) (appendUnits i e v hv0) (prodNonnegExponents m Q) (i ∘ y) (i ∘ W) := Algebra.subset_adjoin hx
    rw [monomialAdjoin_appendUnits_eq_adjoinMapVars] at h1
    exact Algebra.adjoin_mono (Set.union_subset_union_left _ (fun z hz => Subalgebra.map_mono hPA hz)) h1
  have hPG' : IsPGenerating (Algebra.adjoin k (i '' (A1 : Set K) ∪ Set.range v))
      ({f | ∃ a ∈ prodNonnegExponents m Q, f = laurentMonomial (appendUnits i e v hv0) a} ∪ Set.range (i ∘ y) ∪ Set.range (i ∘ W)) := by
    refine IsPGenerating.adjoin_image_union i hPG ?_ ?_ hS'B
    · rintro x ((⟨a, ha, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · refine Or.inl (Or.inl ⟨Fin.append a 0, ⟨by simpa using ha, fun b => by simp⟩, ?_⟩)
        rw [laurentMonomial_appendUnits]; simp
      · exact Or.inl (Or.inr ⟨j, rfl⟩)
      · exact Or.inr ⟨j, rfl⟩
    · rintro _ ⟨b, rfl⟩
      classical
      refine Or.inl (Or.inl ⟨Fin.append 0 (Pi.single b 1), ⟨by simp only [Fin.append_left]; exact Q.zero_mem, fun b' => ?_⟩, ?_⟩)
      · simp only [Fin.append_right]
        by_cases hb : b' = b
        · subst hb; simp
        · simp [Pi.single_apply, hb]
      · rw [laurentMonomial_appendUnits]
        simp only [Fin.append_left, Fin.append_right, Pi.zero_apply]
        rw [show laurentMonomial e (fun _ => (0 : ℤ)) = 1 by simp [laurentMonomial], map_one, one_mul,
          Fintype.prod_eq_single b (fun b' hb' => by simp [Pi.single_apply, hb'])]
        simp
  have hdeg' : HasPDegree (ringExpChar K') K' (r + m + c + d) := by
    haveI : Algebra.EssFiniteType k K := essFiniteType_of_fg_of_isFractionSubalgebra hch.1 hch.2.1
    haveI : Algebra.EssFiniteType k K' := essFiniteType_of_fg_of_isFractionSubalgebra hch'.1 hch'.2.1
    have e1 : Algebra.trdeg k K' = ((m : ℕ) : Cardinal.{u}) + Algebra.trdeg k K := by
      rw [Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeLogSubmersiveOfLogSubmersive.trdeg_eq_add_card_of_algebraicIndependent i v hv hgen, add_comm, Fintype.card_fin]
    have h1 := ((pDegreeEqTrdegAddPDegree k).hasPDegree_add_iff_of_trdeg_eq_add (K := K') (K' := K) (n := r + c + d) e1).2 hdeg
    rw [show r + m + c + d = m + (r + c + d) by omega]
    exact h1
  exact ⟨hch', prodNonnegExponents_fg hfg, mem_prodNonnegExponents_of_nsmul_mem hsat, closure_prodNonnegExponents_eq_top hgen', hPG', hdeg', (exists_nsmul_append_one_sub_mem_prodNonnegExponents ha₀ hord).1,
    (exists_nsmul_append_one_sub_mem_prodNonnegExponents ha₀ hord).2, fun _ _ => rfl⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood
