import Desingularization.LogResolution.AdditivePolynomials.IntegralRelationSpan
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames.MonomialWeight

theorem existsWeightEchelonBasis : ExistsWeightEchelonBasis.{u} := by
  classical
  intro κ _ M I Cb hI hint N₀
  obtain ⟨n, g, hgC, hgen⟩ := exists_aeval_eq_of_isIntegral_X Cb hint
  set N := max N₀ (Finset.univ.sup fun k => (g k).totalDegree) with hN
  let Piv : (Fin M →₀ ℕ) → Prop := fun β => β.degree ≤ N ∧
    (∃ G ∈ Cb, WeightLt N (monomialWeight N β) (G - monomial β 1)) ∧ ∀ H, WeightLt N (monomialWeight N β) H → monomial β 1 - H ∉ I
  let S : Finset (Fin M →₀ ℕ) := (Finset.univ.finsupp fun _ => Finset.range (N + 1)).filter Piv
  have hS : ∀ β, β ∈ S ↔ Piv β := by
    intro β
    simp only [S, Finset.mem_filter, and_iff_right_iff_imp]
    intro h
    rw [Finset.mem_finsupp_iff]
    exact ⟨Finset.subset_univ _, fun l _ => Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finsupp.le_degree l β).trans h.1))⟩
  let W := S.image (monomialWeight N)
  let e := W.orderEmbOfFin rfl
  have hα : ∀ i, ∃ β ∈ S, monomialWeight N β = e i := fun i => Finset.mem_image.mp (W.orderEmbOfFin_mem rfl i)
  choose α hαS hαw using hα
  have hpiv : ∀ i, Piv (α i) := fun i => (hS _).mp (hαS i)
  choose y hyC hylead using fun i => (hpiv i).2.1
  obtain ⟨N₂, hrel⟩ := exists_relations_span_of_totalDegree_le I y
  have hpv : ∀ β : Fin M →₀ ℕ, β.degree ≤ N → (∃ G ∈ Cb, WeightLt N (monomialWeight N β) (G - monomial β 1)) →
      (∀ H, WeightLt N (monomialWeight N β) H → monomial β 1 - H ∉ I) → ∃ i, α i = β := by
    intro β hd hw hp
    have hβS : β ∈ S := (hS β).mpr ⟨hd, hw, hp⟩
    have hW : monomialWeight N β ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem _ hβS
    obtain ⟨i, hi⟩ := hW
    exact ⟨i, eq_of_monomialWeight_eq (hpiv i).1 hd ((hαw i).trans hi)⟩
  have hspan := exists_sub_sum_mem_of_weightLt N I Cb hI α y hyC hylead hpv
  refine ⟨⟨N, W.card, α, y, fun i => (hpiv i).1, ?_, hyC, hylead, fun i G hG => (hpiv i).2.2 G hG,
    fun G hG a ha => hspan a G hG ha, ?_, N₂, hrel⟩, le_max_left _ _⟩
  · intro i j hij
    simp only [hαw]
    exact e.strictMono hij
  · intro G hG
    obtain ⟨Q, rfl⟩ := hgen G hG
    have hk : ∀ k, ∃ c : Fin W.card → κ, g k - ∑ i, C (c i) * y i ∈ I := by
      intro k
      have hwl : WeightLt N ((g k).support.sup (monomialWeight N) + 1) (g k) :=
        ⟨(Finset.le_sup (f := fun k => (g k).totalDegree) (Finset.mem_univ k)).trans (le_max_right _ _),
          fun γ hγ => Nat.lt_succ_of_le (Finset.le_sup (f := monomialWeight N) hγ)⟩
      obtain ⟨c, -, hc⟩ := hspan _ (g k) (hgC k) hwl
      exact ⟨c, hc⟩
    choose c hc using hk
    refine ⟨bind₁ (fun k => ∑ i, C (c k i) * X i) Q, ?_⟩
    rw [aeval_bind₁]
    refine aeval_sub_aeval_mem_of_sub_mem I g _ (fun k => ?_) Q
    convert hc k using 2
    simp [map_sum, aeval_X, aeval_C]

end Desingularization.LogResolution.AnalyticFrames
