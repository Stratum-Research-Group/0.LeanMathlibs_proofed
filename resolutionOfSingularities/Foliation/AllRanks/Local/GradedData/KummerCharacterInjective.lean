import Foliation.AllRanks.Local.GradedData.KummerNormalisationBasics

universe u

namespace Foliation.AllRanks.Local.GradedData

set_option linter.style.haveILetI false

open Compat.Torification Statement.CompleteModels Curves.GlobalStep Curves.LocalToGlobal

theorem kummerCharacterInjectiveOnInertia : KummerCharacterInjectiveOnInertia.{u} := by
  intro k K L _ _ _ _ _ _ _ _ y r m G n ζ Ot M hS hW
  obtain rfl := eq_otv_of_kummerRootData hS
  have hn0 := root_ne_zero_of_partOfRegularParametersAt hW
  obtain ⟨-, -, -, -, hm, -, hn, hζ, hadj, -⟩ := hS
  have hnm : ∀ i, ∃ g : K, n i ^ m = algebraMap K L g := fun i => ⟨G i, hn i⟩
  have hgen : IntermediateField.adjoin K (Set.range n ∪ {z : L | z ^ m = 1}) = ⊤ := by
    rw [eq_top_iff, ← hadj]
    refine IntermediateField.adjoin.mono K _ _ ?_
    rintro x (rfl | hx)
    · exact Or.inr hζ.pow_eq_one
    · exact Or.inl hx
  refine ⟨fun σ i => ⟨kummerRootRatio_pow_eq_one m hn0 hnm σ i, map_root_eq_kummerRootRatio_mul hn0 σ i⟩,
    fun σ τ hσ _ i => kummerRootRatio_mul m hn0 hnm σ τ (fixesRootsOfUnity_of_inInertiaAt hm hW.1 σ hσ) i, fun σ hσ h1 => ?_⟩
  refine eq_of_kummerRootRatio_eq m hn0 hgen σ 1 (fixesRootsOfUnity_of_inInertiaAt hm hW.1 σ hσ) (fun z _ => AlgEquiv.one_apply z) fun i => ?_
  have h := h1 i
  simp only [kummerCharacter] at h
  show σ (n i) / n i = (1 : L ≃ₐ[K] L) (n i) / n i
  rw [h, AlgEquiv.one_apply, div_self (hn0 i)]

section span

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem mem_span_laurentMonomials_of_mem_adjoin {r m : ℕ} (hm : 0 < m) {n : Fin r → L} (hn0 : ∀ i, n i ≠ 0)
    (hnm : ∀ i, ∃ g : K, n i ^ m = algebraMap K L g) {h : L}
    (hh : h ∈ IntermediateField.adjoin K (Set.range n)) :
    h ∈ Submodule.span K (Set.range (kummerMonomial n)) := by
  set W := Submodule.span K (Set.range (kummerMonomial n))
  have halg : ∀ x ∈ Set.range n, IsAlgebraic K x := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨g, hg⟩ := hnm i
    exact (IsIntegral.of_pow hm (by rw [hg]; exact isIntegral_algebraMap)).isAlgebraic
  have hh' : h ∈ (IntermediateField.adjoin K (Set.range n)).toSubalgebra := hh
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg] at hh'
  clear hh
  have hmulmon : ∀ a, ∀ y ∈ W, kummerMonomial n a * y ∈ W := by
    intro a y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      rw [← kummerMonomial_add hn0]; exact Submodule.subset_span ⟨_, rfl⟩
    | zero => rw [mul_zero]; exact W.zero_mem
    | add y z _ _ hy hz => rw [mul_add]; exact W.add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact W.smul_mem c hy
  have hmul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W := by
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact hmulmon _ y hy
    | zero => rw [zero_mul]; exact W.zero_mem
    | add x z _ _ hx hz => rw [add_mul]; exact W.add_mem hx hz
    | smul c x _ hx => rw [smul_mul_assoc]; exact W.smul_mem c hx
  induction hh' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have : n i = kummerMonomial n (Pi.single i 1) := by
      simp [kummerMonomial, Pi.single_apply, Finset.prod_ite_eq']
    rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, ← kummerMonomial_zero (n := n)]
    exact W.smul_mem c (Submodule.subset_span ⟨_, rfl⟩)
  | add x y _ _ hx hy => exact W.add_mem hx hy
  | mul x y _ _ hx hy => exact hmul x hx y hy

end span

theorem kummerFieldMonomialDecomposition : KummerFieldMonomialDecomposition.{u} := by
  intro k K L _ _ _ _ _ _ _ _ y r m G n ζ Ot M hH
  obtain ⟨hS, hW, hnorm⟩ := hH
  obtain rfl := eq_otv_of_kummerRootData hS
  have hn0 := root_ne_zero_of_partOfRegularParametersAt hW
  have H : IsKummerGradingDatum m n (inertiaSubgroup y M) (baseRingInExtension (L := L) y) := hyp_of_normalised_partOfRegularParametersAt hS hW (fun a ha => (hnorm a).2 ha)
  obtain ⟨-, hFin⟩ := isGalois_of_kummerRootData hS
  haveI := hFin
  haveI : Fintype (inertiaSubgroup y M) := Fintype.ofFinite _
  refine ⟨fun h hh => ?_, fun s c hs hsum a ha => ?_⟩
  · obtain ⟨d, hd⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1
      (mem_span_laurentMonomials_of_mem_adjoin H.one_le hn0 H.pow_mem_range hh)
    refine ⟨d.support, d, ?_⟩
    rw [← hd, Finsupp.sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Algebra.smul_def]; rfl
  · classical
    have hsum' : ∑ b ∈ s, algebraMap K L (c b) * kummerMonomial n b = 0 := hsum
    have e := congrArg (characterProjector n (inertiaSubgroup y M) a) hsum'
    rw [map_sum, map_zero] at e
    have key : ∀ b ∈ s, characterProjector n (inertiaSubgroup y M) a (algebraMap K L (c b) * kummerMonomial n b) =
        if b = a then algebraMap K L (c b) * kummerMonomial n b else 0 := by
      intro b hb
      rw [characterProjector_algebraMap_mul_kummerMonomial H]
      by_cases hba : b = a
      · subst hba
        rw [if_pos rfl, if_pos (by rw [add_neg_cancel]; exact (kummerCharacterKernel H.ne_zero _).zero_mem)]
      · rw [if_neg hba, if_neg]
        intro hmem
        apply hs b hb a ha hba
        rw [sub_eq_add_neg]
        exact fun σ hσ => hmem σ hσ
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq', if_pos ha] at e
    rcases mul_eq_zero.1 e with h0 | h0
    · exact (map_eq_zero_iff _ (algebraMap K L).injective).1 h0
    · exact absurd h0 (kummerMonomial_ne_zero hn0 a)

end Foliation.AllRanks.Local.GradedData
