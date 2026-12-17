import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NonUnitIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartNearGoodPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'}

def termSpan {r c : ℕ} (R' : Subalgebra vk.integer K') (Q : Set (k × (Fin r → ℤ))) (χ : ExponentLattice r c → K') (wt : ExponentLattice r c →+ ℤ)
    (l : ℤ) : Submodule (weightZeroSubalgebra i R') K' :=
  Submodule.span (weightZeroSubalgebra i R') {h | ∃ x ∈ extendedExponentMonoid Q c, wt x.2 = l ∧ h = term χ x}

def smallConstants (vk : Valuation k NNReal) (K' : Type u) [Field K'] [Algebra k K'] : Set K' := {z | ∃ c : k, vk c < 1 ∧ z = algebraMap k K' c}

section
variable {r c : ℕ} (e : Fin r → K'ˣ) (y : Fin c → K') (ν : K')
theorem term_laurentCharacter_one (x : ExponentLattice r c) : term (laurentCharacter e y ν) ((1 : k), x) = laurentCharacter e y ν x := by
  show algebraMap k K' 1 * laurentCharacter e y ν x = _
  rw [map_one, one_mul]
theorem term_laurentCharacter_mul (hy : ∀ j, y j ≠ 0) (hν : ν ≠ 0) (x x' : k × ExponentLattice r c) :
    term (laurentCharacter e y ν) (x.1 * x'.1, x.2 + x'.2) = term (laurentCharacter e y ν) x * term (laurentCharacter e y ν) x' := by
  show algebraMap k K' (x.1 * x'.1) * laurentCharacter e y ν (x.2 + x'.2) = algebraMap k K' x.1 * laurentCharacter e y ν x.2 * (algebraMap k K' x'.1 * laurentCharacter e y ν x'.2)
  rw [map_mul, laurentCharacter_add e y ν hy hν]; ring
theorem term_laurentCharacter_eq_monomialTerm (q : k × (Fin r → ℤ)) : term (laurentCharacter e y ν) (q.1, (q.2, 0, 0)) = monomialTerm e q := by
  show algebraMap k K' q.1 * laurentCharacter e y ν (q.2, 0, 0) = _
  rw [laurentCharacter_eq_laurentMonomial]; rfl
theorem hasWeight_zero_algebraMap (a : k) : HasWeight i μ 0 (algebraMap k K' a) := by
  rw [← i.commutes a]; exact hasWeight_zero_apply i _
theorem hasWeight_term_laurentCharacter (hμ : μ ≠ 0) {we : Fin r → ℤ} {wy : Fin c → ℤ} {lam : ℤ}
    (hwe : ∀ j, HasWeight i μ (we j) (e j : K')) (hwy : ∀ j, HasWeight i μ (wy j) (y j)) (hνw : HasWeight i μ lam ν)
    (x : k × ExponentLattice r c) : HasWeight i μ (linearWeight we wy lam x.2) (term (laurentCharacter e y ν) x) := by
  have := hasWeight_mul i hμ (hasWeight_zero_algebraMap (i := i) (μ := μ) x.1) (hasWeight_laurentCharacter e y ν hμ hwe hwy hνw x.2)
  rwa [zero_add] at this
end

variable {E : Subalgebra vk.integer K'} (hb : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (ht : Transcendental i.fieldRange μ)
  (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hinv : IsWeightInvariant i μ E)
  {R' : Subalgebra vk.integer K'} (hR : R' ∈ spec E) {p : Ideal E} (hp : p.IsPrime)
  (hpU : ∀ a : E, a ∈ p ↔ ¬ IsUnitIn R' (a : K')) (hE : GlobalPrincipalization.IsAffineChart E) {g : K} (hg : i g ∈ E)
  (C : LogCoordinates (localizationAtLargestHomogeneousIdeal ht hinv p) (principalIdeal (i g) (localizationAtLargestHomogeneousIdeal ht hinv p))) (hTermMemMonomialsAndNonUnitIff : LogCharts.TermMemMonomialsAndNonUnitIff vk)
  {lam : ℤ} {ν : K'} (hν : IsUnitIn R' ν) (hy0 : ∀ j, C.y j ≠ 0)
  {we : Fin C.r → ℤ} {wy : Fin C.c → ℤ} (hwe : ∀ j, HasWeight i μ (we j) (C.e j : K'))
  (hwy : ∀ j, HasWeight i μ (wy j) (C.y j)) (hνw : HasWeight i μ lam ν)

include hp hE hg hTermMemMonomialsAndNonUnitIff in
theorem exists_finset_nonunitsIn_subset_span (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) : ∃ Gs : Finset (k × ExponentLattice C.r C.c),
    (∀ x ∈ Gs, x ∈ extendedExponentMonoid C.monoid C.c ∧ ((x.1⁻¹, -x.2.1) ∉ C.monoid ∨ x.2.2.1 ≠ 0)) ∧
    nonunitsIn (localizationAtLargestHomogeneousIdeal ht hinv p) ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (localizationAtLargestHomogeneousIdeal ht hinv p) (term (laurentCharacter C.e C.y ν) '' (↑Gs : Set (k × ExponentLattice C.r C.c)) ∪ smallConstants vk K') := by
  classical
  obtain ⟨S, hS, hgen⟩ : ∃ S : Finset (k × (Fin C.r → ℤ)), (∀ s ∈ S, s ∈ C.monoid ∧ s.1 ≠ 0) ∧
      ∀ q ∈ C.monoid, (q.1⁻¹, -q.2) ∉ C.monoid → Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.GeneratedByIntegralConstantsAnd vk S q := by
    by_cases hm : C.m = 0
    · exact ⟨∅, by simp, fun q _ h => absurd (fun s => absurd s.2 (by omega)) h⟩
    · obtain ⟨S, hS, hgen⟩ := hM1 k vk C.r C.m C.t (Nat.pos_of_ne_zero hm)
      exact ⟨S, hS, fun q hq _ => hgen q hq⟩
  set Gs := (S.filter (fun s => (s.1⁻¹, -s.2) ∉ C.monoid)).image (fun s => ((s.1, (s.2, 0, 0)) : k × ExponentLattice C.r C.c)) ∪
    Finset.univ.image (fun j => (((1 : k), (0, Pi.single j 1, 0)) : k × ExponentLattice C.r C.c)) with hGs
  refine ⟨Gs, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨s, hs', rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hsS, hsi⟩ := Finset.mem_filter.1 hs'
      exact ⟨⟨(hS s hsS).2, (hS s hsS).1, fun _ => le_refl _⟩, Or.inl hsi⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      refine ⟨⟨one_ne_zero, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid, fun j' => ?_⟩, Or.inr ?_⟩
      · by_cases h : j' = j
        · subst h; simp
        · simp [h]
      · intro h; have := congrFun h j; simp at this
  · rw [C.maxl]
    apply span_subset_span_of_subset_span
    rintro f (⟨q, hqQ, hq0, hqinv, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨n, c', hc', h1, h2⟩ := hgen q hqQ hqinv
      have hT : monomialTerm C.e q = algebraMap k K' c' * ∏ s ∈ S, monomialTerm C.e s ^ n s := by
        rw [← LogCharts.LogChartsNearGoodPoints.monomialTerm_mul_prod_pow, ← h1, ← h2]
      have hsR : ∀ s ∈ S, monomialTerm C.e s ∈ localizationAtLargestHomogeneousIdeal ht hinv p := fun s hs => (monomialTerm_mem_and_mem_nonunitsIn_iff ht hinv hp hE hg C hTermMemMonomialsAndNonUnitIff (hS s hs).1 (hS s hs).2).1
      have hcR : algebraMap k K' c' ∈ localizationAtLargestHomogeneousIdeal ht hinv p := Subalgebra.algebraMap_mem _ (⟨c', hc'⟩ : vk.integer)
      by_cases hex : ∃ s ∈ S, n s ≠ 0 ∧ (s.1⁻¹, -s.2) ∉ C.monoid
      · obtain ⟨s, hs, hn, hsi⟩ := hex
        obtain ⟨m', hm'⟩ : ∃ m', n s = m' + 1 := ⟨n s - 1, by omega⟩
        have e : monomialTerm C.e q = (algebraMap k K' c' * monomialTerm C.e s ^ m' * ∏ s' ∈ S.erase s, monomialTerm C.e s' ^ n s') *
            term (laurentCharacter C.e C.y ν) (s.1, (s.2, 0, 0)) := by
          rw [hT, ← Finset.mul_prod_erase S _ hs, hm', pow_succ, term_laurentCharacter_eq_monomialTerm]; ring
        rw [e]
        refine mul_mem_span (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hcR (Subalgebra.pow_mem _ (hsR s hs) _))
          (Subalgebra.prod_mem _ fun s' hs' => Subalgebra.pow_mem _ (hsR s' (Finset.mem_of_mem_erase hs')) _))
          (subset_span _ _ (Or.inl ⟨_, ?_, rfl⟩))
        exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hs, hsi⟩)))
      · have hall : ∀ s ∈ S, n s ≠ 0 → ((s.1⁻¹, -s.2) : k × (Fin C.r → ℤ)) ∈ GlobalPrincipalization.polytopeMonoid vk C.t := fun s hs hn => by
          by_contra hsi; exact hex ⟨s, hs, hn, hsi⟩
        have hc1 : vk c' < 1 := by
          by_contra hge
          have h1' : vk c' = 1 := le_antisymm hc' (not_lt.1 hge)
          apply hqinv
          have h3 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mul_prod_pow_mem_polytopeMonoid_of_support (t := C.t) (c := c'⁻¹) (by rw [map_inv₀, h1', inv_one]) S
            (fun s => ((s.1⁻¹, -s.2) : k × (Fin C.r → ℤ))) n hall
          have e1 : q.1⁻¹ = c'⁻¹ * ∏ s ∈ S, (s.1⁻¹) ^ n s := by
            rw [h1, mul_inv, ← Finset.prod_inv_distrib]
            simp only [inv_pow]
          have e2 : -q.2 = ∑ s ∈ S, n s • (-s.2) := by
            rw [h2, ← Finset.sum_neg_distrib]
            simp only [smul_neg]
          rw [e1, e2]; exact h3
        rw [hT, mul_comm]
        exact mul_mem_span (Subalgebra.prod_mem _ fun s hs => Subalgebra.pow_mem _ (hsR s hs) _)
          (subset_span _ _ (Or.inr ⟨c', hc1, rfl⟩))
    · refine subset_span _ _ (Or.inl ⟨((1 : k), (0, Pi.single j 1, 0)), ?_, by rw [term_laurentCharacter_one, laurentCharacter_single]⟩)
      exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

include hν hνw in
theorem mem_termSpan_of_isUnitIn (hL : ∀ a w, IsUnitIn R' a → HasWeight i μ w a → ∃ n : ℤ, w = n * lam) {f : K'} {l : ℤ}
    (hfU : IsUnitIn R' f) (hf : HasWeight i μ l f) : f ∈ termSpan (i := i) R' C.monoid (laurentCharacter C.e C.y ν) (linearWeight we wy lam) l := by
  have hμ : μ ≠ 0 := MuPowerGradings.ne_zero_of_transcendental i μ ht
  obtain ⟨n, hn, hA, he⟩ := exists_weightZero_mul_zpow_of_isUnitIn hμ hν hνw hL hfU hf
  rw [he]
  have h1 : ν ^ n ∈ termSpan (i := i) R' C.monoid (laurentCharacter C.e C.y ν) (linearWeight we wy lam) l :=
    Submodule.subset_span ⟨((1 : k), (0, 0, n)), ⟨one_ne_zero, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid, fun _ => le_refl _⟩, by simp [linearWeight_apply, hn],
      by rw [term_laurentCharacter_one, laurentCharacter_eq_zpow]⟩
  have := Submodule.smul_mem _ (⟨_, hA⟩ : weightZeroSubalgebra i R') h1
  rwa [Subalgebra.smul_def] at this

include hb hG htop hR hpU hp hν hwe hwy hνw in
theorem mem_span_term_mul_of_not_isUnitIn {Gs : Finset (k × ExponentLattice C.r C.c)}
    (hGs : nonunitsIn (localizationAtLargestHomogeneousIdeal ht hinv p) ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (localizationAtLargestHomogeneousIdeal ht hinv p) (term (laurentCharacter C.e C.y ν) '' (↑Gs : Set (k × ExponentLattice C.r C.c)) ∪ smallConstants vk K'))
    {f : K'} {l : ℤ} (hfR : f ∈ R') (hfU : ¬ IsUnitIn R' f) (hf : HasWeight i μ l f) :
    f ∈ Submodule.span (weightZeroSubalgebra i R') ({z | ∃ x ∈ Gs, ∃ b ∈ weightSubmodule i μ R' (l - linearWeight we wy lam x.2), z = term (laurentCharacter C.e C.y ν) x * b} ∪
      {z | ∃ a ∈ smallConstants vk K', ∃ b ∈ weightSubmodule i μ R' l, z = a * b}) := by
  have hμ : μ ≠ 0 := MuPowerGradings.ne_zero_of_transcendental i μ ht
  have h1 := mem_nonunitsIn_of_isWeightHomogeneous hb ht hinv hR hp hpU htop hG ⟨l, hf⟩ hfR hfU
  have h2 := hGs h1
  have hS : ∀ s ∈ term (laurentCharacter C.e C.y ν) '' (↑Gs : Set (k × ExponentLattice C.r C.c)) ∪ smallConstants vk K', IsWeightHomogeneous i μ s := by
    rintro _ (⟨x, -, rfl⟩ | ⟨a, -, rfl⟩)
    · exact ⟨_, hasWeight_term_laurentCharacter _ _ _ hμ hwe hwy hνw x⟩
    · exact ⟨_, hasWeight_zero_algebraMap a⟩
  have h3 := mem_span_of_isWeightHomogeneous hb ht hinv hR hp hpU htop hG hS ⟨l, hf⟩ h2
  have h4 := mem_span_weightZeroSubalgebra_of_mem_span hb hG ht htop hinv hR hS hf h3
  refine Submodule.span_le.2 ?_ h4
  rintro z ⟨s, (⟨x, hx, rfl⟩ | ⟨a', ha', rfl⟩), a, ha, hah, hz, rfl⟩
  · by_cases h0 : a * term (laurentCharacter C.e C.y ν) x = 0
    · rw [h0]; exact Submodule.zero_mem _
    · have hw := hasWeight_sub_of_mul i ht (by rwa [mul_comm]) (hasWeight_term_laurentCharacter _ _ _ hμ hwe hwy hνw x) (by rwa [mul_comm]) hah
      exact Submodule.subset_span (Or.inl ⟨x, hx, a, ⟨ha, hw⟩, mul_comm _ _⟩)
  · by_cases h0 : a * algebraMap k K' a' = 0
    · rw [h0]; exact Submodule.zero_mem _
    · have hw := hasWeight_sub_of_mul i ht (by rwa [mul_comm]) (hasWeight_zero_algebraMap (i := i) (μ := μ) a') (by rwa [mul_comm]) hah
      rw [sub_zero] at hw
      exact Submodule.subset_span (Or.inr ⟨_, ⟨a', ha', rfl⟩, a, ⟨ha, hw⟩, mul_comm _ _⟩)

include hν hy0 hνw in
theorem term_mul_mem_termSpan {y : k × ExponentLattice C.r C.c} (hy : y ∈ extendedExponentMonoid C.monoid C.c) {l : ℤ} {b : K'}
    (hb' : b ∈ termSpan (i := i) R' C.monoid (laurentCharacter C.e C.y ν) (linearWeight we wy lam) l) :
    term (laurentCharacter C.e C.y ν) y * b ∈ termSpan (i := i) R' C.monoid (laurentCharacter C.e C.y ν) (linearWeight we wy lam) (l + linearWeight we wy lam y.2) := by
  induction hb' using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, hxl, rfl⟩ := hz
    refine Submodule.subset_span ⟨(y.1 * x.1, y.2 + x.2), mul_add_mem_extendedExponentMonoid hy hx, by
      show linearWeight we wy lam (y.2 + x.2) = _
      rw [map_add, hxl, add_comm], ?_⟩
    rw [term_laurentCharacter_mul _ _ _ hy0 hν.2.1]
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul a b _ hb =>
    have e : term (laurentCharacter C.e C.y ν) y * (a • b) = a • (term (laurentCharacter C.e C.y ν) y * b) := by
      simp only [Subalgebra.smul_def, smul_eq_mul]; ring
    rw [e]; exact Submodule.smul_mem _ a hb

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
