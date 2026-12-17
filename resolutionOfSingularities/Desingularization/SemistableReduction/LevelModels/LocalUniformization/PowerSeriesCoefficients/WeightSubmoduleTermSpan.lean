import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GeneratorProduct
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'}
variable {E : Subalgebra vk.integer K'} (hb : SpecLocalizationProperties vk) (ht : Transcendental i.fieldRange μ)
  {R' : Subalgebra vk.integer K'} (hloc : IsLocalSubalgebra R') (hle : E ≤ R') {M : ℕ} (hM : 0 < M) {c : K}
  (hu : IsUnitIn E (μ ^ M * i c)) {hinv : IsWeightInvariant i μ E} {p : Ideal E} {g : K}
  (C : LogCoordinates (localizationAtLargestHomogeneousIdeal ht hinv p) (principalIdeal (i g) (localizationAtLargestHomogeneousIdeal ht hinv p)))
  {lam : ℤ} {ν : K'} (hν : IsUnitIn R' ν) (hy0 : ∀ j, C.y j ≠ 0)
  {we : Fin C.r → ℤ} {wy : Fin C.c → ℤ} (hwe : ∀ j, HasWeight i μ (we j) (C.e j : K'))
  (hwy : ∀ j, HasWeight i μ (wy j) (C.y j)) (hνw : HasWeight i μ lam ν)
  (Gs : Finset (k × ExponentLattice C.r C.c))
  (hGensNonUnitTerm : ∀ x ∈ Gs, x ∈ extendedExponentMonoid C.monoid C.c ∧ term (laurentCharacter C.e C.y ν) x ∈ R' ∧ ¬ IsUnitIn R' (term (laurentCharacter C.e C.y ν) x))
  (hstep : ∀ l f, f ∈ weightSubmodule i μ R' l → f ∈ (termSpan (i := i) R' C.monoid (laurentCharacter C.e C.y ν) (linearWeight we wy lam) l ⊔ nonUnitWeightSubmodule (i := i) (μ := μ) hb hloc l) ⊔
      Submodule.span (weightZeroSubalgebra i R') {z | ∃ x ∈ Gs, ∃ b ∈ weightSubmodule i μ R' (l - linearWeight we wy lam x.2), z = term (laurentCharacter C.e C.y ν) x * b})

include hν hy0 hwe hwy hνw hGensNonUnitTerm hstep in
theorem weightSubmodule_le_sup_generatorPowerSpan (n : ℕ) (l : ℤ) : weightSubmodule i μ R' l ≤ (termSpan (i := i) R' C.monoid (laurentCharacter C.e C.y ν) (linearWeight we wy lam) l ⊔ nonUnitWeightSubmodule (i := i) (μ := μ) hb hloc l) ⊔
    generatorPowerSpan i μ R' C.e C.y ν (linearWeight we wy lam) Gs n l := by
  induction n with
  | zero =>
    intro f hf
    apply Submodule.mem_sup_right
    apply Submodule.subset_span
    exact ⟨0, Nat.zero_le _, f, by simpa [generatorProductWeight_zero] using hf, by rw [generatorProduct_zero, one_mul]⟩
  | succ n ih =>
    exact ih.trans (sup_le le_sup_left (generatorPowerSpan_le_sup_succ hb ht hloc C hν hy0 hwe hwy hνw Gs hGensNonUnitTerm hstep n l))

include hb hloc hle hM hu ht hν hy0 hwe hwy hνw hGensNonUnitTerm in
theorem generatorPowerSpan_le_nonUnitIdeal_smul (l : ℤ) : generatorPowerSpan i μ R' C.e C.y ν (linearWeight we wy lam) Gs (Gs.card * M + 1) l ≤
    nonUnitWeightSubmodule (i := i) (μ := μ) hb hloc l := by
  classical
  have hμ : μ ≠ 0 := MuPowerGradings.ne_zero_of_transcendental i μ ht
  rw [generatorPowerSpan, Submodule.span_le]
  rintro z ⟨α, hα, b, hbV, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, M ≤ α x := by
    by_contra h
    push Not at h
    have h1 : ∑ x, α x ≤ ∑ _x : Gs, M := Finset.sum_le_sum fun x _ => (h x).le
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at h1
    omega
  set β : Gs → ℕ := α - Pi.single x M with hβ
  have hαβ : α = β + Pi.single x M := by
    funext x'
    by_cases h : x' = x
    · subst h; simp [hβ]; omega
    · simp [hβ, h]
  have hb2 : generatorProduct C.e C.y ν Gs β * b ∈ weightSubmodule i μ R' (l - M * linearWeight we wy lam (x : k × ExponentLattice C.r C.c).2) := by
    refine ⟨R'.mul_mem (generatorProduct_mem ht C Gs hGensNonUnitTerm β) hbV.1, ?_⟩
    have := hasWeight_mul i hμ (hasWeight_generatorProduct ht C hwe hwy hνw Gs β) hbV.2
    convert this using 1
    rw [hαβ, generatorProductWeight_add, generatorProductWeight_single]; ring
  have := pow_mul_mem_nonUnitIdeal_smul_weightSubmodule hb hloc hle ht hM hu (hGensNonUnitTerm x x.2).2.1 (hGensNonUnitTerm x x.2).2.2 (hasWeight_term_laurentCharacter _ _ _ hμ hwe hwy hνw (x : k × ExponentLattice C.r C.c)) hb2
  rw [show l - M * linearWeight we wy lam (x : k × ExponentLattice C.r C.c).2 + M * linearWeight we wy lam (x : k × ExponentLattice C.r C.c).2 = l by ring] at this
  have e : generatorProduct C.e C.y ν Gs α * b = term (laurentCharacter C.e C.y ν) (x : k × ExponentLattice C.r C.c) ^ M * (generatorProduct C.e C.y ν Gs β * b) := by
    rw [hαβ, generatorProduct_add, generatorProduct_single]; ring
  rw [SetLike.mem_coe, e]; exact this

include hb hloc hle hM hu ht hν hy0 hwe hwy hνw hGensNonUnitTerm hstep in
theorem weightSubmodule_le_termSpan (hfg : ∀ l, (weightSubmodule i μ R' l).FG) (l : ℤ) :
    weightSubmodule i μ R' l ≤ termSpan (i := i) R' C.monoid (laurentCharacter C.e C.y ν) (linearWeight we wy lam) l := by
  have h1 := weightSubmodule_le_sup_generatorPowerSpan hb ht hloc C hν hy0 hwe hwy hνw Gs hGensNonUnitTerm hstep (Gs.card * M + 1) l
  have h2 : weightSubmodule i μ R' l ≤ termSpan (i := i) R' C.monoid (laurentCharacter C.e C.y ν) (linearWeight we wy lam) l ⊔
      nonUnitWeightSubmodule (i := i) (μ := μ) hb hloc l :=
    h1.trans (sup_le le_rfl ((generatorPowerSpan_le_nonUnitIdeal_smul hb ht hloc hle hM hu C hν hy0 hwe hwy hνw Gs hGensNonUnitTerm l).trans le_sup_right))
  exact Submodule.le_of_le_smul_of_le_jacobson_bot (I := nonUnitIdeal (i := i) hb hloc) (hfg l) (nonUnitIdeal_le_jacobson (i := i) hb hloc) h2

omit hGensNonUnitTerm hstep in
include hν hy0 in
theorem term_mul_mem_span_nonunitWeightZeroTerms (hQR : ∀ x ∈ extendedExponentMonoid C.monoid C.c, term (laurentCharacter C.e C.y ν) x ∈ R') {x0 : k × ExponentLattice C.r C.c} (hx0 : x0 ∈ extendedExponentMonoid C.monoid C.c)
    (hx0U : ¬ IsUnitIn R' (term (laurentCharacter C.e C.y ν) x0)) {l' : ℤ} (hl : l' + linearWeight we wy lam x0.2 = 0) {b : K'} (hbN : b ∈ termSpan (i := i) R' C.monoid (laurentCharacter C.e C.y ν) (linearWeight we wy lam) l') :
    term (laurentCharacter C.e C.y ν) x0 * b ∈ Submodule.span (weightZeroSubalgebra i R') {h | ∃ x ∈ extendedExponentMonoid C.monoid C.c, linearWeight we wy lam x.2 = 0 ∧ (x.1⁻¹, -x.2) ∉ extendedExponentMonoid C.monoid C.c ∧ h = term (laurentCharacter C.e C.y ν) x} := by
  induction hbN using Submodule.span_induction with
  | mem z' hz' =>
    obtain ⟨x', hx', hwx', rfl⟩ := hz'
    apply Submodule.subset_span
    have hp0 : x0.1 * x'.1 ≠ 0 := mul_ne_zero hx0.1 hx'.1
    refine ⟨(x0.1 * x'.1, x0.2 + x'.2), mul_add_mem_extendedExponentMonoid hx0 hx', by
      show linearWeight we wy lam (x0.2 + x'.2) = 0
      rw [map_add, hwx', add_comm]; exact hl, fun hinv => ?_,
      (term_laurentCharacter_mul _ _ _ hy0 hν.2.1 _ _).symm⟩
    apply hx0U
    have e0 := term_laurentCharacter_mul C.e C.y ν hy0 hν.2.1 ((x0.1 * x'.1, x0.2 + x'.2) : k × ExponentLattice C.r C.c) ((x0.1 * x'.1)⁻¹, -(x0.2 + x'.2))
    have e1 : term (laurentCharacter C.e C.y ν) x0 * (term (laurentCharacter C.e C.y ν) x' * term (laurentCharacter C.e C.y ν) ((x0.1 * x'.1)⁻¹, -(x0.2 + x'.2))) = 1 := by
      rw [← mul_assoc, ← term_laurentCharacter_mul _ _ _ hy0 hν.2.1, ← e0]
      show term (laurentCharacter C.e C.y ν) (x0.1 * x'.1 * (x0.1 * x'.1)⁻¹, x0.2 + x'.2 + -(x0.2 + x'.2)) = 1
      rw [mul_inv_cancel₀ hp0, add_neg_cancel, term_laurentCharacter_one, laurentCharacter_zero]
    have hx00 : term (laurentCharacter C.e C.y ν) x0 ≠ 0 := fun h => by rw [h, zero_mul] at e1; exact zero_ne_one e1
    refine ⟨hQR x0 hx0, hx00, ?_⟩
    rw [show (term (laurentCharacter C.e C.y ν) x0)⁻¹ = term (laurentCharacter C.e C.y ν) x' * term (laurentCharacter C.e C.y ν) ((x0.1 * x'.1)⁻¹, -(x0.2 + x'.2)) from
      (eq_inv_of_mul_eq_one_right e1).symm]
    exact R'.mul_mem (hQR x' hx') (hQR _ hinv)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b' _ _ ha hb'' => rw [mul_add]; exact Submodule.add_mem _ ha hb''
  | smul a b' _ hb'' =>
    have e : term (laurentCharacter C.e C.y ν) x0 * (a • b') = a • (term (laurentCharacter C.e C.y ν) x0 * b') := by
      simp only [Subalgebra.smul_def, smul_eq_mul]; ring
    rw [e]; exact Submodule.smul_mem _ a hb''

omit hstep in
include hν hy0 hGensNonUnitTerm in
theorem map_mem_span_nonunitWeightZeroTerms (hvert : ∀ a ∈ smallConstants vk K', ¬ IsUnitIn R' a)
    (hNU : ∀ l f, f ∈ R' → ¬ IsUnitIn R' f → HasWeight i μ l f → f ∈ Submodule.span (weightZeroSubalgebra i R')
      ({z | ∃ x ∈ Gs, ∃ b ∈ weightSubmodule i μ R' (l - linearWeight we wy lam x.2), z = term (laurentCharacter C.e C.y ν) x * b} ∪
        {z | ∃ a ∈ smallConstants vk K', ∃ b ∈ weightSubmodule i μ R' l, z = a * b}))
    (hspan : ∀ l, weightSubmodule i μ R' l ≤ termSpan (i := i) R' C.monoid (laurentCharacter C.e C.y ν) (linearWeight we wy lam) l)
    (hQR : ∀ x ∈ extendedExponentMonoid C.monoid C.c, term (laurentCharacter C.e C.y ν) x ∈ R') {f : K} (hf : f ∈ nonunitsIn (R'.comap (i.restrictScalars vk.integer))) :
    i f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (weightZeroSubalgebra i R') {h | ∃ x ∈ extendedExponentMonoid C.monoid C.c, linearWeight we wy lam x.2 = 0 ∧ (x.1⁻¹, -x.2) ∉ extendedExponentMonoid C.monoid C.c ∧ h = term (laurentCharacter C.e C.y ν) x} := by
  have hfR : i f ∈ R' := hf.1
  have hfU : ¬ IsUnitIn R' (i f) := fun h => hf.2 (WeightGenerators.isUnitIn_comap i h)
  have h1 := hNU 0 (i f) hfR hfU (hasWeight_zero_apply i f)
  show i f ∈ Submodule.span (weightZeroSubalgebra i R') _
  refine Submodule.span_le.2 ?_ h1
  rintro z (⟨x, hx, b, hbV, rfl⟩ | ⟨a, ha, b, hbV, rfl⟩)
  · exact term_mul_mem_span_nonunitWeightZeroTerms ht C hν hy0 hQR (hGensNonUnitTerm x hx).1 (hGensNonUnitTerm x hx).2.2 (by ring) (hspan _ hbV)
  · have haU := hvert a ha
    obtain ⟨c₀, hc₀, rfl⟩ := ha
    by_cases h0 : c₀ = 0
    · rw [h0, map_zero, zero_mul]; exact Submodule.zero_mem _
    · have hx0 : ((c₀, 0) : k × ExponentLattice C.r C.c) ∈ extendedExponentMonoid C.monoid C.c := ⟨h0, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid hc₀.le, fun _ => le_refl _⟩
      have et : term (laurentCharacter C.e C.y ν) ((c₀, 0) : k × ExponentLattice C.r C.c) = algebraMap k K' c₀ := by
        show algebraMap k K' c₀ * laurentCharacter C.e C.y ν 0 = _
        rw [laurentCharacter_zero, mul_one]
      rw [← et] at haU ⊢
      exact term_mul_mem_span_nonunitWeightZeroTerms ht C hν hy0 hQR hx0 haU (by simp) (hspan _ hbV)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
