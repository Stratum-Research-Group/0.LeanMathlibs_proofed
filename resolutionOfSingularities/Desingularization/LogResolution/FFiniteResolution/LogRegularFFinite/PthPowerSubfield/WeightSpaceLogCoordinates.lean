import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.TorusFamilies.GeneratorProducts
import Desingularization.LogResolution.TorusFamilies.CharacterMonomial
import Mathlib.RingTheory.MvPolynomial.Basic
import Desingularization.LogResolution.TorusFamilies.TorificCharts
import Desingularization.LogResolution.TorusFamilies.LaurentMonomialUnit
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification Desingularization.Families Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing
universe u

def ExistsHomogeneousLogCoord (k : Type u) [Field k] : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} (G : Desingularization.LogRegularModels.TorusGrading k K j)
    (π : Desingularization.LogRegularModels.IdealSheaf k K) (A R : Subalgebra k K) (S : Set K), Desingularization.LogRegularModels.IsAffineChart A → G.IsInvariant A → R ∈ Desingularization.LogRegularModels.spec A →
  Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.spanIn R {f | f ∈ A ∧ f ∈ Desingularization.LogRegularModels.nonUnits R ∧ IsHomogeneous G f} → S ⊆ A → (∀ f ∈ S, IsHomogeneous G f) → (∃ f ∈ S, f ≠ 0) →
  π R = Desingularization.LogRegularModels.spanIn R S → ∀ c : LogCoordinatesFFinite R (π R), ∃ c' : LogCoordinatesFFinite R (π R), (∀ i, IsHomogeneous G (c'.e i : K)) ∧
    ∀ i, IsHomogeneous G (c'.y i)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.WeightSpaceCharacterSpan
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification Desingularization.Families Desingularization.LogResolution.Torification.HomogeneousLogCoords Desingularization.LogResolution.Torification.HomogeneousCoordinates Desingularization.LogResolution.FrameTowers Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isWeakLogChartRing_of_isLogChartRing {π : Desingularization.LogRegularModels.IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
    {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ} (h : IsLogChartRing π A e Q y W a₀) :
    IsWeakLogChartRing π A e Q y W a₀ :=
  ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩

section
variable {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra k K'}
variable (hb : LocalizationAxioms k) (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E)
  {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E) {p : Ideal E} (hp : p.IsPrime)
  (hpU : ∀ a : E, a ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R' (a : K'))
  (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
include hb hp

include hR hpU in
theorem isLogRegularFFinite_localizationMaxHomogeneousSubideal (hGC : GoodPointHasLogChartRing k) (hCG : WeakLogChartRingPointsGood k) (hE : Desingularization.LogRegularModels.IsAffineChart E) {g : K} (hg : i g ∈ E)
    (hgood : IsLogRegularFFinite (principalIdeal (i g)) R') : IsLogRegularFFinite (principalIdeal (i g)) (localizationMaxHomogeneousSubideal ht hinv p) := by
  obtain ⟨C⟩ := hgood
  obtain ⟨s, hs, hsU, a₀, hLC⟩ := hGC K' (principalIdeal (i g)) E R' hE hR
    ⟨{i g}, Set.finite_singleton _, ⟨Set.singleton_subset_iff.2 hg, fun R _ => rfl⟩⟩ C
  have hle : R' ≤ localizationMaxHomogeneousSubideal ht hinv p := le_localizationMaxHomogeneousSubideal hb ht hinv hR hp hpU
  have hmid : localizationMaxHomogeneousSubideal ht hinv p ∈ Desingularization.LogRegularModels.spec (away E s) := by
    refine hb.mid (localizationMaxHomogeneousSubideal_mem_spec ht hinv hp) (fun x hx => Algebra.subset_adjoin (Or.inl hx)) ?_
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact le_localizationAt E _ hx
    · rw [Set.mem_singleton_iff.1 hx]; exact hle hsU.2.2
  exact hCG K' (principalIdeal (i g)) (away E s) _ _ _ _ _ _ _ _ (isWeakLogChartRing_of_isLogChartRing hLC) _ hmid

include htop in
theorem exists_logCoord_isPowerHomogeneous (hExistsHomogeneousLogCoord : ExistsHomogeneousLogCoord k) (hE : Desingularization.LogRegularModels.IsAffineChart E) {g : K} (hg : i g ∈ E) (hg0 : g ≠ 0)
    (hgood : IsLogRegularFFinite (principalIdeal (i g)) (localizationMaxHomogeneousSubideal ht hinv p)) :
    ∃ C : LogCoordinatesFFinite (localizationMaxHomogeneousSubideal ht hinv p) (principalIdeal (i g) (localizationMaxHomogeneousSubideal ht hinv p)), (∀ j, IsPowerHomogeneous i μ (C.e j : K')) ∧
      (∀ j, IsPowerHomogeneous i μ (C.y j)) := by
  obtain ⟨C⟩ := hgood
  obtain ⟨C', h1, h2⟩ := hExistsHomogeneousLogCoord (muGrading i ht htop) (principalIdeal (i g)) E (localizationMaxHomogeneousSubideal ht hinv p) {i g} hE
    (muGrading_isInvariant i ht htop hinv) (localizationMaxHomogeneousSubideal_mem_spec ht hinv hp) (nonUnits_localization_eq_spanIn_homogeneous hb ht hinv hp htop)
    (Set.singleton_subset_iff.2 hg)
    (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact (isHomogeneous_muGrading_iff i ht htop _).2 ⟨0, hasPowerWeight_zero_map i g⟩)
    ⟨i g, rfl, (map_ne_zero i).2 hg0⟩ rfl C
  exact ⟨C', fun j => (isHomogeneous_muGrading_iff i ht htop _).1 (h1 j), fun j => (isHomogeneous_muGrading_iff i ht htop _).1 (h2 j)⟩
end

section
variable {i : K →ₐ[k] K'} {μ : K'}
variable {E : Subalgebra k K'} (hb : LocalizationAxioms k) (hG : GradingProperties k) (ht : Transcendental i.fieldRange μ)
  (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hinv : IsPowerInvariant i μ E)
  {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E) {p : Ideal E} (hp : p.IsPrime)
  (hpU : ∀ a : E, a ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R' (a : K')) (hE : Desingularization.LogRegularModels.IsAffineChart E) {g : K} (hg : i g ∈ E)
  (C : LogCoordinatesFFinite (localizationMaxHomogeneousSubideal ht hinv p) (principalIdeal (i g) (localizationMaxHomogeneousSubideal ht hinv p))) (hLogMonomialNonunitIff : LogMonomialIsMonomialNonunitIff k)

include hp hE hg hLogMonomialNonunitIff in
theorem laurentMonomial_mem_and_mem_nonUnits_iff_ne_zero {a : Fin C.r → ℤ} (ha : a ∈ C.Q) :
    LogCharts.laurentMonomial C.e a ∈ localizationMaxHomogeneousSubideal ht hinv p ∧ (LogCharts.laurentMonomial C.e a ∈ Desingularization.LogRegularModels.nonUnits (localizationMaxHomogeneousSubideal ht hinv p) ↔ a ≠ 0) := by
  have hsub : principalIdeal (i g) (localizationMaxHomogeneousSubideal ht hinv p) ⊆ localizationMaxHomogeneousSubideal ht hinv p :=
    spanIn_subset_subalgebra (Set.singleton_subset_iff.2 (le_localizationAt E _ hg))
  obtain ⟨h1, h2⟩ := hLogMonomialNonunitIff K' (principalIdeal (i g)) (localizationMaxHomogeneousSubideal ht hinv p) (isPoint_localizationMaxHomogeneousSubideal ht hinv hp hE) hsub C a ha
  exact ⟨h1.1, h2⟩

theorem parameters_mem_nonUnits (j : Fin C.c) : C.y j ∈ Desingularization.LogRegularModels.nonUnits (localizationMaxHomogeneousSubideal ht hinv p) := by
  rw [C.maxl]; exact subset_spanIn _ _ (Or.inr ⟨j, rfl⟩)

variable (hey : ∀ j, IsPowerHomogeneous i μ (C.e j : K')) (hyy : ∀ j, IsPowerHomogeneous i μ (C.y j))
include hey in
theorem isPowerHomogeneous_laurentMonomial (a : Fin C.r → ℤ) : IsPowerHomogeneous i μ (LogCharts.laurentMonomial C.e a) := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  choose we hwe using hey
  rw [laurentMonomial_eq_prod]
  exact ⟨_, hasPowerWeight_prod i hμ _ _ _ fun j _ => hasPowerWeight_zpow i hμ (hwe j) (a j)⟩

variable {lam : ℤ} {ν : K'} (hν : Desingularization.LogRegularModels.IsUnitIn R' ν)
include hb hG htop hR hpU hp hE hg hLogMonomialNonunitIff hey hyy hν

theorem characterMonomial_mem {x : ExponentLattice C.r C.c} (hx : x ∈ extendedMonoid C.Q C.c) : characterMonomial C.e C.y ν x ∈ R' := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  refine R'.mul_mem (R'.mul_mem ?_ ?_) (LaurentEvaluation.zpow_mem_of_isUnitIn hν _)
  · exact mem_of_mem_localization_of_isPowerHomogeneous hb ht hinv hR hp hpU htop hG (isPowerHomogeneous_laurentMonomial ht hinv C hey _) (laurentMonomial_mem_and_mem_nonUnits_iff_ne_zero ht hinv hp hE hg C hLogMonomialNonunitIff hx.1).1
  · refine Subalgebra.prod_mem _ fun j _ => ?_
    have hyR : C.y j ∈ R' := mem_of_mem_localization_of_isPowerHomogeneous hb ht hinv hR hp hpU htop hG (hyy j) (parameters_mem_nonUnits ht hinv C j).1
    have := hx.2 j
    rw [← Int.toNat_of_nonneg this, zpow_natCast]
    exact R'.pow_mem hyR _

theorem characterMonomial_mem_nonUnits (hy0 : ∀ j, C.y j ≠ 0) {x : ExponentLattice C.r C.c} (hx : x ∈ extendedMonoid C.Q C.c) (hx0 : x.1 ≠ 0 ∨ x.2.1 ≠ 0) :
    characterMonomial C.e C.y ν x ∈ Desingularization.LogRegularModels.nonUnits (localizationMaxHomogeneousSubideal ht hinv p) := by
  have hloc : IsLocalSubring (localizationMaxHomogeneousSubideal ht hinv p) := (hb.spec_iff.1 (localizationMaxHomogeneousSubideal_mem_spec ht hinv hp)).1
  have hle := le_localizationMaxHomogeneousSubideal hb ht hinv hR hp hpU
  rcases hx0 with h | h
  · have e : x = (x.1, 0, 0) + (0, x.2.1, x.2.2) := by ext <;> simp
    rw [e, characterMonomial_add _ _ _ hy0 hν.2.1, characterMonomial_eq_laurentMonomial, mul_comm]
    refine mul_mem_nonUnits hb hloc (hle (characterMonomial_mem hb hG ht htop hinv hR hp hpU hE hg C hLogMonomialNonunitIff hey hyy hν ?_))
      ((laurentMonomial_mem_and_mem_nonUnits_iff_ne_zero ht hinv hp hE hg C hLogMonomialNonunitIff hx.1).2.2 h)
    exact ⟨C.Q.zero_mem, hx.2⟩
  · obtain ⟨j, hj⟩ : ∃ j, x.2.1 j ≠ 0 := by
      by_contra hc; push Not at hc; exact h (funext hc)
    have hpos : 1 ≤ x.2.1 j := by have := hx.2 j; omega
    have e : x = (x - (0, Pi.single j 1, 0)) + (0, Pi.single j 1, 0) := by simp
    rw [e, characterMonomial_add _ _ _ hy0 hν.2.1, characterMonomial_single]
    refine mul_mem_nonUnits hb hloc (hle (characterMonomial_mem hb hG ht htop hinv hR hp hpU hE hg C hLogMonomialNonunitIff hey hyy hν ?_))
      (parameters_mem_nonUnits ht hinv C j)
    refine ⟨by simpa using hx.1, fun j' => ?_⟩
    by_cases hjj : j' = j
    · subst hjj; simp; omega
    · simp [Pi.single_apply, hjj]; exact hx.2 j'

end

section
variable {i : K →ₐ[k] K'} {μ : K'}
variable {E : Subalgebra k K'} (hb : LocalizationAxioms k) (hG : GradingProperties k) (ht : Transcendental i.fieldRange μ)
  (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hinv : IsPowerInvariant i μ E)
  {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E) {p : Ideal E} (hp : p.IsPrime)
  (hpU : ∀ a : E, a ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R' (a : K')) (hE : Desingularization.LogRegularModels.IsAffineChart E) {g : K} (hg : i g ∈ E)
  (C : LogCoordinatesFFinite (localizationMaxHomogeneousSubideal ht hinv p) (principalIdeal (i g) (localizationMaxHomogeneousSubideal ht hinv p))) (hLogMonomialNonunitIff : LogMonomialIsMonomialNonunitIff k)
  {lam : ℤ} {ν : K'} (hν : Desingularization.LogRegularModels.IsUnitIn R' ν) (hy0 : ∀ j, C.y j ≠ 0)
  {we : Fin C.r → ℤ} {wy : Fin C.c → ℤ} (hwe : ∀ j, HasPowerWeight i μ (we j) (C.e j : K'))
  (hwy : ∀ j, HasPowerWeight i μ (wy j) (C.y j)) (hνw : HasPowerWeight i μ lam ν)

include hp hE hg hLogMonomialNonunitIff in
theorem exists_finset_nonUnits_subset_spanIn_characterMonomial : ∃ Gs : Finset (ExponentLattice C.r C.c), (∀ x ∈ Gs, x ∈ extendedMonoid C.Q C.c ∧ (x.1 ≠ 0 ∨ x.2.1 ≠ 0)) ∧
    Desingularization.LogRegularModels.nonUnits (localizationMaxHomogeneousSubideal ht hinv p) ⊆ Desingularization.LogRegularModels.spanIn (localizationMaxHomogeneousSubideal ht hinv p) (characterMonomial C.e C.y ν '' ↑Gs) := by
  classical
  obtain ⟨T, hT, -⟩ := C.fg.exists_minimal_closure_eq
  set Gs := (T.filter (· ≠ 0)).image (fun t => ((t, 0, 0) : ExponentLattice C.r C.c)) ∪
    Finset.univ.image (fun j => ((0, Pi.single j 1, 0) : ExponentLattice C.r C.c)) with hGs
  refine ⟨Gs, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨t, ht', rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨htT, ht0⟩ := Finset.mem_filter.1 ht'
      exact ⟨⟨hT ▸ AddSubmonoid.subset_closure htT, fun _ => le_refl _⟩, Or.inl ht0⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      refine ⟨⟨C.Q.zero_mem, fun j' => ?_⟩, Or.inr ?_⟩
      · by_cases h : j' = j
        · subst h; simp
        · simp [h]
      · intro h; have := congrFun h j; simp at this
  · rw [C.maxl]
    apply spanIn_subset_of_subset_spanIn
    rintro f (⟨a, haQ, ha0, rfl⟩ | ⟨j, rfl⟩)
    · have key : ∀ b (hbm : b ∈ AddSubmonoid.closure (T : Set (Fin C.r → ℤ))),
          b = 0 ∨ LogCharts.laurentMonomial C.e b ∈ Desingularization.LogRegularModels.spanIn (localizationMaxHomogeneousSubideal ht hinv p) (characterMonomial C.e C.y ν '' ↑Gs) := by
        intro b hbm
        induction hbm using AddSubmonoid.closure_induction with
        | mem t htT =>
          by_cases h : t = 0
          · exact Or.inl h
          · refine Or.inr (subset_spanIn _ _ ⟨(t, 0, 0), ?_, characterMonomial_eq_laurentMonomial _ _ _ t⟩)
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨htT, h⟩))
        | zero => exact Or.inl rfl
        | add x y hx hy ihx ihy =>
          rcases ihx with rfl | hx'
          · simpa using ihy
          · right
            rw [laurentMonomial_add, mul_comm]
            exact mul_mem_spanIn (laurentMonomial_mem_and_mem_nonUnits_iff_ne_zero ht hinv hp hE hg C hLogMonomialNonunitIff (hT ▸ hy)).1 hx'
      rcases key a (hT ▸ haQ) with h | h
      · exact absurd h ha0
      · exact h
    · refine subset_spanIn _ _ ⟨(0, Pi.single j 1, 0), ?_, characterMonomial_single _ _ _ j⟩
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

include hν hνw in
theorem mem_characterSpan_of_isUnitIn (hL : ∀ a w, Desingularization.LogRegularModels.IsUnitIn R' a → HasPowerWeight i μ w a → ∃ n : ℤ, w = n * lam) {f : K'} {l : ℤ}
    (hfU : Desingularization.LogRegularModels.IsUnitIn R' f) (hf : HasPowerWeight i μ l f) : f ∈ characterSpan (i := i) R' C.Q (characterMonomial C.e C.y ν) (linearWeight we wy lam) l := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  obtain ⟨n, hn, hA, he⟩ := exists_eq_mul_zpow_of_isUnitIn hμ hν hνw hL hfU hf
  rw [he]
  have h1 : ν ^ n ∈ characterSpan (i := i) R' C.Q (characterMonomial C.e C.y ν) (linearWeight we wy lam) l :=
    Submodule.subset_span ⟨(0, 0, n), ⟨C.Q.zero_mem, fun _ => le_refl _⟩, by simp [linearWeight_apply, hn],
      (characterMonomial_nu _ _ _ n).symm⟩
  have := Submodule.smul_mem _ (⟨_, hA⟩ : weightZeroSubalgebra i R') h1
  rwa [Subalgebra.smul_def] at this

include hb hG htop hR hpU hp hν hwe hwy hνw in
theorem mem_span_characterMonomial_mul_weightSpace {Gs : Finset (ExponentLattice C.r C.c)}
    (hGs : Desingularization.LogRegularModels.nonUnits (localizationMaxHomogeneousSubideal ht hinv p) ⊆ Desingularization.LogRegularModels.spanIn (localizationMaxHomogeneousSubideal ht hinv p) (characterMonomial C.e C.y ν '' ↑Gs))
    {f : K'} {l : ℤ} (hfR : f ∈ R') (hfU : ¬ Desingularization.LogRegularModels.IsUnitIn R' f) (hf : HasPowerWeight i μ l f) :
    f ∈ Submodule.span (weightZeroSubalgebra i R') {z | ∃ x ∈ Gs, ∃ b ∈ weightSpace i μ R' (l - linearWeight we wy lam x), z = characterMonomial C.e C.y ν x * b} := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  have h1 := mem_nonUnits_localization_of_isPowerHomogeneous hb ht hinv hR hp hpU htop hG ⟨l, hf⟩ hfR hfU
  have h2 := hGs h1
  have hS : ∀ s ∈ characterMonomial C.e C.y ν '' ↑Gs, IsPowerHomogeneous i μ s := by
    rintro _ ⟨x, -, rfl⟩; exact ⟨_, hasPowerWeight_characterMonomial _ _ _ hμ hwe hwy hνw x⟩
  have h3 := mem_spanIn_of_mem_spanIn_localization hb ht hinv hR hp hpU htop hG hS ⟨l, hf⟩ h2
  have h4 := mem_span_weightZeroSubalgebra_of_mem_spanIn hb hG ht htop hinv hR hS hf h3
  refine Submodule.span_le.2 ?_ h4
  rintro z ⟨s, ⟨x, hx, rfl⟩, a, ha, hah, hz, rfl⟩
  by_cases h0 : a * characterMonomial C.e C.y ν x = 0
  · rw [h0]; exact Submodule.zero_mem _
  · have hw := hasPowerWeight_of_mul i ht (by rwa [mul_comm]) (hasPowerWeight_characterMonomial _ _ _ hμ hwe hwy hνw x) (by rwa [mul_comm]) hah
    exact Submodule.subset_span ⟨x, hx, a, ⟨ha, hw⟩, mul_comm _ _⟩

include hν hy0 hνw in
theorem characterMonomial_mul_mem_characterSpan {y : ExponentLattice C.r C.c} (hy : y ∈ extendedMonoid C.Q C.c) {l : ℤ} {b : K'}
    (hb' : b ∈ characterSpan (i := i) R' C.Q (characterMonomial C.e C.y ν) (linearWeight we wy lam) l) :
    characterMonomial C.e C.y ν y * b ∈ characterSpan (i := i) R' C.Q (characterMonomial C.e C.y ν) (linearWeight we wy lam) (l + linearWeight we wy lam y) := by
  induction hb' using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, hxl, rfl⟩ := hz
    refine Submodule.subset_span ⟨y + x, add_mem_extendedMonoid hy hx, by rw [map_add, hxl, add_comm], ?_⟩
    rw [characterMonomial_add _ _ _ hy0 hν.2.1]
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul a b _ hb =>
    have e : characterMonomial C.e C.y ν y * (a • b) = a • (characterMonomial C.e C.y ν y * b) := by
      simp only [Subalgebra.smul_def, smul_eq_mul]; ring
    rw [e]; exact Submodule.smul_mem _ a hb

end

section
variable {i : K →ₐ[k] K'} {μ : K'}
variable {E : Subalgebra k K'} (hb : LocalizationAxioms k) (ht : Transcendental i.fieldRange μ)
  {R' : Subalgebra k K'} (hloc : IsLocalSubring R') (hle : E ≤ R') {M : ℕ} (hM : 0 < M) {c : K}
  (hu : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c)) {hinv : IsPowerInvariant i μ E} {p : Ideal E} {g : K}
  (C : LogCoordinatesFFinite (localizationMaxHomogeneousSubideal ht hinv p) (principalIdeal (i g) (localizationMaxHomogeneousSubideal ht hinv p)))
  {lam : ℤ} {ν : K'} (hν : Desingularization.LogRegularModels.IsUnitIn R' ν) (hy0 : ∀ j, C.y j ≠ 0)
  {we : Fin C.r → ℤ} {wy : Fin C.c → ℤ} (hwe : ∀ j, HasPowerWeight i μ (we j) (C.e j : K'))
  (hwy : ∀ j, HasPowerWeight i μ (wy j) (C.y j)) (hνw : HasPowerWeight i μ lam ν)
  (Gs : Finset (ExponentLattice C.r C.c))
  (hGensNonunitMonomial : ∀ x ∈ Gs, x ∈ extendedMonoid C.Q C.c ∧ characterMonomial C.e C.y ν x ∈ R' ∧ ¬ Desingularization.LogRegularModels.IsUnitIn R' (characterMonomial C.e C.y ν x))

include hν hy0 hνw in
theorem generatorPowerSpan_le_characterSpan_sup_succ (hstep : ∀ l f, f ∈ weightSpace i μ R' l → f ∈ characterSpan (i := i) R' C.Q (characterMonomial C.e C.y ν) (linearWeight we wy lam) l ⊔
      Submodule.span (weightZeroSubalgebra i R') {z | ∃ x ∈ Gs, ∃ b ∈ weightSpace i μ R' (l - linearWeight we wy lam x), z = characterMonomial C.e C.y ν x * b})
    (hGQ : ∀ x ∈ Gs, x ∈ extendedMonoid C.Q C.c) (n : ℕ) (l : ℤ) :
    generatorPowerSpan i μ R' C.e C.y ν (linearWeight we wy lam) Gs n l ≤
      characterSpan (i := i) R' C.Q (characterMonomial C.e C.y ν) (linearWeight we wy lam) l ⊔ generatorPowerSpan i μ R' C.e C.y ν (linearWeight we wy lam) Gs (n + 1) l := by
  classical
  rw [generatorPowerSpan, Submodule.span_le]
  rintro z ⟨α, hα, b, hbV, rfl⟩
  obtain ⟨b1, hb1, b2, hb2, rfl⟩ := Submodule.mem_sup.1 (hstep _ b hbV)
  rw [mul_add]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · rw [generatorProd_eq_characterMonomial_sum _ _ _ _ hy0 hν.2.1]
    have hQ : ∑ x : Gs, α x • (x : ExponentLattice C.r C.c) ∈ extendedMonoid C.Q C.c :=
      sum_mem_extendedMonoid _ _ fun x _ => nsmul_mem_extendedMonoid (hGQ x x.2) _
    have := characterMonomial_mul_mem_characterSpan ht hinv C hν hy0 hνw hQ hb1
    convert this using 2
    rw [← generatorProdWeight_eq_weight_sum]; ring
  · clear hbV
    induction hb2 using Submodule.span_induction with
    | mem z' hz' =>
      obtain ⟨x, hx, b', hb', rfl⟩ := hz'
      apply Submodule.subset_span
      refine ⟨α + Pi.single ⟨x, hx⟩ 1, ?_, b', ?_, ?_⟩
      · simp only [Pi.add_apply]
        rw [Finset.sum_add_distrib, Finset.sum_pi_single', if_pos (Finset.mem_univ _)]; omega
      · convert hb' using 2; rw [generatorProdWeight_add, generatorProdWeight_single]; push_cast; ring
      · rw [generatorProd_add, generatorProd_single]; ring
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add a b' _ _ ha hb'' => rw [mul_add]; exact Submodule.add_mem _ ha hb''
    | smul a b' _ hb'' =>
      have e : generatorProd C.e C.y ν Gs α * (a • b') = a • (generatorProd C.e C.y ν Gs α * b') := by
        simp only [Subalgebra.smul_def, smul_eq_mul]; ring
      rw [e]; exact Submodule.smul_mem _ a hb''

end

section
variable {i : K →ₐ[k] K'} {μ : K'}
variable {E : Subalgebra k K'} (hb : LocalizationAxioms k) (ht : Transcendental i.fieldRange μ)
  {R' : Subalgebra k K'} (hloc : IsLocalSubring R') (hle : E ≤ R') {M : ℕ} (hM : 0 < M) {c : K}
  (hu : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c)) {hinv : IsPowerInvariant i μ E} {p : Ideal E} {g : K}
  (C : LogCoordinatesFFinite (localizationMaxHomogeneousSubideal ht hinv p) (principalIdeal (i g) (localizationMaxHomogeneousSubideal ht hinv p)))
  {lam : ℤ} {ν : K'} (hν : Desingularization.LogRegularModels.IsUnitIn R' ν) (hy0 : ∀ j, C.y j ≠ 0)
  {we : Fin C.r → ℤ} {wy : Fin C.c → ℤ} (hwe : ∀ j, HasPowerWeight i μ (we j) (C.e j : K'))
  (hwy : ∀ j, HasPowerWeight i μ (wy j) (C.y j)) (hνw : HasPowerWeight i μ lam ν)
  (Gs : Finset (ExponentLattice C.r C.c))
  (hGensNonunitMonomial : ∀ x ∈ Gs, x ∈ extendedMonoid C.Q C.c ∧ characterMonomial C.e C.y ν x ∈ R' ∧ ¬ Desingularization.LogRegularModels.IsUnitIn R' (characterMonomial C.e C.y ν x))
  (hstep : ∀ l f, f ∈ weightSpace i μ R' l → f ∈ characterSpan (i := i) R' C.Q (characterMonomial C.e C.y ν) (linearWeight we wy lam) l ⊔
      Submodule.span (weightZeroSubalgebra i R') {z | ∃ x ∈ Gs, ∃ b ∈ weightSpace i μ R' (l - linearWeight we wy lam x), z = characterMonomial C.e C.y ν x * b})

include hν hy0 hνw hGensNonunitMonomial hstep in
theorem weightSpace_le_characterSpan_sup_generatorPowerSpan (n : ℕ) (l : ℤ) : weightSpace i μ R' l ≤ characterSpan (i := i) R' C.Q (characterMonomial C.e C.y ν) (linearWeight we wy lam) l ⊔
    generatorPowerSpan i μ R' C.e C.y ν (linearWeight we wy lam) Gs n l := by
  induction n with
  | zero =>
    intro f hf
    apply Submodule.mem_sup_right
    apply Submodule.subset_span
    exact ⟨0, Nat.zero_le _, f, by simpa [generatorProdWeight_zero] using hf, by rw [generatorProd_zero, one_mul]⟩
  | succ n ih =>
    exact ih.trans (sup_le le_sup_left (generatorPowerSpan_le_characterSpan_sup_succ ht C hν hy0 hνw Gs hstep (fun x hx => (hGensNonunitMonomial x hx).1) n l))

include hb hloc hle hM hu ht hν hy0 hwe hwy hνw hGensNonunitMonomial in
theorem generatorPowerSpan_le_nonunitsIdeal_smul_weightSpace (l : ℤ) : generatorPowerSpan i μ R' C.e C.y ν (linearWeight we wy lam) Gs (Gs.card * M + 1) l ≤
    nonunitsIdeal (i := i) hb hloc • weightSpace i μ R' l := by
  classical
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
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
  have hgpR : ∀ γ : Gs → ℕ, generatorProd C.e C.y ν Gs γ ∈ R' := fun γ =>
    Subalgebra.prod_mem _ fun x _ => R'.pow_mem (hGensNonunitMonomial x x.2).2.1 _
  have hgpw : ∀ γ : Gs → ℕ, HasPowerWeight i μ (generatorProdWeight Gs (linearWeight we wy lam) γ) (generatorProd C.e C.y ν Gs γ) := fun γ =>
    hasPowerWeight_prod i hμ _ _ _ fun x _ => hasPowerWeight_pow i hμ (hasPowerWeight_characterMonomial _ _ _ hμ hwe hwy hνw x) (γ x)
  have hb2 : generatorProd C.e C.y ν Gs β * b ∈ weightSpace i μ R' (l - M * linearWeight we wy lam x) := by
    refine ⟨R'.mul_mem (hgpR β) hbV.1, ?_⟩
    have := hasPowerWeight_mul i hμ (hgpw β) hbV.2
    convert this using 1
    rw [hαβ, generatorProdWeight_add, generatorProdWeight_single]; ring
  have := pow_mul_mem_nonunitsIdeal_smul_weightSpace hb hloc hle ht hM hu (hGensNonunitMonomial x x.2).2.1 (hGensNonunitMonomial x x.2).2.2 (hasPowerWeight_characterMonomial _ _ _ hμ hwe hwy hνw x) hb2
  rw [show l - M * linearWeight we wy lam x + M * linearWeight we wy lam x = l by ring] at this
  have e : generatorProd C.e C.y ν Gs α * b = characterMonomial C.e C.y ν x ^ M * (generatorProd C.e C.y ν Gs β * b) := by
    rw [hαβ, generatorProd_add, generatorProd_single]; ring
  rw [SetLike.mem_coe, e]; exact this

include hb hloc hle hM hu ht hν hy0 hwe hwy hνw hGensNonunitMonomial hstep in
theorem weightSpace_le_characterSpan (hfg : ∀ l, (weightSpace i μ R' l).FG) (l : ℤ) :
    weightSpace i μ R' l ≤ characterSpan (i := i) R' C.Q (characterMonomial C.e C.y ν) (linearWeight we wy lam) l := by
  have h1 := weightSpace_le_characterSpan_sup_generatorPowerSpan ht C hν hy0 hνw Gs hGensNonunitMonomial hstep (Gs.card * M + 1) l
  have h2 : weightSpace i μ R' l ≤ characterSpan (i := i) R' C.Q (characterMonomial C.e C.y ν) (linearWeight we wy lam) l ⊔
      nonunitsIdeal (i := i) hb hloc • weightSpace i μ R' l :=
    h1.trans (sup_le_sup_left (generatorPowerSpan_le_nonunitsIdeal_smul_weightSpace hb ht hloc hle hM hu C hν hy0 hwe hwy hνw Gs hGensNonunitMonomial l) _)
  exact Submodule.le_of_le_smul_of_le_jacobson_bot (hfg l) (nonunitsIdeal_le_jacobson_bot (i := i) hb hloc) h2

include hν hy0 hνw hGensNonunitMonomial in
theorem map_mem_spanIn_characterMonomial_of_mem_nonUnits
    (hNU : ∀ l f, f ∈ R' → ¬ Desingularization.LogRegularModels.IsUnitIn R' f → HasPowerWeight i μ l f → f ∈ Submodule.span (weightZeroSubalgebra i R')
      {z | ∃ x ∈ Gs, ∃ b ∈ weightSpace i μ R' (l - linearWeight we wy lam x), z = characterMonomial C.e C.y ν x * b})
    (hspan : ∀ l, weightSpace i μ R' l ≤ characterSpan (i := i) R' C.Q (characterMonomial C.e C.y ν) (linearWeight we wy lam) l)
    (hQR : ∀ x ∈ extendedMonoid C.Q C.c, characterMonomial C.e C.y ν x ∈ R') {f : K} (hf : f ∈ Desingularization.LogRegularModels.nonUnits (R'.comap i)) :
    i f ∈ Desingularization.LogRegularModels.spanIn (weightZeroSubalgebra i R') {h | ∃ x ∈ extendedMonoid C.Q C.c, linearWeight we wy lam x = 0 ∧ x ≠ 0 ∧ h = characterMonomial C.e C.y ν x} := by
  have hfR : i f ∈ R' := hf.1
  have hfU : ¬ Desingularization.LogRegularModels.IsUnitIn R' (i f) := fun h => hf.2 (LaurentEvaluation.isUnitIn_comap i h)
  have h1 := hNU 0 (i f) hfR hfU (hasPowerWeight_zero_map i f)
  show i f ∈ Submodule.span (weightZeroSubalgebra i R') _
  refine Submodule.span_le.2 ?_ h1
  rintro z ⟨x, hx, b, hbV, rfl⟩
  have hbN := hspan _ hbV
  clear hbV
  induction hbN using Submodule.span_induction with
  | mem z' hz' =>
    obtain ⟨x', hx', hwx', rfl⟩ := hz'
    apply Submodule.subset_span
    refine ⟨x + x', add_mem_extendedMonoid (hGensNonunitMonomial x hx).1 hx', by rw [map_add, hwx']; ring, fun h0 => ?_,
      (characterMonomial_add _ _ _ hy0 hν.2.1 _ _).symm⟩
    apply (hGensNonunitMonomial x hx).2.2
    have e1 : characterMonomial C.e C.y ν x * characterMonomial C.e C.y ν x' = 1 := by
      rw [← characterMonomial_add _ _ _ hy0 hν.2.1, h0, characterMonomial_zero]
    have hx0 : characterMonomial C.e C.y ν x ≠ 0 := fun h => by rw [h, zero_mul] at e1; exact zero_ne_one e1
    refine ⟨(hGensNonunitMonomial x hx).2.1, hx0, ?_⟩
    rw [show (characterMonomial C.e C.y ν x)⁻¹ = characterMonomial C.e C.y ν x' from (eq_inv_of_mul_eq_one_right e1).symm]
    exact hQR x' hx'
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b' _ _ ha hb'' => rw [mul_add]; exact Submodule.add_mem _ ha hb''
  | smul a b' _ hb'' =>
    have e : characterMonomial C.e C.y ν x * (a • b') = a • (characterMonomial C.e C.y ν x * b') := by
      simp only [Subalgebra.smul_def, smul_eq_mul]; ring
    rw [e]; exact Submodule.smul_mem _ a hb''

end

section
variable {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra k K'} (hb : LocalizationAxioms k) (hG : GradingProperties k)
  (ht : Transcendental i.fieldRange μ)
  (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hinv : IsPowerInvariant i μ E)
  {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E) {p : Ideal E} (hp : p.IsPrime)
  (hpU : ∀ a : E, a ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R' (a : K')) (hE : Desingularization.LogRegularModels.IsAffineChart E) {g : K} (hg : i g ∈ E)
  (C : LogCoordinatesFFinite (localizationMaxHomogeneousSubideal ht hinv p) (principalIdeal (i g) (localizationMaxHomogeneousSubideal ht hinv p)))

include hb hG htop hR hp hpU hE hg in
theorem radical_eq_radical_laurentMonomial (hLogMonomialNonunitIff : LogMonomialIsMonomialNonunitIff k) (hey : ∀ j, IsPowerHomogeneous i μ (C.e j : K')) {a₀ : Fin C.r → ℤ} (ha₀ : a₀ ∈ C.Q)
    (hrad : Desingularization.LogRegularModels.radical (localizationMaxHomogeneousSubideal ht hinv p) (principalIdeal (i g) (localizationMaxHomogeneousSubideal ht hinv p)) = Desingularization.LogRegularModels.radical (localizationMaxHomogeneousSubideal ht hinv p) {LogCharts.laurentMonomial C.e a₀}) :
    Desingularization.LogRegularModels.radical R' {i g} = Desingularization.LogRegularModels.radical R' {LogCharts.laurentMonomial C.e a₀} := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  have hgRs : i g ∈ localizationMaxHomogeneousSubideal ht hinv p := le_localizationAt E _ hg
  have hmRs := (laurentMonomial_mem_and_mem_nonUnits_iff_ne_zero ht hinv hp hE hg C hLogMonomialNonunitIff ha₀).1
  have hmh := isPowerHomogeneous_laurentMonomial ht hinv C hey a₀
  have hgh : IsPowerHomogeneous i μ (i g) := ⟨0, hasPowerWeight_zero_map i g⟩
  apply Set.Subset.antisymm
  · have h1 : i g ∈ Desingularization.LogRegularModels.radical (localizationMaxHomogeneousSubideal ht hinv p) (principalIdeal (i g) (localizationMaxHomogeneousSubideal ht hinv p)) :=
      ⟨hgRs, 1, by rw [pow_one]; exact subset_spanIn _ _ (subset_spanIn _ _ rfl)⟩
    rw [hrad] at h1
    obtain ⟨-, N, hN⟩ := h1
    have := mem_spanIn_of_mem_spanIn_localization hb ht hinv hR hp hpU htop hG (S := {LogCharts.laurentMonomial C.e a₀})
      (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact hmh)
      (by obtain ⟨l, hl⟩ := hgh; exact ⟨N * l, hasPowerWeight_pow i hμ hl N⟩) hN
    exact radical_singleton_subset_of_pow_mem R' N this
  · have h1 : LogCharts.laurentMonomial C.e a₀ ∈ Desingularization.LogRegularModels.radical (localizationMaxHomogeneousSubideal ht hinv p) {LogCharts.laurentMonomial C.e a₀} :=
      ⟨hmRs, 1, by rw [pow_one]; exact subset_spanIn _ _ rfl⟩
    rw [← hrad] at h1
    obtain ⟨-, N, hN⟩ := h1
    have hN' : LogCharts.laurentMonomial C.e a₀ ^ N ∈ Desingularization.LogRegularModels.spanIn (localizationMaxHomogeneousSubideal ht hinv p) {i g} :=
      spanIn_subset_of_subset_spanIn (fun x hx => hx) hN
    have := mem_spanIn_of_mem_spanIn_localization hb ht hinv hR hp hpU htop hG (S := {i g})
      (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact hgh)
      (by obtain ⟨l, hl⟩ := hmh; exact ⟨N * l, hasPowerWeight_pow i hμ hl N⟩) hN'
    exact radical_singleton_subset_of_pow_mem R' N this

include hb hG htop hR hp hpU hE hg in
theorem exists_mem_extendedMonoid_linearWeight_eq_one (hMonomialIsUnitMulLogMonomial : MonomialIsUnitMulLogMonomial k) (hμE : μ ∈ E) (hgμ : i g ∈ Desingularization.LogRegularModels.radical E {μ}) {lam : ℤ}
    (hL : ∀ a w, Desingularization.LogRegularModels.IsUnitIn R' a → HasPowerWeight i μ w a → ∃ n : ℤ, w = n * lam) {we : Fin C.r → ℤ}
    (hwe : ∀ j, HasPowerWeight i μ (we j) (C.e j : K')) (wy : Fin C.c → ℤ) :
    ∃ m₁ : ExponentLattice C.r C.c, m₁ ∈ extendedMonoid C.Q C.c ∧ m₁.2.1 = 0 ∧ linearWeight we wy lam m₁ = 1 := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  have hμRs : μ ∈ localizationMaxHomogeneousSubideal ht hinv p := le_localizationAt E _ hμE
  have hMono : μ ∈ Desingularization.LogRegularModels.monomials (principalIdeal (i g)) (localizationMaxHomogeneousSubideal ht hinv p) := by
    refine ⟨hμRs, hμ, ?_⟩
    intro f hf
    obtain ⟨r, hr, rfl⟩ := (mem_spanIn_singleton _ _ _).1 hf
    obtain ⟨-, n, hn⟩ := hgμ
    obtain ⟨s, hs, hsμ⟩ := (mem_spanIn_singleton _ _ _).1 hn
    refine ⟨(localizationMaxHomogeneousSubideal ht hinv p).mul_mem hr (le_localizationAt E _ hg), n, (mem_spanIn_singleton _ _ _).2
      ⟨r ^ n * s, (localizationMaxHomogeneousSubideal ht hinv p).mul_mem ((localizationMaxHomogeneousSubideal ht hinv p).pow_mem hr n) (le_localizationAt E _ hs), ?_⟩⟩
    rw [mul_pow, hsμ]; ring
  obtain ⟨a, haQ, hU⟩ := hMonomialIsUnitMulLogMonomial K' (principalIdeal (i g)) (localizationMaxHomogeneousSubideal ht hinv p) (isPoint_localizationMaxHomogeneousSubideal ht hinv hp hE) C μ hMono
  have hwm : HasPowerWeight i μ (∑ j, a j * we j) (LogCharts.laurentMonomial C.e a) := by
    rw [laurentMonomial_eq_prod]; exact hasPowerWeight_prod i hμ _ _ _ fun j _ => hasPowerWeight_zpow i hμ (hwe j) (a j)
  have hw : HasPowerWeight i μ (1 + -(∑ j, a j * we j)) (μ / LogCharts.laurentMonomial C.e a) := by
    rw [div_eq_mul_inv]; exact hasPowerWeight_mul i hμ ⟨1, by simp⟩ (hasPowerWeight_inv i hwm)
  have hU' := isUnitIn_of_isUnitIn_localization hb ht hinv hR hp hpU htop hG ⟨_, hw⟩ hU
  obtain ⟨n, hn⟩ := hL _ _ hU' hw
  refine ⟨(a, 0, n), ⟨haQ, fun _ => le_refl _⟩, rfl, ?_⟩
  simp only [linearWeight_apply]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  linarith

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.WeightSpaceCharacterSpan
