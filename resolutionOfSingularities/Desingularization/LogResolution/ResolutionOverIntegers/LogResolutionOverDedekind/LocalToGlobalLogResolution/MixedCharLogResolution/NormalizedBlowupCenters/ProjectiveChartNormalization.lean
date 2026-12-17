import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupQuasiProjective
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.HomogeneousCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.NormalVarietyAxiomInstances
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ExistsClosedEmbeddingIntoAmbient.ProjectiveCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem div_mem_projectiveChart {N : ℕ} (s : Fin (N + 1) → K) (a i : Fin (N + 1)) : s i / s a ∈ projectiveChart (k := k) s a :=
  Algebra.subset_adjoin ⟨i, rfl⟩

theorem exists_pow_mul_mem_projectiveChart {N : ℕ} (s : Fin (N + 1) → K) (hs : ∀ a, s a ≠ 0) (a c : Fin (N + 1)) {x : K}
    (hx : x ∈ projectiveChart (k := k) s a) : ∃ n : ℕ, (s a / s c) ^ n * x ∈ projectiveChart (k := k) s c := by
  have ht : s a / s c ∈ projectiveChart (k := k) s c := div_mem_projectiveChart s c a
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨1, ?_⟩
    have : (s a / s c) ^ 1 * (s i / s a) = s i / s c := by
      field_simp [hs a, hs c]
    rw [this]; exact div_mem_projectiveChart s c i
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have : (s a / s c) ^ (n + m) * (x + y) =
        (s a / s c) ^ m * ((s a / s c) ^ n * x) + (s a / s c) ^ n * ((s a / s c) ^ m * y) := by ring
    rw [this]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ht _) hn)
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ht _) hm)
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have : (s a / s c) ^ (n + m) * (x * y) = ((s a / s c) ^ n * x) * ((s a / s c) ^ m * y) := by ring
    rw [this]; exact Subalgebra.mul_mem _ hn hm

theorem isFractionField_projectiveChart {k K : Type u} [CommRing k] [Field K] [Algebra k K] {M : ℕ} {s : Fin (M + 1) → K}
    (hs : ∀ a, s a ≠ 0) {b : Fin (M + 1)} (hb : IsFractionField (projectiveChart (k := k) s b)) (a : Fin (M + 1)) :
    IsFractionField (projectiveChart (k := k) s a) := by
  intro x
  obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hb x
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_projectiveChart s hs b a hp
  obtain ⟨m, hm⟩ := exists_pow_mul_mem_projectiveChart s hs b a hq
  have ht : s b / s a ∈ projectiveChart (k := k) s a := div_mem_projectiveChart s a b
  have ht0 : s b / s a ≠ 0 := div_ne_zero (hs b) (hs a)
  refine ⟨(s b / s a) ^ m * ((s b / s a) ^ n * p), Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ht _) hn,
    (s b / s a) ^ n * ((s b / s a) ^ m * q), Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ht _) hm,
    mul_ne_zero (pow_ne_zero _ ht0) (mul_ne_zero (pow_ne_zero _ ht0) hq0), ?_⟩
  field_simp

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ExistsClosedEmbeddingIntoAmbient.ProjectiveCharts

namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.QuasiProjectiveNormalizedBlowup.ProjectiveClosure
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ExistsClosedEmbeddingIntoAmbient.ProjectiveCharts
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_normalization_iff_isIntegral {A : Subalgebra k K} {x : K} : x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A ↔ IsIntegral A x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := A) (x := algebraMap k A r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

theorem exists_spec_normalization_subset_projectiveClosure (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) (hNF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsFiniteChart k) {M : ℕ} (t : Fin (M + 1) → K) (ht : ∀ a, t a ≠ 0)
    (hfr : ∀ b, IsFractionField (projectiveChart (k := k) t b)) : ∃ (N : ℕ) (u : Fin (N + 1) → K), (∀ a, u a ≠ 0) ∧
      ∀ b, spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (projectiveChart (k := k) t b)) ⊆ projectiveClosure (k := k) u := by
  classical
  have hN := fun b => hNF (projectiveChart_fg (k := k) t b) (hfr b)
  choose _hch T hT using hN
  have hw : ∀ b' b (y : K), ∃ n : ℕ, y ∈ T b' → ∀ m ≥ n,
      (t b' / t b) ^ m * y ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (projectiveChart (k := k) t b) := by
    intro b' b y
    by_cases hy : y ∈ T b'
    swap; · exact ⟨0, fun h => absurd h hy⟩
    have hyD : y ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (projectiveChart (k := k) t b') := by
      rw [← SetLike.mem_coe, (hT b').2]; exact Submodule.subset_span hy
    have hint := mem_normalization_iff_isIntegral.1 hyD
    obtain ⟨e, he, hi⟩ := exists_mul_isIntegral (A := projectiveChart (k := k) t b) (A' := projectiveChart (k := k) t b')
      (Submonoid.powers (t b' / t b))
      (by rintro _ ⟨n, rfl⟩; exact Subalgebra.pow_mem _ (div_mem_projectiveChart t b b') n)
      (fun c hc => by obtain ⟨n, hn⟩ := exists_pow_mul_mem_projectiveChart t ht b' b hc; exact ⟨_, ⟨n, rfl⟩, hn⟩) hint
    obtain ⟨n, rfl⟩ := he
    refine ⟨n, fun _ m hm => ?_⟩
    have : (t b' / t b) ^ m * y = (t b' / t b) ^ (m - n) * ((t b' / t b) ^ n * y) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
    rw [this]
    exact Subalgebra.mul_mem _ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_normalization _ (Subalgebra.pow_mem _ (div_mem_projectiveChart t b b') _))
      (mem_normalization_iff_isIntegral.2 hi)
  choose nf hnf using hw
  set e : ℕ := 1 + ∑ b', ∑ b, (hT b').1.toFinset.sup (nf b' b) with he_def
  have hne : ∀ b' b y, y ∈ T b' → nf b' b y ≤ e := by
    intro b' b y hy
    calc nf b' b y ≤ (hT b').1.toFinset.sup (nf b' b) := Finset.le_sup ((hT b').1.mem_toFinset.2 hy)
      _ ≤ ∑ b, (hT b').1.toFinset.sup (nf b' b) :=
          Finset.single_le_sum (f := fun b => (hT b').1.toFinset.sup (nf b' b)) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ b)
      _ ≤ ∑ b', ∑ b, (hT b').1.toFinset.sup (nf b' b) :=
          Finset.single_le_sum (f := fun b' => ∑ b, (hT b').1.toFinset.sup (nf b' b))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ b')
      _ ≤ e := by omega
  have he1 : 1 ≤ e := by omega
  have hpe : ∀ b, t b ^ e = t b * t b ^ (e - 1) := fun b => by
    rw [← pow_succ']; congr 1; omega
  set U : Set K := Set.range (fun p : Fin (M + 1) × Fin (M + 1) => t p.1 * t p.2 ^ (e - 1)) ∪
    ⋃ b, (fun y => y * t b ^ e) '' (T b \ {0}) with hU_def
  have hUfin : U.Finite :=
    (Set.finite_range _).union (Set.finite_iUnion fun b => ((hT b).1.sdiff).image _)
  have hU0 : ∀ x ∈ U, x ≠ 0 := by
    rintro x (⟨⟨i, b⟩, rfl⟩ | hx)
    · exact mul_ne_zero (ht i) (pow_ne_zero _ (ht b))
    · obtain ⟨b, y, ⟨-, hy0⟩, rfl⟩ := Set.mem_iUnion.1 hx
      exact mul_ne_zero hy0 (pow_ne_zero _ (ht b))
  have hUb : ∀ b, t b ^ e ∈ U := fun b => Or.inl ⟨(b, b), (hpe b).symm⟩
  obtain ⟨N, u, hu⟩ := exists_fin_range_eq hUfin ⟨_, hUb 0⟩
  refine ⟨N, u, fun a => hU0 _ (hu ▸ ⟨a, rfl⟩), fun b R hR => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, u c = t b ^ e := by rw [← Set.mem_range, hu]; exact hUb b
  have htb : t b ^ e ≠ 0 := pow_ne_zero _ (ht b)
  have hQ : projectiveChart (k := k) u c = Algebra.adjoin k ((fun x => x / t b ^ e) '' U) := by
    rw [projectiveChart_eq_adjoin, hu, hc]
  have hQD : projectiveChart (k := k) u c ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (projectiveChart (k := k) t b) := by
    rw [hQ]
    apply Algebra.adjoin_le
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with ⟨⟨i, b'⟩, rfl⟩ | hx
    · have : t i * t b' ^ (e - 1) / t b ^ e = (t i / t b) * (t b' / t b) ^ (e - 1) := by
        rw [hpe b, div_pow]; field_simp [ht b]
      simp only
      rw [this]
      exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_normalization _ (Subalgebra.mul_mem _ (div_mem_projectiveChart t b i)
        (Subalgebra.pow_mem _ (div_mem_projectiveChart t b b') _))
    · obtain ⟨b', y, ⟨hyT, -⟩, rfl⟩ := Set.mem_iUnion.1 hx
      have : y * t b' ^ e / t b ^ e = (t b' / t b) ^ e * y := by rw [div_pow]; field_simp
      simp only
      rw [this]
      exact hnf b' b y hyT e (hne b' b y hyT)
  have hCQ : projectiveChart (k := k) t b ≤ projectiveChart (k := k) u c := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    have : t i / t b = t i * t b ^ (e - 1) / t b ^ e := by rw [hpe b]; field_simp [ht b]
    show t i / t b ∈ projectiveChart (k := k) u c
    rw [this, hQ]
    exact Algebra.subset_adjoin ⟨_, Or.inl ⟨(i, b), rfl⟩, rfl⟩
  have hTQ : T b ⊆ projectiveChart (k := k) u c := by
    intro y hy
    by_cases hy0 : y = 0
    · rw [hy0]; exact Subalgebra.zero_mem _
    have : y = y * t b ^ e / t b ^ e := by field_simp
    rw [this, hQ]
    exact Algebra.subset_adjoin ⟨_, Or.inr (Set.mem_iUnion.2 ⟨b, y, ⟨hy, hy0⟩, rfl⟩), rfl⟩
  have hDQ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (projectiveChart (k := k) t b) ≤ projectiveChart (k := k) u c := by
    intro x hx
    rw [← SetLike.mem_coe, (hT b).2] at hx
    exact spanIn_subset hCQ hTQ hx
  exact Set.mem_iUnion.2 ⟨c, hB.mid hR hDQ (hQD.trans (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hR))⟩

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.QuasiProjectiveNormalizedBlowup.ProjectiveClosure

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionNormalizedBlowup.ValuativeNormalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_normalization_iff_forall_valuation (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) {A : Subalgebra k K} {x : K} :
    x ∈ normalization A ↔ ∀ O, IsValuationSubalgebra O → A ≤ O → x ∈ O := by
  constructor
  · intro hx O hO hAO
    have : normalization A ≤ O := Algebra.adjoin_le (fun y hy => hB.normal_val.1 hy O hO hAO)
    exact this hx
  · intro h
    exact Algebra.subset_adjoin (hB.normal_val.2 h)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionNormalizedBlowup.ValuativeNormalization
