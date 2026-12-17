import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntegralMultiple
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FinitenessOfNormalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.QuasiProjectiveNormalizedBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ExistsClosedEmbeddingIntoAmbient
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_subset {A Q : Subalgebra k K} {S : Set K} (hAQ : A ≤ Q) (hS : S ⊆ Q) : spanIn A S ⊆ Q := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact Q.zero_mem
  | add x y _ _ hx hy => exact Q.add_mem hx hy
  | smul a x _ hx =>
    change (a : K) * x ∈ Q
    exact Q.mul_mem (hAQ a.2) hx

theorem exists_fin_range_eq {U : Set K} (hU : U.Finite) (hne : U.Nonempty) :
    ∃ (N : ℕ) (u : Fin (N + 1) → K), Set.range u = U := by
  classical
  have hmem : ∀ x, x ∈ hU.toFinset.toList ↔ x ∈ U := fun x => by simp
  generalize hU.toFinset.toList = l at hmem
  have hl : 0 < l.length := by
    obtain ⟨x, hx⟩ := hne
    exact List.length_pos_of_mem ((hmem x).2 hx)
  have hl' : l.length - 1 + 1 = l.length := by omega
  refine ⟨l.length - 1, fun i => l.get (Fin.cast hl' i), ?_⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact (hmem _).1 (List.get_mem _ _)
  · intro hx
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 ((hmem x).2 hx)
    exact ⟨Fin.cast hl'.symm i, by simpa using hi⟩

theorem projectiveChart_eq_adjoin {N : ℕ} (u : Fin (N + 1) → K) (c : Fin (N + 1)) :
    projectiveChart (k := k) u c = Algebra.adjoin k ((fun x => x / u c) '' Set.range u) := by
  unfold projectiveChart; rw [← Set.range_comp]; rfl

theorem projectiveChart_fg {N : ℕ} (t : Fin (N + 1) → K) (b : Fin (N + 1)) : (projectiveChart (k := k) t b).FG :=
  Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem spec_normalization_projectiveChart_subset (hB : ChartAxioms k) (hNF : NormalizationFinite k) {M : ℕ} (t : Fin (M + 1) → K) (ht : ∀ a, t a ≠ 0)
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
    have hint := NormalizationFinite.mem_normalization_iff.1 hyD
    obtain ⟨e, he, hi⟩ := exists_mul_isIntegral (A := projectiveChart (k := k) t b) (A' := projectiveChart (k := k) t b')
      (Submonoid.powers (t b' / t b))
      (by rintro _ ⟨n, rfl⟩; exact Subalgebra.pow_mem _ (div_mem_projectiveChart t b b') n)
      (fun c hc => by obtain ⟨n, hn⟩ := exists_pow_mul_mem_projectiveChart t ht b' b hc; exact ⟨_, ⟨n, rfl⟩, hn⟩) hint
    obtain ⟨n, rfl⟩ := he
    refine ⟨n, fun _ m hm => ?_⟩
    have : (t b' / t b) ^ m * y = (t b' / t b) ^ (m - n) * ((t b' / t b) ^ n * y) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
    rw [this]
    exact Subalgebra.mul_mem _ (NormalizedBlowupProperties.le_normalization _ (Subalgebra.pow_mem _ (div_mem_projectiveChart t b b') _))
      (NormalizationFinite.mem_normalization_iff.2 hi)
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
      exact NormalizedBlowupProperties.le_normalization _ (Subalgebra.mul_mem _ (div_mem_projectiveChart t b i)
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
  exact Set.mem_iUnion.2 ⟨c, hB.mid hR hDQ (hQD.trans (NormalizedBlowupProperties.le_of_mem_spec hR))⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.QuasiProjectiveNormalizedBlowup
