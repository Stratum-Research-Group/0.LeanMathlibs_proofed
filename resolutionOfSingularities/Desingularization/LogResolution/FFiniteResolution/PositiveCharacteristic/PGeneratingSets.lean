import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
namespace Desingularization.LogResolution.FFiniteRings.PDegree
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

abbrev powExpCharClosure (R : Subalgebra k K) (S : Set K) : Subring K := Subring.closure ({x | ∃ g ∈ R, x = g ^ ringExpChar K} ∪ S)

theorem pow_ringExpChar_mem_powExpCharClosure {R : Subalgebra k K} {S : Set K} {g : K} (hg : g ∈ R) : g ^ ringExpChar K ∈ powExpCharClosure R S :=
  Subring.subset_closure (Or.inl ⟨g, hg, rfl⟩)

theorem mem_powExpCharClosure_of_mem {R : Subalgebra k K} {S : Set K} {x : K} (hx : x ∈ S) : x ∈ powExpCharClosure R S :=
  Subring.subset_closure (Or.inr hx)

theorem powExpCharClosure_mono {R R' : Subalgebra k K} {S S' : Set K} (h : R ≤ R') (hS : ∀ x ∈ S, x ∈ powExpCharClosure R' S') : powExpCharClosure R S ≤ powExpCharClosure R' S' :=
  Subring.closure_le.2 (by
    rintro x (⟨g, hg, rfl⟩ | hx)
    exacts [pow_ringExpChar_mem_powExpCharClosure (h hg), hS x hx])

theorem inv_mem_powExpCharClosure (hp : 1 < ringExpChar K) {R : Subalgebra k K} {S : Set K} {x : K} (hx : x ∈ powExpCharClosure R S) (hi : x⁻¹ ∈ R) :
    x⁻¹ ∈ powExpCharClosure R S := by
  by_cases h0 : x = 0
  · rw [h0, inv_zero]; exact zero_mem _
  obtain ⟨n, hn⟩ : ∃ n, ringExpChar K = n + 1 := ⟨ringExpChar K - 1, by omega⟩
  have e : x⁻¹ = x ^ n * x⁻¹ ^ ringExpChar K := by
    rw [hn, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h0, one_pow, one_mul]
  rw [e]; exact mul_mem (pow_mem hx n) (pow_ringExpChar_mem_powExpCharClosure hi)

theorem IsPGenerating.of_subset_powExpCharClosure {R : Subalgebra k K} {S S' : Set K} (h : IsPGenerating R S) (hS' : S' ⊆ R) (hS : ∀ x ∈ S, x ∈ powExpCharClosure R S') :
    IsPGenerating R S' := ⟨h.1, hS', fun f hf => powExpCharClosure_mono le_rfl hS (h.2.2 f hf)⟩

theorem IsPGenerating.of_le_of_forall_eq_div {A R : Subalgebra k K} {S : Set K} (h : IsPGenerating A S) (hAR : A ≤ R)
    (hR : ∀ f ∈ R, ∃ a ∈ A, ∃ s ∈ A, s⁻¹ ∈ R ∧ f = a / s) : IsPGenerating R S := by
  refine ⟨h.1, fun x hx => hAR (h.2.1 hx), fun f hf => ?_⟩
  obtain ⟨a, ha, s, hs, hi, rfl⟩ := hR f hf
  have le : powExpCharClosure A S ≤ powExpCharClosure R S := powExpCharClosure_mono hAR fun x hx => mem_powExpCharClosure_of_mem hx
  rw [div_eq_mul_inv]
  exact mul_mem (le (h.2.2 a ha)) (inv_mem_powExpCharClosure h.1 (le (h.2.2 s hs)) hi)

theorem IsPGenerating.top_of_isFractionSubalgebra {A : Subalgebra k K} {S : Set K} (h : IsPGenerating A S) (hA : IsFractionSubalgebra A) : IsPGenerating (⊤ : Subalgebra k K) S :=
  IsPGenerating.of_le_of_forall_eq_div h le_top fun f _ => by
    obtain ⟨a, ha, b, hb, -, e⟩ := hA f
    exact ⟨a, ha, b, hb, trivial, e⟩

theorem isPGenerating_top_of_pBasis (hp : 1 < ringExpChar K) {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → K)
    (h : ∀ f : K, ∃! a : (ι → Fin (ringExpChar K)) → K, f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ ringExpChar K) :
    IsPGenerating (⊤ : Subalgebra k K) (Set.range t) := by
  refine ⟨hp, fun _ _ => trivial, fun f _ => ?_⟩
  obtain ⟨a, ha, -⟩ := h f
  rw [ha]
  exact sum_mem fun I _ => mul_mem (prod_mem fun i _ => pow_mem (mem_powExpCharClosure_of_mem (Set.mem_range_self i)) _) (pow_ringExpChar_mem_powExpCharClosure trivial)

theorem laurentMonomial_mem_powExpCharClosure (hp : 1 < ringExpChar K) {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) {S : Set K}
    (he : ∀ i, (e i : K) ∈ S) : LogCharts.laurentMonomial e a ∈ powExpCharClosure (⊤ : Subalgebra k K) S := by
  unfold LogCharts.laurentMonomial
  rw [Units.coe_prod]
  refine prod_mem fun i _ => ?_
  rw [Units.val_zpow_eq_zpow_val]
  rcases Int.eq_nat_or_neg (a i) with ⟨n, h | h⟩ <;> rw [h]
  · rw [zpow_natCast]; exact pow_mem (mem_powExpCharClosure_of_mem (he i)) n
  · rw [zpow_neg, zpow_natCast]; exact inv_mem_powExpCharClosure hp (pow_mem (mem_powExpCharClosure_of_mem (he i)) n) trivial

theorem isPGenerating_top_of_laurentMonomial_union {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K}
    {W : Fin d → K} (h : IsPGenerating A ({f | ∃ a ∈ Q, f = LogCharts.laurentMonomial e a} ∪ Set.range y ∪ Set.range W)) (hA : IsFractionSubalgebra A) :
    IsPGenerating (⊤ : Subalgebra k K) (Set.range (Sum.elim (fun i => (e i : K)) (Sum.elim y W))) := by
  refine IsPGenerating.of_subset_powExpCharClosure (IsPGenerating.top_of_isFractionSubalgebra h hA) (fun _ _ => trivial) ?_
  rintro x ((⟨a, -, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact laurentMonomial_mem_powExpCharClosure h.1 e a fun i => ⟨Sum.inl i, rfl⟩
  · exact mem_powExpCharClosure_of_mem ⟨Sum.inr (Sum.inl i), rfl⟩
  · exact mem_powExpCharClosure_of_mem ⟨Sum.inr (Sum.inr i), rfl⟩

theorem map_mem_powExpCharClosure (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} {S : Set K} {S' : Set K'}
    (hR : ∀ g ∈ R, i g ∈ R') (hS : ∀ x ∈ S, i x ∈ powExpCharClosure R' S') {f : K} (hf : f ∈ powExpCharClosure R S) : i f ∈ powExpCharClosure R' S' := by
  have e : ringExpChar K' = ringExpChar K := (Desingularization.LogResolution.ringExpChar_eq_of_algebra k K').trans (Desingularization.LogResolution.ringExpChar_eq_of_algebra k K).symm
  have : powExpCharClosure R S ≤ (powExpCharClosure R' S').comap i.toRingHom := Subring.closure_le.2 (by
    rintro x (⟨g, hg, rfl⟩ | hx)
    · show i (g ^ ringExpChar K) ∈ powExpCharClosure R' S'
      rw [map_pow, ← e]; exact pow_ringExpChar_mem_powExpCharClosure (hR g hg)
    · exact hS x hx)
  exact this hf

theorem IsPGenerating.top_of_adjoin_eq_top (i : K →ₐ[k] K') {S : Set K} {V S' : Set K'} (h : IsPGenerating (⊤ : Subalgebra k K) S)
    (htop : IntermediateField.adjoin k (Set.range i ∪ V) = ⊤) (hS : ∀ x ∈ S, i x ∈ S') (hV : V ⊆ S') :
    IsPGenerating (⊤ : Subalgebra k K') S' := by
  have e : ringExpChar K' = ringExpChar K := (Desingularization.LogResolution.ringExpChar_eq_of_algebra k K').trans (Desingularization.LogResolution.ringExpChar_eq_of_algebra k K).symm
  have hp : 1 < ringExpChar K' := e ▸ h.1
  have hi : ∀ f, i f ∈ powExpCharClosure (⊤ : Subalgebra k K') S' := fun f =>
    map_mem_powExpCharClosure i (R := ⊤) (R' := ⊤) (fun _ _ => trivial) (fun x hx => mem_powExpCharClosure_of_mem (hS x hx)) (h.2.2 f trivial)
  refine ⟨hp, fun _ _ => trivial, fun f _ => ?_⟩
  have hf : f ∈ IntermediateField.adjoin k (Set.range i ∪ V) := by rw [htop]; trivial
  induction hf using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨g, rfl⟩ | hx
    exacts [hi g, mem_powExpCharClosure_of_mem (hV hx)]
  | algebraMap c => rw [← i.commutes c]; exact hi _
  | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
  | mul x y _ _ hx hy => exact mul_mem (hx trivial) (hy trivial)
  | inv x _ hx => exact inv_mem_powExpCharClosure hp (hx trivial) trivial

theorem IsPGenerating.adjoin_image_union (i : K →ₐ[k] K') {A : Subalgebra k K} {S : Set K} {V S' : Set K'} (h : IsPGenerating A S)
    (hS : ∀ x ∈ S, i x ∈ S') (hV : V ⊆ S') (hS' : S' ⊆ Algebra.adjoin k (i '' (A : Set K) ∪ V)) :
    IsPGenerating (Algebra.adjoin k (i '' (A : Set K) ∪ V)) S' := by
  have e : ringExpChar K' = ringExpChar K := (Desingularization.LogResolution.ringExpChar_eq_of_algebra k K').trans (Desingularization.LogResolution.ringExpChar_eq_of_algebra k K).symm
  have hi : ∀ f ∈ A, i f ∈ powExpCharClosure (Algebra.adjoin k (i '' (A : Set K) ∪ V)) S' := fun f hf =>
    map_mem_powExpCharClosure i (fun g hg => Algebra.subset_adjoin (Or.inl ⟨g, hg, rfl⟩)) (fun x hx => mem_powExpCharClosure_of_mem (hS x hx)) (h.2.2 f hf)
  refine ⟨e ▸ h.1, hS', fun f hf => ?_⟩
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨g, hg, rfl⟩ | hx
    exacts [hi g hg, mem_powExpCharClosure_of_mem (hV hx)]
  | algebraMap c => rw [← i.commutes c]; exact hi _ (A.algebraMap_mem c)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem isUnitIn_of_isResiduePBasisLift (hp : 1 < ringExpChar K) {R : Subalgebra k K} {d : ℕ} {W : Fin d → K} (h : IsResiduePBasisLift R W) (i : Fin d) :
    IsUnitIn R (W i) := by
  classical
  by_contra hu
  let β₀ : Fin d → Fin (ringExpChar K) := fun l => if l = i then ⟨1, hp⟩ else ⟨0, by omega⟩
  have key := h.2.2 (fun β => if β = β₀ then 1 else 0)
    (fun β => by split_ifs; exacts [R.one_mem, R.zero_mem]) (by
      rw [Finset.sum_eq_single β₀]
      · have : ∏ l, W l ^ (β₀ l : ℕ) = W i := by
          rw [Finset.prod_eq_single i]
          · simp [β₀]
          · intro l _ hl; simp [β₀, hl]
          · simp
        rw [this, if_pos rfl, one_pow, mul_one]; exact ⟨h.1 i, hu⟩
      · intro β _ hβ
        rw [if_neg hβ, zero_pow (by omega), mul_zero]
      · simp) β₀
  rw [if_pos rfl] at key
  exact key.2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_aeval_X_of_isResiduePBasisLift (hp : 1 < ringExpChar K) {R : Subalgebra k K} {d : ℕ} {W : Fin d → K} (h : IsResiduePBasisLift R W) (i : Fin d) :
    IsUnitIn R (MvPolynomial.aeval W (MvPolynomial.X i : MvPolynomial (Fin d) k)) := by
  rw [MvPolynomial.aeval_X]; exact isUnitIn_of_isResiduePBasisLift hp h i

theorem IsPDegree.of_ringEquiv (σ : K ≃+* K') {n : ℕ} (h : HasPDegree (ringExpChar K) K n) : HasPDegree (ringExpChar K') K' n := by
  obtain ⟨q, hq⟩ := ExpChar.exists K
  have : ExpChar K' q := expChar_of_injective_ringHom (f := σ.toRingHom) σ.injective q
  rw [ringExpChar.eq K q] at h
  rw [ringExpChar.eq K' q]
  obtain ⟨hp, t, ht⟩ := h
  refine ⟨hp, fun i => σ (t i), fun f => ?_⟩
  obtain ⟨a, ha, hu⟩ := ht (σ.symm f)
  refine ⟨fun I => σ (a I), ?_, fun b hb => ?_⟩
  · have := congrArg σ ha
    simpa [map_sum, map_prod] using this
  · have := hu (fun I => σ.symm (b I)) (by
      have := congrArg σ.symm hb
      simpa [map_sum, map_prod] using this)
    funext I
    rw [← this]; simp
end Desingularization.LogResolution.FFiniteRings.PDegree
