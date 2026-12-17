import Desingularization.SemistableReduction.SeriesFamilies.CubeChartBase
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem radical_spanIn (R : Subalgebra k K) (X : Set K) : Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R X) = Desingularization.LogRegularModels.radical R X := by
  unfold Desingularization.LogRegularModels.radical; rw [spanIn_idem]

theorem radical_singleton_subset_of_mem {T : Subalgebra k K} {x y : K} (h : x ∈ Desingularization.LogRegularModels.radical T {y}) : Desingularization.LogRegularModels.radical T {x} ⊆ Desingularization.LogRegularModels.radical T {y} := by
  rintro f ⟨hf, n, hn⟩
  obtain ⟨hx, p, hp⟩ := h
  obtain ⟨c, hc, hcx⟩ := mem_spanIn_singleton.1 hn
  obtain ⟨d, hd, hdy⟩ := mem_spanIn_singleton.1 hp
  refine ⟨hf, n * p, mem_spanIn_singleton.2 ⟨c ^ p * d, T.mul_mem (T.pow_mem hc p) hd, ?_⟩⟩
  rw [pow_mul, hcx, mul_pow, hdy]; ring

theorem radical_spanIn_singleton_eq_of_mem_radical {T : Subalgebra k K} {x y : K} (hx : x ∈ Desingularization.LogRegularModels.radical T {y}) (hy : y ∈ Desingularization.LogRegularModels.radical T {x}) :
    Desingularization.LogRegularModels.radical T (Desingularization.LogRegularModels.spanIn T {x}) = Desingularization.LogRegularModels.radical T {y} := by
  rw [radical_spanIn]; exact (radical_singleton_subset_of_mem hx).antisymm (radical_singleton_subset_of_mem hy)

theorem isLocalSubalgebra_comap (hB : SubalgebraSpectrumProperties k) (i : K →ₐ[k] K') {T : Subalgebra k K'} (hT : IsLocalSubalgebra T) : IsLocalSubalgebra (T.comap i) := by
  have hU : ∀ x : K, Desingularization.LogRegularModels.IsUnitIn T (i x) → Desingularization.LogRegularModels.IsUnitIn (T.comap i) x := by
    rintro x ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => h2 (by rw [h, map_zero]), ?_⟩
    show i x⁻¹ ∈ T; rw [map_inv₀]; exact h3
  intro x hx
  rcases hT (i x) hx with h | h
  · exact Or.inl (hU x h)
  · right; apply hU; rw [map_sub, map_one]; exact h

theorem laurentMonomial_extendUnitsByVars_embedLeft_sub_embedRight (i : K →ₐ[k] K') {r m : ℕ} (e : Fin r → Kˣ) (v : Fin m → K') (hv0 : ∀ b, v b ≠ 0)
    (a : Fin r → ℤ) (N : Fin m → ℕ) (b : Fin m) :
    laurentMonomial (extendUnitsByVars i e v hv0) (embedLeft r m (N b • a) - embedRight r m (Pi.single b 1)) = i (laurentMonomial e a) ^ N b * (v b)⁻¹ := by
  classical
  rw [laurentMonomial_extendUnitsByVars]
  have h1 : (fun j => (embedLeft r m (N b • a) - embedRight r m (Pi.single b 1)) (Fin.castAdd m j)) = N b • a := by
    funext j; simp
  rw [h1, laurentMonomial_nsmul, map_pow]; congr 1
  rw [Finset.prod_eq_single b]
  · simp
  · intro c _ hc; simp [Pi.single_apply, hc]
  · simp

theorem laurentMonomial_extendUnitsByVars_append_one (i : K →ₐ[k] K') {r m : ℕ} (e : Fin r → Kˣ) (v : Fin m → K') (hv0 : ∀ b, v b ≠ 0)
    (a₀ : Fin r → ℤ) : laurentMonomial (extendUnitsByVars i e v hv0) (Fin.append a₀ (1 : Fin m → ℤ)) = i (laurentMonomial e a₀) * ∏ b, v b := by
  rw [laurentMonomial_extendUnitsByVars]; simp

theorem mem_spec_of_le_normalize (hB : SubalgebraSpectrumProperties k) {A' D S : Subalgebra k K} (hA' : Desingularization.LogRegularModels.IsAffineChart A') (hS : S ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization D))
    (hA'B : A' ≤ Desingularization.LogRegularModels.normalization D) (hDR : ∀ R', R' ∈ Desingularization.LogRegularModels.spec A' → Desingularization.LogRegularModels.Dominates S R' → D ≤ R') : S ∈ Desingularization.LogRegularModels.spec A' := by
  have hSl : IsLocalSubalgebra S := (hB.spec_iff.1 hS).1
  have hBS : Desingularization.LogRegularModels.normalization D ≤ S := le_of_mem_spec hB hS
  obtain ⟨R', ⟨hR'A', hdom⟩, -⟩ := hB.centre hSl (hA'B.trans hBS)
  have hN : IsNormal R' := (hB.pt ⟨A', hA', hR'A'⟩).2.1
  have hDR' : D ≤ R' := hDR R' hR'A' hdom
  have hBR' : Desingularization.LogRegularModels.normalization D ≤ R' := by
    apply Algebra.adjoin_le
    intro x hx
    apply hN x
    rw [hB.normal_val]
    intro O hO hR'O
    exact hB.normal_val.1 hx O hO (hDR'.trans hR'O)
  have hR'B : R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization D) := hB.mid hR'A' hA'B hBR'
  obtain ⟨R0, -, huniq⟩ := hB.centre hSl hBS
  have e1 : R' = R0 := huniq R' ⟨hR'B, hdom⟩
  have e2 : S = R0 := huniq S ⟨hS, le_rfl, fun _ hx => hx⟩
  rw [e2, ← e1]; exact hR'A'
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def cubeChart (i : K →ₐ[k] K') (A1 : Subalgebra k K) {r m : ℕ} (e : Fin r → Kˣ) (v : Fin m → K') (hv0 : ∀ b, v b ≠ 0)
    (Q : AddSubmonoid (Fin r → ℤ)) (a : Fin r → ℤ) (N : Fin m → ℕ) : Subalgebra k K' :=
  Algebra.adjoin k ((cubeChartBase i A1 v : Set K') ∪ {f | ∃ q ∈ cubeChartSubmonoid Q a N, f = laurentMonomial (extendUnitsByVars i e v hv0) q})

theorem map_mem_cubeChart {i : K →ₐ[k] K'} {A1 : Subalgebra k K} {r m : ℕ} {e : Fin r → Kˣ} {v : Fin m → K'}
    {hv0 : ∀ b, v b ≠ 0} {Q : AddSubmonoid (Fin r → ℤ)} {a : Fin r → ℤ} {N : Fin m → ℕ} {x : K} (hx : x ∈ A1) :
    i x ∈ cubeChart i A1 e v hv0 Q a N :=
  Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩))))

theorem var_mem_cubeChart {i : K →ₐ[k] K'} {A1 : Subalgebra k K} {r m : ℕ} {e : Fin r → Kˣ} {v : Fin m → K'}
    {hv0 : ∀ b, v b ≠ 0} {Q : AddSubmonoid (Fin r → ℤ)} {a : Fin r → ℤ} {N : Fin m → ℕ} (b : Fin m) :
    v b ∈ cubeChart i A1 e v hv0 Q a N :=
  Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)))

theorem laurentMonomial_mem_cubeChart {i : K →ₐ[k] K'} {A1 : Subalgebra k K} {r m : ℕ} {e : Fin r → Kˣ} {v : Fin m → K'}
    {hv0 : ∀ b, v b ≠ 0} {Q : AddSubmonoid (Fin r → ℤ)} {a : Fin r → ℤ} {N : Fin m → ℕ} {q : Fin (r + m) → ℤ}
    (hq : q ∈ cubeChartSubmonoid Q a N) : laurentMonomial (extendUnitsByVars i e v hv0) q ∈ cubeChart i A1 e v hv0 Q a N :=
  Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩)

theorem radical_spanIn_map_eq_on_spec_cubeChart (hB : SubalgebraSpectrumProperties k) (i : K →ₐ[k] K') {m : ℕ} (v : Fin m → K') (hv0 : ∀ b, v b ≠ 0) (N : Fin m → ℕ)
    {A1 : Subalgebra k K} {r : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {a a₀ : Fin r → ℤ} {g u : K}
    (hQA1 : ∀ q ∈ Q, laurentMonomial e q ∈ A1) (haQ : a ∈ Q) (ha₀Q : a₀ ∈ Q) (huA1 : u ∈ A1) (hgu : g = u * laurentMonomial e a)
    (hrad : ∀ R1 ∈ Desingularization.LogRegularModels.spec A1, Desingularization.LogRegularModels.radical R1 (Desingularization.LogRegularModels.spanIn R1 {g}) = Desingularization.LogRegularModels.radical R1 {laurentMonomial e a₀}) :
    ∀ T ∈ Desingularization.LogRegularModels.spec (cubeChart i A1 e v hv0 Q a N), Desingularization.LogRegularModels.radical T (Desingularization.LogRegularModels.spanIn T {i g}) = Desingularization.LogRegularModels.radical T {laurentMonomial (extendUnitsByVars i e v hv0) (Fin.append a₀ 1)} := by
  intro T hT
  have hA3T := le_of_mem_spec hB hT
  have hTloc : IsLocalSubalgebra T := (hB.spec_iff.1 hT).1
  have hA1c : A1 ≤ T.comap i := fun x hx => hA3T (map_mem_cubeChart hx)
  obtain ⟨R1, ⟨hR1, hdom1⟩, -⟩ := hB.centre (isLocalSubalgebra_comap hB i hTloc) hA1c
  have hR1T : ∀ x ∈ R1, i x ∈ T := fun x hx => hdom1.1 hx
  have hA1R1 := le_of_mem_spec hB hR1
  have hmA1 : laurentMonomial e a₀ ∈ A1 := hQA1 _ ha₀Q
  have hgA1 : g ∈ A1 := by rw [hgu]; exact A1.mul_mem huA1 (hQA1 _ haQ)
  have hPT : ∏ b, v b ∈ T := Subalgebra.prod_mem _ fun b _ => hA3T (var_mem_cubeChart b)
  have hr := hrad R1 hR1
  rw [laurentMonomial_extendUnitsByVars_append_one]
  apply radical_spanIn_singleton_eq_of_mem_radical
  · have hg1 : g ∈ Desingularization.LogRegularModels.radical R1 {laurentMonomial e a₀} := by
      rw [← hr]
      exact ⟨hA1R1 hgA1, 1, by rw [pow_one]; exact Submodule.subset_span (Submodule.subset_span rfl)⟩
    obtain ⟨-, n, hn⟩ := hg1
    obtain ⟨c, hc, hcg⟩ := mem_spanIn_singleton.1 hn
    have hw : ∀ b, (i g) ^ (N b) = (i u ^ N b * laurentMonomial (extendUnitsByVars i e v hv0) (embedLeft r m (N b • a) - embedRight r m (Pi.single b 1)))
        * v b := by
      intro b; rw [laurentMonomial_extendUnitsByVars_embedLeft_sub_embedRight, hgu, map_mul, mul_pow]; field_simp [hv0 b]
    refine ⟨hA3T (map_mem_cubeChart hgA1), n + ∑ b, N b, mem_spanIn_singleton.2 ⟨i c * ∏ b, (i u ^ N b *
      laurentMonomial (extendUnitsByVars i e v hv0) (embedLeft r m (N b • a) - embedRight r m (Pi.single b 1))), T.mul_mem (hR1T c hc)
      (Subalgebra.prod_mem _ fun b _ => T.mul_mem (T.pow_mem (hA3T (map_mem_cubeChart huA1)) _)
        (hA3T (laurentMonomial_mem_cubeChart (embedLeft_sub_embedRight_single_mem_cubeChartSubmonoid Q a N b)))), ?_⟩⟩
    rw [pow_add, ← Finset.prod_pow_eq_pow_sum, Finset.prod_congr rfl (fun b _ => hw b), Finset.prod_mul_distrib,
      ← map_pow, hcg, map_mul]; ring
  · have hm1 : laurentMonomial e a₀ ∈ Desingularization.LogRegularModels.radical R1 (Desingularization.LogRegularModels.spanIn R1 {g}) := by
      rw [hr]; exact ⟨hA1R1 hmA1, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
    obtain ⟨-, n, hn⟩ := hm1
    rw [spanIn_idem] at hn
    obtain ⟨c, hc, hcg⟩ := mem_spanIn_singleton.1 hn
    refine ⟨T.mul_mem (hA3T (map_mem_cubeChart hmA1)) hPT, n, mem_spanIn_singleton.2 ⟨i c * (∏ b, v b) ^ n,
      T.mul_mem (hR1T c hc) (T.pow_mem hPT n), ?_⟩⟩
    rw [mul_pow, ← map_pow, hcg, map_mul]; ring

theorem mem_spec_cubeChart_of_dominates (hB : SubalgebraSpectrumProperties k) (i : K →ₐ[k] K') {m : ℕ} (v : Fin m → K') (hv0 : ∀ b, v b ≠ 0) (N : Fin m → ℕ)
    {A1 R : Subalgebra k K} {r : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {a : Fin r → ℤ} {g u : K}
    (hRA1 : R ∈ Desingularization.LogRegularModels.spec A1) (hQA1 : ∀ q ∈ Q, laurentMonomial e q ∈ A1) (haQ : a ∈ Q) (hu : Desingularization.LogRegularModels.IsUnitIn R u) (hgu : g = u * laurentMonomial e a)
    (hch : Desingularization.LogRegularModels.IsAffineChart (cubeChart i A1 e v hv0 Q a N)) {R' : Subalgebra k K'} (hR' : R' ∈ Desingularization.LogRegularModels.spec (cubeChartOfGenerator i R g v N))
    (hdom : Desingularization.LogRegularModels.Dominates R' (R.map i)) : R' ∈ Desingularization.LogRegularModels.spec (cubeChart i A1 e v hv0 Q a N) := by
  have hRA1' := hB.spec_iff.1 hRA1
  have hA1R : A1 ≤ R := hRA1'.2.1
  have hiu : i u ≠ 0 := (map_ne_zero i).2 hu.2.1
  set D := Algebra.adjoin k ((R.map i : Set K') ∪ Set.range v ∪ Set.range (fun b => i g ^ N b / v b)) with hD
  have hiD : ∀ x ∈ R, i x ∈ D :=
    fun x hx => Algebra.subset_adjoin (Or.inl (Or.inl (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)))
  have hvD : ∀ b, v b ∈ D := fun b => Algebra.subset_adjoin (Or.inl (Or.inr ⟨b, rfl⟩))
  have hqD : ∀ b, i g ^ N b / v b ∈ D := fun b => Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)
  have hgen : ∀ b, laurentMonomial (extendUnitsByVars i e v hv0) (embedLeft r m (N b • a) - embedRight r m (Pi.single b 1)) =
      i (u⁻¹) ^ N b * (i g ^ N b / v b) := by
    intro b
    rw [laurentMonomial_extendUnitsByVars_embedLeft_sub_embedRight, hgu, map_inv₀, map_mul, mul_pow, div_eq_mul_inv, ← mul_assoc, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hiu, one_pow, one_mul]
  have hM : prodNatSubmonoid m Q ⊔ toricGeneratorSubmonoid r a N ≤ monomialExponentSubmonoid (extendUnitsByVars i e v hv0) D := by
    refine sup_le ?_ ?_
    · intro q hq
      rw [mem_monomialExponentSubmonoid, laurentMonomial_extendUnitsByVars_of_mem_prodNatSubmonoid i e v hv0 hq]
      exact D.mul_mem (hiD _ (hA1R (hQA1 _ hq.1))) (Subalgebra.prod_mem _ fun b _ => D.pow_mem (hvD b) _)
    · rw [toricGeneratorSubmonoid, AddSubmonoid.closure_le]
      rintro _ ⟨b, rfl⟩
      show _ ∈ monomialExponentSubmonoid (extendUnitsByVars i e v hv0) D
      rw [mem_monomialExponentSubmonoid, hgen]; exact D.mul_mem (D.pow_mem (hiD _ hu.2.2) _) (hqD b)
  apply mem_spec_of_le_normalize hB hch hR' (D := D)
  · apply Algebra.adjoin_le
    rintro x (hx | ⟨q, hq, rfl⟩)
    · have : cubeChartBase i A1 v ≤ D := Algebra.adjoin_le (by
        rintro y (⟨z, hz, rfl⟩ | ⟨b, rfl⟩)
        exacts [hiD z (hA1R hz), hvD b])
      exact le_normalize D (this hx)
    · exact Algebra.subset_adjoin (isIntegral_laurentMonomial_of_mem_saturation hM hq)
  · intro T hT hdomT
    have hA3T := le_of_mem_spec hB hT
    have hiT : ∀ x ∈ R, i x ∈ T := by
      intro x hx
      obtain ⟨a', ha', b', hb', hbu, rfl⟩ := hRA1'.2.2 x hx
      have hbT : i b' ∈ T := hA3T (map_mem_cubeChart hb')
      have hbR' : Desingularization.LogRegularModels.IsUnitIn R' (i b') := ⟨hdom.1 (Subalgebra.mem_map.2 ⟨b', hA1R hb', rfl⟩), (map_ne_zero i).2 hbu.2.1,
        by rw [← map_inv₀]; exact hdom.1 (Subalgebra.mem_map.2 ⟨_, hbu.2.2, rfl⟩)⟩
      have hbU : Desingularization.LogRegularModels.IsUnitIn T (i b') := by
        by_contra hc; exact (hdomT.2 ⟨hbT, hc⟩).2 hbR'
      rw [div_eq_mul_inv, map_mul, map_inv₀]; exact T.mul_mem (hA3T (map_mem_cubeChart ha')) hbU.2.2
    apply Algebra.adjoin_le
    rintro x ((⟨z, hz, rfl⟩ | ⟨b, rfl⟩) | ⟨b, rfl⟩)
    · exact hiT z hz
    · exact hA3T (var_mem_cubeChart b)
    · have : i g ^ N b / v b = i u ^ N b * laurentMonomial (extendUnitsByVars i e v hv0) (embedLeft r m (N b • a) - embedRight r m (Pi.single b 1)) := by
        rw [laurentMonomial_extendUnitsByVars_embedLeft_sub_embedRight, hgu, map_mul, mul_pow, div_eq_mul_inv, mul_assoc]
      show i g ^ N b / v b ∈ T
      rw [this]; exact T.mul_mem (T.pow_mem (hiT u hu.1) _) (hA3T (laurentMonomial_mem_cubeChart (embedLeft_sub_embedRight_single_mem_cubeChartSubmonoid Q a N b)))
end
end Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood
