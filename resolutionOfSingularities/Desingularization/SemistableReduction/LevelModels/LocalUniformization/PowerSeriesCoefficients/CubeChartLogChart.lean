import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem radical_span (R : Subalgebra vk.integer K) (X : Set K) : radical R (span R X) = radical R X := by
  unfold radical; rw [span_span]

theorem radical_subset_radical_of_mem {T : Subalgebra vk.integer K} {x y : K} (h : x ∈ radical T {y}) : radical T {x} ⊆ radical T {y} := by
  rintro f ⟨hf, n, hn⟩
  obtain ⟨hx, p, hp⟩ := h
  obtain ⟨c, hc, hcx⟩ := mem_span_singleton.1 hn
  obtain ⟨d, hd, hdy⟩ := mem_span_singleton.1 hp
  refine ⟨hf, n * p, mem_span_singleton.2 ⟨c ^ p * d, T.mul_mem (T.pow_mem hc p) hd, ?_⟩⟩
  rw [pow_mul, hcx, mul_pow, hdy]; ring

theorem radical_span_eq_of_mem_radical {T : Subalgebra vk.integer K} {x y : K} (hx : x ∈ radical T {y}) (hy : y ∈ radical T {x}) :
    radical T (span T {x}) = radical T {y} := by
  rw [radical_span]; exact (radical_subset_radical_of_mem hx).antisymm (radical_subset_radical_of_mem hy)

theorem isLocalSubalgebra_comap (hB : SpecLocalizationProperties vk) (i : K →ₐ[k] K') {T : Subalgebra vk.integer K'} (hT : IsLocalSubalgebra T) : IsLocalSubalgebra (T.comap (i.restrictScalars vk.integer)) := by
  have hU : ∀ x : K, IsUnitIn T (i x) → IsUnitIn (T.comap (i.restrictScalars vk.integer)) x := by
    rintro x ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => h2 (by rw [h, map_zero]), ?_⟩
    show i x⁻¹ ∈ T; rw [map_inv₀]; exact h3
  intro x hx
  rcases hT (i x) hx with h | h
  · exact Or.inl (hU x h)
  · right; apply hU; rw [map_sub, map_one]; exact h

theorem mem_spec_of_le_normalization (hB : SpecLocalizationProperties vk) {A' D S : Subalgebra vk.integer K} (hA' : GlobalPrincipalization.IsAffineChart A') (hS : S ∈ spec (GlobalPrincipalization.normalization D))
    (hA'B : A' ≤ GlobalPrincipalization.normalization D) (hDR : ∀ R', R' ∈ spec A' → Dominates S R' → D ≤ R') : S ∈ spec A' := by
  have hSl : IsLocalSubalgebra S := (hB.spec_iff.1 hS).1
  have hBS : GlobalPrincipalization.normalization D ≤ S := le_of_mem_spec hB hS
  obtain ⟨R', ⟨hR'A', hdom⟩, -⟩ := hB.centre hSl (hA'B.trans hBS)
  have hN : IsNormal R' := (hB.pt ⟨A', hA', hR'A'⟩).2.1
  have hDR' : D ≤ R' := hDR R' hR'A' hdom
  have hBR' : GlobalPrincipalization.normalization D ≤ R' := by
    apply Algebra.adjoin_le
    intro x hx
    apply hN x
    rw [hB.normal_val]
    intro O hO hR'O
    exact hB.normal_val.1 hx O hO (hDR'.trans hR'O)
  have hR'B : R' ∈ spec (GlobalPrincipalization.normalization D) := hB.mid hR'A' hA'B hBR'
  obtain ⟨R0, -, huniq⟩ := hB.centre hSl hBS
  have e1 : R' = R0 := huniq R' ⟨hR'B, hdom⟩
  have e2 : S = R0 := huniq S ⟨hS, le_rfl, fun _ hx => hx⟩
  rw [e2, ← e1]; exact hR'A'
end

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem map_mem_cubeChart {i : K →ₐ[k] K'} {A1 : Subalgebra vk.integer K} {r m : ℕ} {e : Fin r → Kˣ} {v : Fin m → K'}
    {hv0 : ∀ b, v b ≠ 0} {Q : Set (k × (Fin r → ℤ))} {a : k × (Fin r → ℤ)} {N : Fin m → ℕ} {x : K} (hx : x ∈ A1) :
    i x ∈ cubeChart i A1 e v hv0 Q a N :=
  Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩))))

theorem var_mem_cubeChart {i : K →ₐ[k] K'} {A1 : Subalgebra vk.integer K} {r m : ℕ} {e : Fin r → Kˣ} {v : Fin m → K'}
    {hv0 : ∀ b, v b ≠ 0} {Q : Set (k × (Fin r → ℤ))} {a : k × (Fin r → ℤ)} {N : Fin m → ℕ} (b : Fin m) :
    v b ∈ cubeChart i A1 e v hv0 Q a N :=
  Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)))

theorem monomialTerm_mem_cubeChart {i : K →ₐ[k] K'} {A1 : Subalgebra vk.integer K} {r m : ℕ} {e : Fin r → Kˣ} {v : Fin m → K'}
    {hv0 : ∀ b, v b ≠ 0} {Q : Set (k × (Fin r → ℤ))} {a : k × (Fin r → ℤ)} {N : Fin m → ℕ} {q : k × (Fin (r + m) → ℤ)}
    (hq : q ∈ cubeMonoid Q a N) : monomialTerm (appendVarUnits i e v hv0) q ∈ cubeChart i A1 e v hv0 Q a N :=
  Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩)

theorem monomialTerm_inlExponents (i : K →ₐ[k] K') {r m : ℕ} (e : Fin r → Kˣ) (v : Fin m → K') (hv0 : ∀ b, v b ≠ 0) (p : k × (Fin r → ℤ)) :
    monomialTerm (appendVarUnits i e v hv0) (p.1, inlExponents r m p.2) = i (monomialTerm e p) := by
  rw [monomialTerm_appendVarUnits]; simp

theorem radical_span_map_eq_of_radical_span_eq (hB : SpecLocalizationProperties vk) (i : K →ₐ[k] K') {A1 : Subalgebra vk.integer K} {A' : Subalgebra vk.integer K'}
    (hle : ∀ x ∈ A1, i x ∈ A') {g x₀ : K} (hg : g ∈ A1) (hx₀ : x₀ ∈ A1)
    (hrad : ∀ R1 ∈ spec A1, radical R1 (span R1 {g}) = radical R1 {x₀}) :
    ∀ T ∈ spec A', radical T (span T {i g}) = radical T {i x₀} := by
  intro T hT
  have hA'T := le_of_mem_spec hB hT
  have hTloc : IsLocalSubalgebra T := (hB.spec_iff.1 hT).1
  have hA1c : A1 ≤ T.comap (i.restrictScalars vk.integer) := fun x hx => hA'T (hle x hx)
  obtain ⟨R1, ⟨hR1, hdom1⟩, -⟩ := hB.centre (isLocalSubalgebra_comap hB i hTloc) hA1c
  have hR1T : ∀ x ∈ R1, i x ∈ T := fun x hx => hdom1.1 hx
  have hA1R1 := le_of_mem_spec hB hR1
  have hr := hrad R1 hR1
  apply radical_span_eq_of_mem_radical
  · have hg1 : g ∈ radical R1 {x₀} := by
      rw [← hr]
      exact ⟨hA1R1 hg, 1, by rw [pow_one]; exact Submodule.subset_span (Submodule.subset_span rfl)⟩
    obtain ⟨-, n, hn⟩ := hg1
    obtain ⟨c, hc, hcg⟩ := mem_span_singleton.1 hn
    exact ⟨hA'T (hle g hg), n, mem_span_singleton.2 ⟨i c, hR1T c hc, by rw [← map_pow, hcg, map_mul]⟩⟩
  · have hm1 : x₀ ∈ radical R1 (span R1 {g}) := by
      rw [hr]; exact ⟨hA1R1 hx₀, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
    obtain ⟨-, n, hn⟩ := hm1
    rw [span_span] at hn
    obtain ⟨c, hc, hcg⟩ := mem_span_singleton.1 hn
    exact ⟨hA'T (hle _ hx₀), n, mem_span_singleton.2 ⟨i c, hR1T c hc, by rw [← map_pow, hcg, map_mul]⟩⟩

theorem radical_span_cubeChart_eq (hB : SpecLocalizationProperties vk) (i : K →ₐ[k] K') {m : ℕ} (v : Fin m → K') (hv0 : ∀ b, v b ≠ 0) (N : Fin m → ℕ)
    {A1 : Subalgebra vk.integer K} {r : ℕ} {e : Fin r → Kˣ} {Q : Set (k × (Fin r → ℤ))} {a a₀ : k × (Fin r → ℤ)} {g : K}
    (hQA1 : ∀ q ∈ Q, monomialTerm e q ∈ A1) (ha₀Q : a₀ ∈ Q) (hgA1 : g ∈ A1)
    (hrad : ∀ R1 ∈ spec A1, radical R1 (span R1 {g}) = radical R1 {monomialTerm e a₀}) :
    ∀ T ∈ spec (cubeChart i A1 e v hv0 Q a N), radical T (span T {i g}) = radical T {monomialTerm (appendVarUnits i e v hv0) (a₀.1, inlExponents r m a₀.2)} := by
  rw [monomialTerm_inlExponents]
  exact radical_span_map_eq_of_radical_span_eq hB i (fun x hx => map_mem_cubeChart hx) hgA1 (hQA1 _ ha₀Q) hrad

theorem isLogChart_cubeChart (hB : SpecLocalizationProperties vk) (i : K →ₐ[k] K') {m : ℕ} (v : Fin m → K') (hv : AlgebraicIndependent i.fieldRange v)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (hv0 : ∀ b, v b ≠ 0) (N : Fin m → ℕ)
    {A1 : Subalgebra vk.integer K} {r c d n : ℕ} {e : Fin r → Kˣ} {t : Fin n → Fin r → kˣ} (hn : 0 < n)
    {y : Fin c → K} {W : Fin d → K} {a₀ a : k × (Fin r → ℤ)} {g : K} (hgA1 : g ∈ A1)
    (h : IsLogChart (fun S => span S {g}) A1 e (polytopeMonoid vk t) y W a₀) (ha : a ∈ polytopeMonoid vk t) (ha0 : a.1 ≠ 0) :
    IsLogChart (fun S => span S {i g}) (cubeChart i A1 e v hv0 (polytopeMonoid vk t) a N) (appendVarUnits i e v hv0) (cubeMonoid (polytopeMonoid vk t) a N) (i ∘ y) (i ∘ W)
      (a₀.1, inlExponents r m a₀.2) := by
  refine isLogChart_cubeChart_of_radical_eq hB i v hv hgen hv0 N hn h ha ha0 _ ?_
  obtain ⟨-, -, ⟨hPA, -⟩, -, ha₀, -, -, hrad⟩ := h
  exact radical_span_cubeChart_eq hB i v hv0 N (fun q hq => hPA (HomogeneousComponents.monomialTerm_mem_monoidTermAlgebra e y W hq)) ha₀ hgA1 hrad

theorem mem_spec_cubeChart_of_dominates (hB : SpecLocalizationProperties vk) (i : K →ₐ[k] K') {m : ℕ} (v : Fin m → K') (hv0 : ∀ b, v b ≠ 0) (N : Fin m → ℕ)
    {A1 R : Subalgebra vk.integer K} {r n : ℕ} {e : Fin r → Kˣ} {t : Fin n → Fin r → kˣ} {a : k × (Fin r → ℤ)} {g u : K}
    (hRA1 : R ∈ spec A1) (hQA1 : ∀ q ∈ polytopeMonoid vk t, monomialTerm e q ∈ A1) (haQ : a ∈ polytopeMonoid vk t) (ha0 : a.1 ≠ 0) (hu : IsUnitIn R u)
    (hgu : g = u * monomialTerm e a)
    (hch : GlobalPrincipalization.IsAffineChart (cubeChart i A1 e v hv0 (polytopeMonoid vk t) a N)) {R' : Subalgebra vk.integer K'} (hR' : R' ∈ spec (cubeChartOfGenerator i R g v N))
    (hdom : Dominates R' (R.map (i.restrictScalars vk.integer))) : R' ∈ spec (cubeChart i A1 e v hv0 (polytopeMonoid vk t) a N) := by
  have hRA1' := hB.spec_iff.1 hRA1
  have hA1R : A1 ≤ R := hRA1'.2.1
  have hiu : i u ≠ 0 := (map_ne_zero i).2 hu.2.1
  set D := Algebra.adjoin vk.integer ((R.map (i.restrictScalars vk.integer) : Set K') ∪ Set.range v ∪ Set.range (fun b => i g ^ N b / v b)) with hD
  have hiD : ∀ x ∈ R, i x ∈ D :=
    fun x hx => Algebra.subset_adjoin (Or.inl (Or.inl (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)))
  have hvD : ∀ b, v b ∈ D := fun b => Algebra.subset_adjoin (Or.inl (Or.inr ⟨b, rfl⟩))
  have hqD : ∀ b, i g ^ N b / v b ∈ D := fun b => Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)
  have hgq : ∀ b, i g ^ N b / v b = i u ^ N b * (i (monomialTerm e a) ^ N b / v b) := by
    intro b
    rw [hgu, map_mul, mul_pow, mul_div_assoc]
  have hgen : ∀ b, i (monomialTerm e a) ^ N b / v b = i (u⁻¹) ^ N b * (i g ^ N b / v b) := by
    intro b
    rw [hgq, ← mul_assoc, ← mul_pow, map_inv₀, inv_mul_cancel₀ hiu, one_pow, one_mul]
  apply mem_spec_of_le_normalization hB hch hR' (D := D)
  · apply Algebra.adjoin_le
    rintro x (hx | ⟨q, hq, rfl⟩)
    · have : adjoinChartVars i A1 v ≤ D := Algebra.adjoin_le (by
        rintro y (⟨z, hz, rfl⟩ | ⟨b, rfl⟩)
        exacts [hiD z (hA1R hz), hvD b])
      exact le_normalize D (this hx)
    · refine le_normalize D (monomialTerm_mem_of_mem_cubeMonoid i e v hv0 ha0 N D (fun p hp => hiD _ (hA1R (hQA1 p hp))) hvD (fun b => ?_) hq)
      rw [hgen]; exact D.mul_mem (D.pow_mem (hiD _ hu.2.2) _) (hqD b)
  · intro T hT hdomT
    have hA3T := le_of_mem_spec hB hT
    have hiT : ∀ x ∈ R, i x ∈ T := by
      intro x hx
      obtain ⟨a', ha', b', hb', hbu, rfl⟩ := hRA1'.2.2 x hx
      have hbT : i b' ∈ T := hA3T (map_mem_cubeChart hb')
      have hbR' : IsUnitIn R' (i b') := ⟨hdom.1 (Subalgebra.mem_map.2 ⟨b', hA1R hb', rfl⟩), (map_ne_zero i).2 hbu.2.1,
        by rw [← map_inv₀]; exact hdom.1 (Subalgebra.mem_map.2 ⟨_, hbu.2.2, rfl⟩)⟩
      have hbU : IsUnitIn T (i b') := by
        by_contra hc; exact (hdomT.2 ⟨hbT, hc⟩).2 hbR'
      rw [div_eq_mul_inv, map_mul, map_inv₀]; exact T.mul_mem (hA3T (map_mem_cubeChart ha')) hbU.2.2
    apply Algebra.adjoin_le
    rintro x ((⟨z, hz, rfl⟩ | ⟨b, rfl⟩) | ⟨b, rfl⟩)
    · exact hiT z hz
    · exact hA3T (var_mem_cubeChart b)
    · show i g ^ N b / v b ∈ T
      rw [hgq, ← monomialTerm_pow_div_var i e v hv0 a N b]
      exact T.mul_mem (T.pow_mem (hiT u hu.1) _) (hA3T (monomialTerm_mem_cubeChart (pow_sub_single_mem_cubeMonoid t haQ ha0 N b)))
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood
