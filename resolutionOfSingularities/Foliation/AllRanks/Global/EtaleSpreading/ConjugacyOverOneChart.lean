import Foliation.AllRanks.Global.EtaleSpreading.GaloisTransitivityOfNormalisation
import Foliation.AllRanks.Global.EtaleSpreading.RadicalOfBoundaryEquationPrime
import Foliation.AllRanks.Global.EtaleSpreading.GoingDownHeightOnePrime
import Foliation.AllRanks.Global.EtaleSpreading.RelativeBridgeAlgebra

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Statement.RationalCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem radical_span_isPrime_of_elementwise (O : Subalgebra k E) (x : E) (hx : x ∈ O)
    (h : (∀ a ∈ O, ∀ b ∈ O, (∃ N : ℕ, ∃ c ∈ O, (a * b) ^ N = c * x) →
      (∃ N : ℕ, ∃ c ∈ O, a ^ N = c * x) ∨ (∃ N : ℕ, ∃ c ∈ O, b ^ N = c * x)) ∧ ¬ ∃ c ∈ O, (1 : E) = c * x) :
    (Ideal.span {(⟨x, hx⟩ : O)}).radical.IsPrime := by
  have hmem : ∀ z : O, z ∈ (Ideal.span {(⟨x, hx⟩ : O)}).radical ↔ ∃ N : ℕ, ∃ c ∈ O, (z : E) ^ N = c * x := by
    intro z
    constructor
    · rintro ⟨N, hN⟩
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hN
      refine ⟨N, c, c.2, ?_⟩
      have h := congrArg (fun w : O => (w : E)) hc
      simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul] at h
      exact h.symm
    · rintro ⟨N, c, hc, he⟩
      refine ⟨N, Ideal.mem_span_singleton'.2 ⟨⟨c, hc⟩, ?_⟩⟩
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul]
      exact he.symm
  rw [Ideal.isPrime_iff]
  refine ⟨fun htop => h.2 ?_, fun {a b} hab => ?_⟩
  · have h1 : (1 : O) ∈ (Ideal.span {(⟨x, hx⟩ : O)}).radical := htop ▸ Submodule.mem_top
    obtain ⟨N, c, hc, he⟩ := (hmem 1).1 h1
    exact ⟨c, hc, by simpa using he⟩
  · obtain ⟨N, c, hc, he⟩ := (hmem _).1 hab
    rcases h.1 a a.2 b b.2 ⟨N, c, hc, by simpa using he⟩ with h' | h'
    · exact Or.inl ((hmem a).2 h')
    · exact Or.inr ((hmem b).2 h')

theorem comap_eq_contraction_of_height_one (K : IntermediateField k E) (A : Subalgebra k E) (hAK : ∀ z ∈ A, z ∈ K)
    (hic : IsIntegrallyClosed A) {r m : ℕ} (hm : 0 < m) (G n : Fin r → E) (hG : ∀ i, G i ∈ A)
    (hn : ∀ i, n i ^ m = G i) (i : Fin r) (T : Ideal A) (q : Ideal A) (hq : q.IsPrime)
    (hTq : ∀ Q : Ideal A, Q.IsPrime → Q ≤ q → (⟨G i, hG i⟩ : A) ∈ Q →
      (∀ q' : Ideal A, q'.IsPrime → (⟨G i, hG i⟩ : A) ∈ q' → q' ≤ Q → q' = Q) → Q = T)
    (P : Ideal (kummerNormalization K (localizationAt A q) n m)) (hP : P.IsPrime) (hP1 : P.height = 1)
    (hnP : (n i)⁻¹ ∉ localizationAt (kummerNormalization K (localizationAt A q) n m) P) (a : A) :
    (⟨a, Local.Uniformization.le_onor K A hAK n m a.2⟩ : kummerNormalization K A n m) ∈
      P.comap (Subalgebra.inclusion (Local.Uniformization.onor_le_onor_locAt K A q hq n m)) ↔ a ∈ T := by
  have hOK : ∀ z ∈ (localizationAt A q), z ∈ K := Local.Uniformization.locAt_subset_field K A hAK q
  haveI : IsIntegrallyClosed (localizationAt A q) := Local.Slicing.isIntegrallyClosed_localizationAt A q hq hic
  have hAO : A ≤ (localizationAt A q) := Local.Slicing.le_localizationAt A q hq
  have hOO : (localizationAt A q) ≤ kummerNormalization K (localizationAt A q) n m := Local.Uniformization.le_onor K (localizationAt A q) hOK n m
  have hAOn : A ≤ kummerNormalization K A n m := Local.Uniformization.le_onor K A hAK n m
  have hOLn : kummerNormalization K A n m ≤ kummerNormalization K (localizationAt A q) n m := Local.Uniformization.onor_le_onor_locAt K A q hq n m
  have hnO : n i ∈ kummerNormalization K (localizationAt A q) n m := by
    have hpow : n i ^ m ∈ (localizationAt A q) := by rw [hn i]; exact hAO (hG i)
    exact ⟨isIntegral_of_pow_mem hm hpow, Local.Uniformization.n_mem_kprime K n m i⟩
  let x : kummerNormalization K (localizationAt A q) n m := ⟨n i, hnO⟩
  have hxP : x ∈ P := by
    by_contra hx
    exact hnP ((Local.Slicing.mem_localizationAt_iff _ P hP _).2 ⟨1, x, hx, by simp [x]⟩)
  have hx0 : n i ≠ 0 := by
    intro h0; apply hnP; rw [h0, inv_zero]; exact Subalgebra.zero_mem _
  let Qd : Ideal A := (P.comap (Subalgebra.inclusion hOLn)).comap (Subalgebra.inclusion hAOn)
  have hQdp : Qd.IsPrime := by
    haveI := hP
    exact Ideal.comap_isPrime _ _
  show a ∈ Qd ↔ a ∈ T
  have hGQ : (⟨G i, hG i⟩ : A) ∈ Qd := by
    have e : Subalgebra.inclusion hOLn (Subalgebra.inclusion hAOn ⟨G i, hG i⟩) = x ^ m :=
      Subtype.ext (by simp [x, hn i])
    show Subalgebra.inclusion hOLn (Subalgebra.inclusion hAOn ⟨G i, hG i⟩) ∈ P
    rw [e]; exact Ideal.pow_mem_of_mem P hxP m hm
  have hQq : Qd ≤ q := by
    intro s hs
    by_contra hsq
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one]
    have hinv : (s : E)⁻¹ ∈ kummerNormalization K (localizationAt A q) n m := Local.Uniformization.inv_mem_onor K A hAK q hq n m s hsq
    have hs0 : (s : E) ≠ 0 := Local.Slicing.coe_ne_zero_of_not_mem_prime A q hq hsq
    have e : (1 : kummerNormalization K (localizationAt A q) n m) = Subalgebra.inclusion hOLn (Subalgebra.inclusion hAOn s) * ⟨_, hinv⟩ :=
      Subtype.ext (by simp [hs0])
    rw [e]; exact P.mul_mem_right _ hs
  have hmin : ∀ q' : Ideal A, q'.IsPrime → (⟨G i, hG i⟩ : A) ∈ q' → q' ≤ Qd → q' = Qd := by
    intro q' hq' hGq' hle
    letI : Algebra A (localizationAt A q) := (Subalgebra.inclusion hAO).toRingHom.toAlgebra
    haveI := Local.Slicing.isLocalization_localizationAt A q hq
    have hdisj : Disjoint (q.primeCompl : Set A) q' := by
      rw [Set.disjoint_left]; intro s hs hs'; exact hs (hQq (hle hs'))
    have hq''p : (q'.map (algebraMap A (localizationAt A q))).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl (localizationAt A q) q' hq' hdisj
    have hcm : (q'.map (algebraMap A (localizationAt A q))).comap (algebraMap A (localizationAt A q)) = q' :=
      IsLocalization.under_map_of_isPrime_disjoint q.primeCompl (localizationAt A q) hq' hdisj
    have hG'' : (⟨G i, hAO (hG i)⟩ : (localizationAt A q)) ∈ q'.map (algebraMap A (localizationAt A q)) := Ideal.mem_map_of_mem _ hGq'
    have hle'' : q'.map (algebraMap A (localizationAt A q)) ≤ P.comap (Subalgebra.inclusion hOO) := by
      rw [Ideal.map_le_iff_le_comap]
      intro s hs
      exact hle hs
    have heq := comap_eq_minimalPrime_of_height_one K (localizationAt A q) hOK n P hP hP1 x hxP hx0 ⟨G i, hAO (hG i)⟩
      (by simp [x, hn i]) _ hq''p hG'' hle''
    have hQd' : Qd = (P.comap (Subalgebra.inclusion hOO)).comap (algebraMap A (localizationAt A q)) := by
      ext s; exact Iff.rfl
    rw [hQd', ← heq, hcm]
  rw [hTq Qd hQdp hQq hGQ hmin]

theorem conj_primeDivisors_over_chart (K : IntermediateField k E) [CharZero k] [IsAlgClosed E] [Algebra.IsAlgebraic K E]
    (A : Subalgebra k E) (hAK : ∀ z ∈ A, z ∈ K) (hfg : A.FG) (hic : IsIntegrallyClosed A)
    (hfrac : ∀ x ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) {r m : ℕ} (hm : 0 < m) (G n : Fin r → E)
    (hG : ∀ i, G i ∈ A) (hn : ∀ i, n i ^ m = G i) (i : Fin r) (T : Ideal A)
    (q₁ q₂ : Ideal A) (hq₁ : q₁.IsPrime) (hq₂ : q₂.IsPrime)
    (hT₁ : ∀ Q : Ideal A, Q.IsPrime → Q ≤ q₁ → (⟨G i, hG i⟩ : A) ∈ Q →
      (∀ q' : Ideal A, q'.IsPrime → (⟨G i, hG i⟩ : A) ∈ q' → q' ≤ Q → q' = Q) → Q = T)
    (hT₂ : ∀ Q : Ideal A, Q.IsPrime → Q ≤ q₂ → (⟨G i, hG i⟩ : A) ∈ Q →
      (∀ q' : Ideal A, q'.IsPrime → (⟨G i, hG i⟩ : A) ∈ q' → q' ≤ Q → q' = Q) → Q = T)
    (O₁ O₂ : Subalgebra k E) (e₁ : localizationAt A q₁ = O₁) (e₂ : localizationAt A q₂ = O₂)
    (P₁ : Ideal (kummerNormalization K O₁ n m)) (P₂ : Ideal (kummerNormalization K O₂ n m)) (hP₁ : P₁.IsPrime) (hP₂ : P₂.IsPrime)
    (hh₁ : P₁.height = 1) (hh₂ : P₂.height = 1)
    (hn₁ : (n i)⁻¹ ∉ localizationAt (kummerNormalization K O₁ n m) P₁) (hn₂ : (n i)⁻¹ ∉ localizationAt (kummerNormalization K O₂ n m) P₂) :
    ∃ σ : E ≃ₐ[K] E, (localizationAt (kummerNormalization K O₁ n m) P₁).map ((σ : E →ₐ[K] E).restrictScalars k) =
      localizationAt (kummerNormalization K O₂ n m) P₂ := by
  subst e₁ e₂
  have h1 := comap_eq_contraction_of_height_one K A hAK hic hm G n hG hn i T q₁ hq₁ hT₁ P₁ hP₁ hh₁ hn₁
  have h2 := comap_eq_contraction_of_height_one K A hAK hic hm G n hG hn i T q₂ hq₂ hT₂ P₂ hP₂ hh₂ hn₂
  haveI := hP₁
  haveI := hP₂
  rw [Local.Uniformization.locAt_onor_locAt_eq K A hAK q₁ hq₁ n m P₁, Local.Uniformization.locAt_onor_locAt_eq K A hAK q₂ hq₂ n m P₂]
  exact exists_conj_locAt_of_comap_eq K A hAK hfg hic hfrac hm G n hG hn _ _ (Ideal.comap_isPrime _ _)
    (Ideal.comap_isPrime _ _) (fun a => (h1 a).trans (h2 a).symm)

end Foliation.AllRanks.Global.EtaleSpreading
