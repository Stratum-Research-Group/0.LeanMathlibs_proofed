import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SameTranscendenceDegree.ExchangeAndTaylorPrinciples
import Desingularization.SemistableReduction.SameTranscendenceDegree.IsolatedSimpleRoot
import Desingularization.SemistableReduction.GoodOpenLoci.SeparatingPolynomial
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization
namespace FarPrimitiveElement

theorem exists_not_mem_of_subsingleton {κ ι : Type*} [Infinite κ] [Finite ι] (S : ι → Set κ)
    (hS : ∀ i, (S i).Subsingleton) : ∃ lam, ∀ i, lam ∉ S i := by
  have hfin : (⋃ i, S i).Finite := Set.finite_iUnion fun i => (hS i).finite
  obtain ⟨lam, hl⟩ := hfin.exists_notMem
  exact ⟨lam, fun i hi => hl (Set.mem_iUnion.2 ⟨i, hi⟩)⟩

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem subsingleton_setOf_valuation_add_smul_lt (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (r : ℝ≥0) (A B : Ω) (h : r ≤ w A ∨ r ≤ w B) :
    {lam : k | w (A + algebraMap k Ω lam * B) < r}.Subsingleton := by
  intro a ha b hb
  by_contra hne
  have ha' : w (A + algebraMap k Ω a * B) < r := ha
  have hb' : w (A + algebraMap k Ω b * B) < r := hb
  have hd : w (algebraMap k Ω (a - b)) = 1 := hw _ (sub_ne_zero.2 hne)
  have hB : w B < r := by
    have h1 : algebraMap k Ω (a - b) * B =
        (A + algebraMap k Ω a * B) - (A + algebraMap k Ω b * B) := by
      rw [map_sub]; ring
    have h2 := w.map_sub (A + algebraMap k Ω a * B) (A + algebraMap k Ω b * B)
    rw [← h1, w.map_mul, hd, one_mul] at h2
    exact lt_of_le_of_lt h2 (max_lt ha' hb')
  have hle : w (algebraMap k Ω a) ≤ 1 := by
    by_cases h0 : a = 0
    · simp [h0]
    · exact (hw a h0).le
  have hA : w A < r := by
    have h1 : A = (A + algebraMap k Ω a * B) - algebraMap k Ω a * B := by ring
    rw [h1]
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ha' ?_)
    rw [w.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hle) hB
  rcases h with h | h
  · exact absurd hA (not_lt.2 h)
  · exact absurd hB (not_lt.2 h)

theorem subsingleton_setOf_add_smul_eq_zero (A B : Ω) (h : A ≠ 0 ∨ B ≠ 0) :
    {lam : k | A + algebraMap k Ω lam * B = 0}.Subsingleton := by
  intro a ha b hb
  by_contra hne
  have ha' : A + algebraMap k Ω a * B = 0 := ha
  have hb' : A + algebraMap k Ω b * B = 0 := hb
  have hd : algebraMap k Ω (a - b) ≠ 0 :=
    (_root_.map_ne_zero _).2 (sub_ne_zero.2 hne)
  have hB : B = 0 := by
    have h1 : algebraMap k Ω (a - b) * B = 0 := by
      rw [map_sub]; linear_combination ha' - hb'
    exact (mul_eq_zero.1 h1).resolve_left hd
  have hA : A = 0 := by simpa [hB] using ha'
  rcases h with h | h
  · exact h hA
  · exact h hB

theorem algHom_aeval_pair {E L : Type*} [Field E] [Field L] [Algebra E L] [Algebra E Ω] (φ : L →ₐ[E] Ω)
    (a b : L) (P : MvPolynomial (Fin 2) E) :
    φ (MvPolynomial.aeval ![a, b] P) = MvPolynomial.aeval ![φ a, φ b] P := by
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  ext i
  fin_cases i <;> rfl

theorem exists_linear_primitiveElement_far_of_infinite {E : Type u} [Field E] [Algebra k E] [Algebra E Ω] [IsScalarTower k E Ω]
    [IsAlgClosed Ω] [Infinite k] (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (u v : Ω) (ρ : ℝ≥0)
    (hu : IsSeparable E u) (hv : IsSeparable E v)
    (hyp : ∀ u' v' : Ω, (∀ P : MvPolynomial (Fin 2) E, MvPolynomial.aeval ![u, v] P = 0 →
        MvPolynomial.aeval ![u', v'] P = 0) → w (u' - u) < ρ → w (v' - v) < ρ → u' = u ∧ v' = v) :
    ∃ (lam : k) (m : E[X]), aeval (u + algebraMap k Ω lam * v) m = 0 ∧
      aeval (u + algebraMap k Ω lam * v) (derivative m) ≠ 0 ∧
      (∀ b : Ω, aeval b m = 0 → b ≠ u + algebraMap k Ω lam * v →
        ρ ≤ w (b - (u + algebraMap k Ω lam * v))) ∧
      u ∈ adjoin E {u + algebraMap k Ω lam * v} ∧ v ∈ adjoin E {u + algebraMap k Ω lam * v} := by
  classical
  let L : IntermediateField E Ω := adjoin E {u, v}
  have : FiniteDimensional E L := finiteDimensional_adjoin (by
    intro x hx
    rcases hx with rfl | rfl
    · exact hu.isIntegral
    · exact hv.isIntegral)
  have : Algebra.IsSeparable E L := isSeparable_adjoin_pair_of_isSeparable E Ω hu hv
  have hA : ∀ x : L, ((minpoly E x).map (algebraMap E Ω)).Splits := fun x => IsAlgClosed.splits _
  let uL : L := ⟨u, subset_adjoin _ _ (by simp)⟩
  let vL : L := ⟨v, subset_adjoin _ _ (by simp)⟩
  have hext : ∀ φ ψ : L →ₐ[E] Ω, φ uL = ψ uL → φ vL = ψ vL → φ = ψ := by
    intro φ ψ h1 h2
    refine algHom_ext_of_eq_adjoin E (s := {u, v}) rfl ?_
    intro x hx
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  have hrel : ∀ (φ : L →ₐ[E] Ω) (P : MvPolynomial (Fin 2) E), MvPolynomial.aeval ![u, v] P = 0 →
      MvPolynomial.aeval ![φ uL, φ vL] P = 0 := by
    intro φ P hP
    have h1 : MvPolynomial.aeval ![uL, vL] P = 0 := by
      exact Subtype.ext ((algHom_aeval_pair L.val uL vL P).trans hP)
    rw [← algHom_aeval_pair, h1, map_zero]
  have : Finite (L →ₐ[E] Ω) := inferInstance
  let S : ((L →ₐ[E] Ω) × (L →ₐ[E] Ω)) ⊕ (L →ₐ[E] Ω) → Set k := fun i => match i with
    | Sum.inl q => {lam | q.1 ≠ q.2 ∧
        (q.1 uL - q.2 uL) + algebraMap k Ω lam * (q.1 vL - q.2 vL) = 0}
    | Sum.inr φ => {lam | φ ≠ L.val ∧ w ((φ uL - u) + algebraMap k Ω lam * (φ vL - v)) < ρ}
  have hS : ∀ i, (S i).Subsingleton := by
    rintro (q | φ) a ha b hb
    · have h0 : q.1 uL - q.2 uL ≠ 0 ∨ q.1 vL - q.2 vL ≠ 0 := by
        by_contra hc
        push Not at hc
        exact ha.1 (hext _ _ (sub_eq_zero.1 hc.1) (sub_eq_zero.1 hc.2))
      exact subsingleton_setOf_add_smul_eq_zero (k := k) _ _ h0 ha.2 hb.2
    · have h0 : ρ ≤ w (φ uL - u) ∨ ρ ≤ w (φ vL - v) := by
        by_contra hc
        push Not at hc
        obtain ⟨h1, h2⟩ := hyp _ _ (hrel φ) hc.1 hc.2
        exact ha.1 (hext _ _ h1 h2)
      exact subsingleton_setOf_valuation_add_smul_lt hw ρ _ _ h0 ha.2 hb.2
  obtain ⟨lam, hlam⟩ := exists_not_mem_of_subsingleton S hS
  let lE : E := algebraMap k E lam
  have hlE : algebraMap E Ω lE = algebraMap k Ω lam := (IsScalarTower.algebraMap_apply k E Ω lam).symm
  let c : L := uL + lE • vL
  have hφc : ∀ φ : L →ₐ[E] Ω, φ c = φ uL + algebraMap k Ω lam * φ vL := by
    intro φ
    show φ (uL + lE • vL) = _
    rw [map_add, map_smul, Algebra.smul_def, hlE]
  have hcΩ : (c : Ω) = u + algebraMap k Ω lam * v := hφc L.val
  have hinj : Function.Injective fun φ : L →ₐ[E] Ω => φ c := by
    intro φ ψ h
    by_contra hne
    apply hlam (Sum.inl (φ, ψ))
    refine ⟨hne, ?_⟩
    have h' : φ c = ψ c := h
    rw [hφc, hφc] at h'
    linear_combination h'
  have htop : adjoin E {c} = ⊤ := (Field.primitive_element_iff_algHom_eq_of_eval' E Ω hA c).2 hinj
  have hmem : ∀ x : L, (x : Ω) ∈ adjoin E {(c : Ω)} := by
    intro x
    have hle : adjoin E {c} ≤ (adjoin E {(c : Ω)}).comap L.val := by
      rw [adjoin_le_iff]
      rintro _ rfl
      exact subset_adjoin _ _ rfl
    have hx : x ∈ adjoin E {c} := by rw [htop]; trivial
    exact hle hx
  refine ⟨lam, minpoly E c, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hcΩ]
    exact (aeval_algHom_apply L.val c (minpoly E c)).trans (by simp)
  · rw [← hcΩ]
    have h1 : aeval c (derivative (minpoly E c)) ≠ 0 :=
      (Algebra.IsSeparable.isSeparable E c).aeval_derivative_ne_zero (minpoly.aeval _ _)
    intro h2
    apply h1
    apply L.val.injective
    rw [map_zero, ← h2]
    exact (aeval_algHom_apply L.val c _).symm
  · intro b hb hne
    have hroot : b ∈ (minpoly E c).rootSet Ω := by
      rw [mem_rootSet]
      exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral c), hb⟩
    rw [← (Algebra.IsAlgebraic.of_finite E L).range_eval_eq_rootSet_minpoly_of_splits Ω hA c] at hroot
    obtain ⟨φ, rfl⟩ := hroot
    have hφ : φ ≠ L.val := by
      rintro rfl
      exact hne hcΩ
    by_contra hc
    apply hlam (Sum.inr φ)
    refine ⟨hφ, ?_⟩
    rw [not_le] at hc
    convert hc using 2
    simp only [hφc]
    ring
  · rw [← hcΩ]; exact hmem uL
  · rw [← hcΩ]; exact hmem vL

theorem eval_map_eq_aeval {E : Type*} [Field E] [Algebra E Ω] (a : Fin 2 → Ω) (P : MvPolynomial (Fin 2) E) :
    MvPolynomial.eval a (MvPolynomial.map (algebraMap E Ω) P) = MvPolynomial.aeval a P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]

theorem exists_primitiveElement_far_of_finite {E : Type u} [Field E] [Algebra k E] [Algebra E Ω] [IsScalarTower k E Ω]
    [IsAlgClosed Ω] [Finite k] (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (u v : Ω) (ρ : ℝ≥0) (hρ : ρ ≤ 1)
    (hu : IsSeparable E u) (hv : IsSeparable E v) (hu1 : w u ≤ 1) (hv1 : w v ≤ 1)
    (G : MvPolynomial (Fin 2) E) (hGi : ∀ d, w (algebraMap E Ω (G.coeff d)) ≤ 1)
    (hG0 : MvPolynomial.aeval ![u, v] G = 0)
    (hGY : w (MvPolynomial.eval ![u, v]
      (MvPolynomial.pderiv 1 (MvPolynomial.map (algebraMap E Ω) G))) = 1)
    (hyp : ∀ u' v' : Ω, (∀ P : MvPolynomial (Fin 2) E, MvPolynomial.aeval ![u, v] P = 0 →
        MvPolynomial.aeval ![u', v'] P = 0) → w (u' - u) < ρ → w (v' - v) < ρ → u' = u ∧ v' = v) :
    ∃ (q : MvPolynomial (Fin 2) k) (m : E[X]), aeval (MvPolynomial.aeval ![u, v] q) m = 0 ∧
      aeval (MvPolynomial.aeval ![u, v] q) (derivative m) ≠ 0 ∧
      (∀ b : Ω, aeval b m = 0 → b ≠ MvPolynomial.aeval ![u, v] q →
        ρ ≤ w (b - MvPolynomial.aeval ![u, v] q)) ∧
      u ∈ adjoin E {MvPolynomial.aeval ![u, v] q} ∧ v ∈ adjoin E {MvPolynomial.aeval ![u, v] q} := by
  classical
  let L : IntermediateField E Ω := adjoin E {u, v}
  have : FiniteDimensional E L := finiteDimensional_adjoin (by
    intro x hx
    rcases hx with rfl | rfl
    · exact hu.isIntegral
    · exact hv.isIntegral)
  have : Algebra.IsSeparable E L := isSeparable_adjoin_pair_of_isSeparable E Ω hu hv
  have hA : ∀ x : L, ((minpoly E x).map (algebraMap E Ω)).Splits := fun x => IsAlgClosed.splits _
  let uL : L := ⟨u, subset_adjoin _ _ (by simp)⟩
  let vL : L := ⟨v, subset_adjoin _ _ (by simp)⟩
  have hext : ∀ φ ψ : L →ₐ[E] Ω, φ uL = ψ uL → φ vL = ψ vL → φ = ψ := by
    intro φ ψ h1 h2
    refine algHom_ext_of_eq_adjoin E (s := {u, v}) rfl ?_
    intro x hx
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  have hrel : ∀ (φ : L →ₐ[E] Ω) (P : MvPolynomial (Fin 2) E), MvPolynomial.aeval ![u, v] P = 0 →
      MvPolynomial.aeval ![φ uL, φ vL] P = 0 := by
    intro φ P hP
    have h1 : MvPolynomial.aeval ![uL, vL] P = 0 := by
      exact Subtype.ext ((algHom_aeval_pair L.val uL vL P).trans hP)
    rw [← algHom_aeval_pair, h1, map_zero]
  have : Fintype (L →ₐ[E] Ω) := Fintype.ofFinite _
  let pt : (L →ₐ[E] Ω) → Fin 2 → Ω := fun φ => ![φ uL, φ vL]
  have hpt : ∀ φ, pt φ = ![u, v] → φ = L.val := by
    intro φ h
    have h0 : φ uL = u := by simpa [pt] using congr_fun h 0
    have h1 : φ vL = v := by simpa [pt] using congr_fun h 1
    exact hext _ _ h0 h1
  have hsep : ∀ φ : L →ₐ[E] Ω, φ ≠ L.val → 0 < max (w (φ uL - u)) (w (φ vL - v)) := by
    intro φ hφ
    have h : φ uL - u ≠ 0 ∨ φ vL - v ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hφ (hext _ _ (sub_eq_zero.1 hc.1) (sub_eq_zero.1 hc.2))
    rcases h with h | h
    · exact lt_max_of_lt_left (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 h))
    · exact lt_max_of_lt_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 h))
  obtain ⟨ρ', hρ'0, hρ'1, hρρ', hρ'far⟩ : ∃ ρ' : ℝ≥0, 0 < ρ' ∧ ρ' ≤ 1 ∧ ρ ≤ ρ' ∧
      ∀ φ : L →ₐ[E] Ω, φ ≠ L.val → ρ' ≤ w (φ uL - u) ∨ ρ' ≤ w (φ vL - v) := by
    by_cases hρ0 : ρ = 0
    · let f : (L →ₐ[E] Ω) → ℝ≥0 := fun φ => min 1 (max (w (φ uL - u)) (w (φ vL - v)))
      have hf1 : ∀ s : Finset (L →ₐ[E] Ω), ∏ φ ∈ s, f φ ≤ 1 :=
        fun s => Finset.prod_le_one' fun φ _ => min_le_left _ _
      refine ⟨∏ φ ∈ Finset.univ.erase L.val, f φ, ?_, hf1 _, by simp [hρ0], ?_⟩
      · exact Finset.prod_pos fun φ hφ => lt_min one_pos (hsep φ (Finset.ne_of_mem_erase hφ))
      · intro φ hφ
        rw [← le_max_iff]
        have hmem : φ ∈ Finset.univ.erase L.val := Finset.mem_erase.2 ⟨hφ, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ f hmem]
        calc f φ * ∏ x ∈ (Finset.univ.erase L.val).erase φ, f x ≤ f φ * 1 :=
              mul_le_mul' le_rfl (hf1 _)
          _ = f φ := mul_one _
          _ ≤ _ := min_le_right _ _
    · refine ⟨ρ, pos_iff_ne_zero.2 hρ0, hρ, le_rfl, fun φ hφ => ?_⟩
      by_contra hc
      push Not at hc
      obtain ⟨h1, h2⟩ := hyp _ _ (hrel φ) hc.1 hc.2
      exact hφ (hext _ _ h1 h2)
  have hG'i : Desingularization.SemistableReduction.OneParameterFlows.JetSeparation.HasIntegralCoeffs w (MvPolynomial.map (algebraMap E Ω) G) := by
    intro d
    rw [MvPolynomial.coeff_map]
    exact hGi d
  have hGφ : ∀ φ : L →ₐ[E] Ω,
      MvPolynomial.eval (pt φ) (MvPolynomial.map (algebraMap E Ω) G) = 0 := by
    intro φ
    rw [eval_map_eq_aeval]
    exact hrel φ G hG0
  have hP₀ : ∀ i, w ((![u, v] : Fin 2 → Ω) i) ≤ 1 := by
    intro i
    fin_cases i
    · simpa using hu1
    · simpa using hv1
  let S : Finset (Fin 2 → Ω) := Finset.univ.image pt
  have hSm : ∀ Q ∈ S, ∃ φ, pt φ = Q := fun Q hQ => by simpa [S] using hQ
  obtain ⟨q, hq⟩ := Desingularization.SemistableReduction.OneParameterFlows.JetSeparation.exists_mvPolynomial_separating_points w hw ![u, v] S ρ' hρ'1 hP₀ (by
      intro Q hQ hne
      obtain ⟨φ, rfl⟩ := hSm Q hQ
      have hφ : φ ≠ L.val := by
        rintro rfl
        exact hne rfl
      simpa [pt] using hρ'far φ hφ)
    (by
      intro Q hQ h0 h1
      obtain ⟨φ, rfl⟩ := hSm Q hQ
      exact Desingularization.SemistableReduction.OneParameterFlows.JetSeparation.valuation_sub_snd_le_fst_of_branch w hG'i hP₀ (by rw [eval_map_eq_aeval]; exact hG0) (hGφ φ) hGY h0 h1)
  let cL : L := MvPolynomial.aeval ![uL, vL] (MvPolynomial.map (algebraMap k E) q)
  have hφc : ∀ φ : L →ₐ[E] Ω, φ cL = MvPolynomial.aeval (pt φ) q := by
    intro φ
    show φ (MvPolynomial.aeval ![uL, vL] (MvPolynomial.map (algebraMap k E) q)) = _
    rw [algHom_aeval_pair, MvPolynomial.aeval_map_algebraMap]
  have hcΩ : (cL : Ω) = MvPolynomial.aeval ![u, v] q := hφc L.val
  have hne : ∀ φ : L →ₐ[E] Ω, φ ≠ L.val → ρ' ≤ w (φ cL - cL) := by
    intro φ hφ
    rw [hφc, hcΩ]
    exact hq _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (fun h => hφ (hpt φ h))
  have htop : adjoin E {cL} = ⊤ := by
    refine (Field.primitive_element_iff_algHom_eq_of_eval E Ω hA cL L.val).2 fun ψ h => ?_
    by_contra hψ
    have h1 := hne ψ (Ne.symm hψ)
    have h' : ψ cL = cL := h.symm
    rw [h', sub_self, map_zero] at h1
    exact absurd h1 (not_le.2 hρ'0)
  have hmem : ∀ x : L, (x : Ω) ∈ adjoin E {(cL : Ω)} := by
    intro x
    have hle : adjoin E {cL} ≤ (adjoin E {(cL : Ω)}).comap L.val := by
      rw [adjoin_le_iff]
      rintro _ rfl
      exact subset_adjoin _ _ rfl
    have hx : x ∈ adjoin E {cL} := by rw [htop]; trivial
    exact hle hx
  refine ⟨q, minpoly E cL, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hcΩ]
    exact (aeval_algHom_apply L.val cL (minpoly E cL)).trans (by simp)
  · rw [← hcΩ]
    have h1 : aeval cL (derivative (minpoly E cL)) ≠ 0 :=
      (Algebra.IsSeparable.isSeparable E cL).aeval_derivative_ne_zero (minpoly.aeval _ _)
    intro h2
    apply h1
    apply L.val.injective
    rw [map_zero, ← h2]
    exact (aeval_algHom_apply L.val cL _).symm
  · intro b hb hne'
    have hroot : b ∈ (minpoly E cL).rootSet Ω := by
      rw [mem_rootSet]
      exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral cL), hb⟩
    rw [← (Algebra.IsAlgebraic.of_finite E L).range_eval_eq_rootSet_minpoly_of_splits Ω hA cL] at hroot
    obtain ⟨φ, rfl⟩ := hroot
    have hφ : φ ≠ L.val := by
      rintro rfl
      exact hne' hcΩ
    have h1 := hne φ hφ
    rw [hcΩ] at h1
    exact hρρ'.trans h1
  · rw [← hcΩ]; exact hmem uL
  · rw [← hcΩ]; exact hmem vL

theorem mem_sup_adjoin_of_mem_adjoin (F : IntermediateField k Ω) (c x : Ω) (h : x ∈ adjoin F {c}) :
    x ∈ F ⊔ k⟮c⟯ := by
  have hF : F ≤ F ⊔ k⟮c⟯ := le_sup_left
  have hle : adjoin F {c} ≤ extendScalars hF := by
    rw [adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    exact (le_sup_right : k⟮c⟯ ≤ F ⊔ k⟮c⟯) (mem_adjoin_simple_self k c)
  exact hle h

theorem intermediateField_eval_map_eq_aeval (F : IntermediateField k Ω) (a b : Ω) (P' : MvPolynomial (Fin 2) F) :
    MvPolynomial.eval ![a, b] (MvPolynomial.map (algebraMap F Ω) P') =
      MvPolynomial.aeval ![a, b] P' := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]

theorem exists_map_eq_of_coeff_mem (F : IntermediateField k Ω) (P : MvPolynomial (Fin 2) Ω)
    (hP : ∀ d, P.coeff d ∈ F) :
    ∃ P' : MvPolynomial (Fin 2) F, MvPolynomial.map (algebraMap F Ω) P' = P := by
  have h : P ∈ Set.range (MvPolynomial.map (σ := Fin 2) (algebraMap F Ω)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    exact ⟨⟨_, hP d⟩, rfl⟩
  exact h

end FarPrimitiveElement

open Desingularization.SemistableReduction.GoodCharts.FarPrimitiveElement in
theorem existsFarPrimitiveElement_of_isTrivialOnBase {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    {w : Valuation Ω ℝ≥0} [IsAlgClosed Ω] (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) :
    ExistsFarPrimitiveElement k Ω w := by
  intro F u v ρ G hu hv hu1 hv1 hρ hG hG0 hGY hyp
  have hyp' : ∀ u' v' : Ω, (∀ P : MvPolynomial (Fin 2) F, MvPolynomial.aeval ![u, v] P = 0 →
      MvPolynomial.aeval ![u', v'] P = 0) → w (u' - u) < ρ → w (v' - v) < ρ →
      u' = u ∧ v' = v := by
    intro u' v' hrel h1 h2
    refine hyp u' v' (fun P hP hz => ?_) h1 h2
    obtain ⟨P', rfl⟩ := exists_map_eq_of_coeff_mem F P hP
    rw [intermediateField_eval_map_eq_aeval] at hz ⊢
    exact hrel P' hz
  obtain ⟨q, m, h0, h1, h2, h3, h4⟩ : ∃ (q : MvPolynomial (Fin 2) k) (m : F[X]),
      aeval (MvPolynomial.aeval ![u, v] q) m = 0 ∧
      aeval (MvPolynomial.aeval ![u, v] q) (derivative m) ≠ 0 ∧
      (∀ b : Ω, aeval b m = 0 → b ≠ MvPolynomial.aeval ![u, v] q →
        ρ ≤ w (b - MvPolynomial.aeval ![u, v] q)) ∧
      u ∈ adjoin F {MvPolynomial.aeval ![u, v] q} ∧
      v ∈ adjoin F {MvPolynomial.aeval ![u, v] q} := by
    rcases finite_or_infinite k with hk | hk
    · obtain ⟨G', rfl⟩ := exists_map_eq_of_coeff_mem F G (fun d => (hG d).1)
      refine exists_primitiveElement_far_of_finite (E := F) hw u v ρ hρ hu hv hu1 hv1 G' (fun d => ?_) ?_ hGY hyp'
      · have := (hG d).2
        rwa [MvPolynomial.coeff_map] at this
      · rw [← intermediateField_eval_map_eq_aeval]
        exact hG0
    · obtain ⟨lam, m, h0, h1, h2, h3, h4⟩ := exists_linear_primitiveElement_far_of_infinite (E := F) hw u v ρ hu hv hyp'
      have hq : MvPolynomial.aeval ![u, v]
          (MvPolynomial.X 0 + MvPolynomial.C lam * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) =
          u + algebraMap k Ω lam * v := by
        simp
      refine ⟨MvPolynomial.X 0 + MvPolynomial.C lam * MvPolynomial.X 1, m, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hq]
      exacts [h0, h1, h2, h3, h4]
  have hev : ∀ (g : F[X]) (b : Ω), (g.map (algebraMap F Ω)).eval b = aeval b g :=
    fun g b => eval_map_algebraMap g b
  refine ⟨q, m.map (algebraMap F Ω), fun i => ?_, ?_, mem_sup_adjoin_of_mem_adjoin F _ _ h3, mem_sup_adjoin_of_mem_adjoin F _ _ h4⟩
  · rw [coeff_map]
    exact (m.coeff i).2
  · refine isIsolatedSimpleRoot_of_roots w _ _ ρ (by rw [hev]; exact h0) (by rw [derivative_map, hev]; exact h1) ?_
    intro b hb hne
    refine h2 b ?_ hne
    rw [← hev]
    exact isRoot_of_mem_roots hb

end Desingularization.SemistableReduction.GoodCharts
