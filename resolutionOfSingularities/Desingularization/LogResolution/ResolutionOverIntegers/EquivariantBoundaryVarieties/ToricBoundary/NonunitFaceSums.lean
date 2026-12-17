import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SaturationModUnitFace
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialIdealModUnitFace
universe u

section
variable {k : Type u} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {p : k} {S : Type u} [CommRing S]
  [Algebra (AddMonoidAlgebra k Q) S] {z : Ideal S} [hz : z.IsPrime] {FF : S}

def nonunitFaceSumSet (k : Type u) [CommRing k] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (S : Type u) [CommRing S]
    [Algebra (AddMonoidAlgebra k Q) S] (z : Ideal S) : ℕ → Set (Fin r → ℤ)
  | 0 => (Q : Set (Fin r → ℤ))
  | N + 1 => {a | ∃ b ∈ nonUnitExponents k Q S z, ∃ c ∈ nonunitFaceSumSet k Q S z N, a = b + c}

theorem isMonoidIdeal_nonunitFaceSumSet (N : ℕ) : IsMonoidIdeal Q (nonunitFaceSumSet k Q S z N) := by
  induction N with
  | zero => exact ⟨subset_refl _, fun a ha b hb => Q.add_mem ha hb⟩
  | succ N ih =>
    refine ⟨?_, ?_⟩
    · rintro a ⟨b, hb, c, hc, rfl⟩
      exact Q.add_mem hb.1 (ih.1 hc)
    · rintro a ⟨b', hb', c, hc, rfl⟩ b hb
      exact ⟨b', hb', c + b, ih.2 c hc b hb, by abel⟩

theorem monomial_mem_maximalIdeal_pow_of_mem (N : ℕ) : ∀ q : Q, (q : Fin r → ℤ) ∈ nonunitFaceSumSet k Q S z N →
    monomial k Q (LocalizationAt z) q ∈ (IsLocalRing.maximalIdeal (LocalizationAt z)) ^ N := by
  induction N with
  | zero => intro q _; simp
  | succ N ih =>
    rintro q ⟨b, hb, c, hc, hq⟩
    have hcQ : c ∈ Q := (isMonoidIdeal_nonunitFaceSumSet N).1 hc
    have e : q = ⟨b, hb.1⟩ + ⟨c, hcQ⟩ := Subtype.ext hq
    rw [e, ← monomial_mul, pow_succ']
    exact Ideal.mul_mem_mul (monomial_mem_maximalIdeal_of_mem_nonUnitExponents _ hb) (ih _ hc)

theorem monomialIdeal_nonunitFaceSumSet_le_maximalIdeal_pow (N : ℕ) : monomialIdeal k Q (LocalizationAt z) (nonunitFaceSumSet k Q S z N) ≤ (IsLocalRing.maximalIdeal (LocalizationAt z)) ^ N := by
  refine Ideal.span_le.mpr ?_
  rintro t ⟨q, hq, rfl⟩
  exact monomial_mem_maximalIdeal_pow_of_mem N q hq

def boundedGeneratorSums (T : Finset (Fin r → ℤ)) : ℕ → Finset (Fin r → ℤ)
  | 0 => ∅
  | N + 1 => insert 0 (boundedGeneratorSums T N ∪ (boundedGeneratorSums T N ×ˢ T).image (fun x => x.1 + x.2))

theorem mem_of_mem_boundedGeneratorSums (T : Finset (Fin r → ℤ)) (hT : AddSubmonoid.closure (T : Set (Fin r → ℤ)) = Q) (N : ℕ) :
    ∀ x ∈ boundedGeneratorSums T N, x ∈ Q := by
  induction N with
  | zero => intro x hx; simp [boundedGeneratorSums] at hx
  | succ N ih =>
    intro x hx
    simp only [boundedGeneratorSums, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_product] at hx
    rcases hx with rfl | hx | ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩
    · exact Q.zero_mem
    · exact ih x hx
    · refine Q.add_mem (ih a ha) ?_
      rw [← hT]
      exact AddSubmonoid.subset_closure ht

theorem mem_nonunitFaceSumSet_or_exists_add_unitFace (T : Finset (Fin r → ℤ)) (hT : AddSubmonoid.closure (T : Set (Fin r → ℤ)) = Q) (a : Fin r → ℤ)
    (ha : a ∈ Q) : ∀ N, a ∈ nonunitFaceSumSet k Q S z N ∨ ∃ x ∈ boundedGeneratorSums T N, ∃ f ∈ unitFace k Q S z, a = x + f := by
  classical
  rw [← hT] at ha
  induction ha using AddSubmonoid.closure_induction_left with
  | zero =>
    intro N
    cases N with
    | zero => exact Or.inl Q.zero_mem
    | succ N => exact Or.inr ⟨0, by simp [boundedGeneratorSums], 0, zero_mem_unitFace, by simp⟩
  | add_left t ht y hy ih =>
    intro N
    have htQ : t ∈ Q := by rw [← hT]; exact AddSubmonoid.subset_closure ht
    have hyQ : y ∈ Q := by rw [← hT]; exact hy
    cases N with
    | zero => exact Or.inl (Q.add_mem htQ hyQ)
    | succ N =>
      by_cases htF : t ∈ unitFace k Q S z
      · rcases ih (N + 1) with h | ⟨x, hx, f, hf, rfl⟩
        · left
          rw [add_comm t y]
          exact (isMonoidIdeal_nonunitFaceSumSet (N + 1)).2 y h t htQ
        · right
          exact ⟨x, hx, f + t, add_mem_unitFace hf htF, by abel⟩
      · rcases ih N with h | ⟨x, hx, f, hf, rfl⟩
        · exact Or.inl ⟨t, ⟨htQ, htF⟩, y, h, rfl⟩
        · right
          refine ⟨x + t, ?_, f, hf, by abel⟩
          simp only [boundedGeneratorSums, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_product]
          exact Or.inr (Or.inr ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩)

theorem mem_monomialIdeal_of_mul_mem (H : FlatToricBoundaryHypotheses k Q p S z FF) (E : Set (Fin r → ℤ)) (hE : IsMonoidIdeal Q E) (x : LocalizationAt z)
    (h : algebraMap S (LocalizationAt z) FF * x ∈ monomialIdeal k Q (LocalizationAt z) E) : x ∈ monomialIdeal k Q (LocalizationAt z) E := by
  classical
  obtain ⟨T, hT, -⟩ := H.toric.1.exists_minimal_closure_eq
  have hN : ∀ N, x ∈ monomialIdeal k Q (LocalizationAt z) E ⊔ (IsLocalRing.maximalIdeal (LocalizationAt z)) ^ N := by
    intro N
    have hcov : ∀ a ∈ Q, a ∉ E ∪ nonunitFaceSumSet k Q S z N → ∃ y ∈ boundedGeneratorSums T N, y ∈ Q ∧
        ∃ f1 ∈ unitFace k Q S z, ∃ f2 ∈ unitFace k Q S z, a + f1 = y + f2 := by
      intro a ha haE
      rcases mem_nonunitFaceSumSet_or_exists_add_unitFace (k := k) (S := S) (z := z) T hT a ha N with h' | ⟨y, hy, f, hf, rfl⟩
      · exact absurd (Or.inr h') haE
      · exact ⟨y, hy, mem_of_mem_boundedGeneratorSums T hT N y hy, 0, zero_mem_unitFace, f, hf, by simp⟩
    have := mem_monomialIdeal_of_mul_mem_of_finite_classes H _ (boundedGeneratorSums T N) rfl (E ∪ nonunitFaceSumSet k Q S z N) (isMonoidIdeal_union Q hE (isMonoidIdeal_nonunitFaceSumSet N)) hcov x
      (monomialIdeal_mono k Q Set.subset_union_left h)
    rw [monomialIdeal_union] at this
    exact sup_le_sup_left (monomialIdeal_nonunitFaceSumSet_le_maximalIdeal_pow N) _ this
  have : IsNoetherianRing (LocalizationAt z) := IsLocalization.isNoetherianRing z.primeCompl _ H.noeth
  set J := monomialIdeal k Q (LocalizationAt z) E
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := LocalizationAt z ⧸ J)
    (IsLocalRing.maximalIdeal (LocalizationAt z)) (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have hx : Ideal.Quotient.mk J x ∈ (⨅ i : ℕ, (IsLocalRing.maximalIdeal (LocalizationAt z)) ^ i • ⊤ :
      Submodule (LocalizationAt z) (LocalizationAt z ⧸ J)) := by
    refine Submodule.mem_iInf _ |>.mpr (fun N => ?_)
    obtain ⟨j, hj, m, hm, hjm⟩ := Submodule.mem_sup.mp (hN N)
    have e : Ideal.Quotient.mk J x = m • (1 : LocalizationAt z ⧸ J) := by
      rw [← hjm, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hj, zero_add, Algebra.smul_def, mul_one]
      rfl
    rw [e]
    exact Submodule.smul_mem_smul hm Submodule.mem_top
  rw [hK, Submodule.mem_bot] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp hx

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialIdealModUnitFace
