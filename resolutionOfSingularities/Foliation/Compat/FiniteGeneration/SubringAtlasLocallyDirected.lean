import Foliation.Compat.FiniteGeneration.SubringAtlas
open AlgebraicGeometry CategoryTheory Limits
universe u
namespace Foliation.Compat.FiniteGeneration
variable {K : Type u} [Field K]
section
def localizationSubring (A : Subring K) (P : Ideal A) [hP : P.IsPrime] : Subring K where
  carrier := {x | ∃ t : A, t ∉ P ∧ (t : K) * x ∈ A}
  mul_mem' := by
    rintro x y ⟨t, ht, hx⟩ ⟨s, hs, hy⟩
    refine ⟨t * s, fun h => (hP.mem_or_mem h).elim ht hs, ?_⟩
    have := A.mul_mem hx hy
    convert this using 1
    push_cast; ring
  one_mem' := ⟨1, hP.one_notMem, by simp⟩
  add_mem' := by
    rintro x y ⟨t, ht, hx⟩ ⟨s, hs, hy⟩
    refine ⟨t * s, fun h => (hP.mem_or_mem h).elim ht hs, ?_⟩
    have := A.add_mem (A.mul_mem s.2 hx) (A.mul_mem t.2 hy)
    convert this using 1
    push_cast; ring
  zero_mem' := ⟨1, hP.one_notMem, by simp⟩
  neg_mem' := by
    rintro x ⟨t, ht, hx⟩
    exact ⟨t, ht, by simpa using A.neg_mem hx⟩
lemma le_localizationSubring {A C : Subring K} (h : IsAwayLocalizationCover A C) (p : Ideal C) [hp : p.IsPrime] (P : Ideal A) [P.IsPrime]
    (hP : P = p.comap (Subring.inclusion h.1)) : C ≤ localizationSubring A P := by
  obtain ⟨m, g, cc, hg, hc, hsum, hpow⟩ := h.2
  have hex : ∃ l, (⟨g l, h.1 (hg l)⟩ : C) ∉ p := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    apply hp.ne_top
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : C) = ∑ l, (⟨cc l, hc l⟩ : C) * ⟨g l, h.1 (hg l)⟩ := by
      ext
      simp [hsum]
    rw [h1]
    exact Ideal.sum_mem _ (fun l _ => Ideal.mul_mem_left _ _ (hcon l))
  obtain ⟨l, hl⟩ := hex
  intro y hy
  obtain ⟨n, hn⟩ := hpow y hy l
  refine ⟨⟨g l, hg l⟩ ^ n, ?_, by simpa using hn⟩
  intro hmem
  apply hl
  subst hP
  rw [Ideal.mem_comap, map_pow] at hmem
  exact hp.mem_of_pow_mem n hmem
def primeExtension (A U : Subring K) (P : Ideal A) [hP : P.IsPrime] (hU : U ≤ localizationSubring A P) : Ideal U where
  carrier := {y | ∃ t : A, t ∉ P ∧ ∃ a : A, a ∈ P ∧ (t : K) * y = a}
  add_mem' := by
    rintro x y ⟨t, ht, a, ha, hx⟩ ⟨s, hs, b, hb, hy⟩
    refine ⟨t * s, fun h => (hP.mem_or_mem h).elim ht hs, s * a + t * b,
      P.add_mem (P.mul_mem_left _ ha) (P.mul_mem_left _ hb), ?_⟩
    push_cast
    rw [← hx, ← hy]; ring
  zero_mem' := ⟨1, hP.one_notMem, 0, P.zero_mem, by simp⟩
  smul_mem' := by
    rintro r y ⟨t, ht, a, ha, hy⟩
    obtain ⟨s, hs, hr⟩ := hU r.2
    refine ⟨s * t, fun h => (hP.mem_or_mem h).elim hs ht, ⟨_, hr⟩ * a, P.mul_mem_left _ ha, ?_⟩
    simp only [smul_eq_mul, MulMemClass.coe_mul]
    rw [← hy]; ring
instance primeExtension_isPrime (A U : Subring K) (P : Ideal A) [hP : P.IsPrime] (hU : U ≤ localizationSubring A P) :
    (primeExtension A U P hU).IsPrime where
  ne_top' := by
    intro htop
    have h1 : (1 : U) ∈ primeExtension A U P hU := htop ▸ Submodule.mem_top
    obtain ⟨t, ht, a, ha, h1⟩ := h1
    apply ht
    convert ha
    ext
    simpa using h1
  mem_or_mem' := by
    rintro x y ⟨t, ht, a, ha, hxy⟩
    obtain ⟨s1, hs1, hx⟩ := hU x.2
    obtain ⟨s2, hs2, hy⟩ := hU y.2
    have hm : (⟨_, hx⟩ : A) * ⟨_, hy⟩ * t ∈ P := by
      have he : (⟨_, hx⟩ : A) * ⟨_, hy⟩ * t = s1 * s2 * a := by
        ext
        simp only [MulMemClass.coe_mul] at hxy ⊢
        rw [← hxy]; ring
      rw [he]; exact P.mul_mem_left _ ha
    rcases hP.mem_or_mem hm with h | h
    · rcases hP.mem_or_mem h with h | h
      · exact Or.inl ⟨s1, hs1, _, h, rfl⟩
      · exact Or.inr ⟨s2, hs2, _, h, rfl⟩
    · exact absurd h ht
lemma comap_primeExtension {A C U : Subring K} (hAC : A ≤ C) (hCU : C ≤ U) (p : Ideal C) [hp : p.IsPrime]
    (P : Ideal A) [P.IsPrime] (hP : P = p.comap (Subring.inclusion hAC)) (hU : U ≤ localizationSubring A P) :
    (primeExtension A U P hU).comap (Subring.inclusion hCU) = p := by
  subst hP
  ext y
  rw [Ideal.mem_comap]
  constructor
  · rintro ⟨t, ht, a, ha, hta⟩
    rw [Ideal.mem_comap] at ha ht
    have h1 : Subring.inclusion hAC t * y = Subring.inclusion hAC a := by
      ext
      simpa using hta
    have h2 : Subring.inclusion hAC t * y ∈ p := h1 ▸ ha
    exact (hp.mem_or_mem h2).resolve_left ht
  · intro hy
    obtain ⟨t, ht, hty⟩ := hU (Subring.inclusion hCU y).2
    refine ⟨t, ht, ⟨_, hty⟩, ?_, rfl⟩
    rw [Ideal.mem_comap]
    have h1 : Subring.inclusion hAC ⟨_, hty⟩ = Subring.inclusion hAC t * y := by
      ext
      simp
    rw [h1]
    exact p.mul_mem_left _ hy
end
open FiniteGeneration in
lemma SubringAtlas.exists_prime_union_lift {r : ℕ} (c : SubringAtlas K r) {S T R : NonemptyFinSubset r} (hS : S ≤ R) (hT : T ≤ R)
    (pS : PrimeSpectrum (c.subring S)) (pT : PrimeSpectrum (c.subring T))
    (h : PrimeSpectrum.comap (Subring.inclusion (c.subring_le_of_le hS)) pS =
      PrimeSpectrum.comap (Subring.inclusion (c.subring_le_of_le hT)) pT) :
    ∃ q : PrimeSpectrum (c.subring (S.union T)),
      PrimeSpectrum.comap (Subring.inclusion (c.subring_le_of_le (show S.union T ≤ S from Finset.subset_union_left)))
        q = pS ∧
      PrimeSpectrum.comap (Subring.inclusion (c.subring_le_of_le (show S.union T ≤ T from Finset.subset_union_right)))
        q = pT := by
  let P : Ideal (c.subring R) := pS.asIdeal.comap (Subring.inclusion (c.subring_le_of_le hS))
  have hPS : P = pS.asIdeal.comap (Subring.inclusion (c.subring_le_of_le hS)) := rfl
  have hPT : P = pT.asIdeal.comap (Subring.inclusion (c.subring_le_of_le hT)) := by
    have := congrArg PrimeSpectrum.asIdeal h
    simpa using this
  have : P.IsPrime := Ideal.comap_isPrime _ _
  have hS' : c.subring S ≤ localizationSubring (c.subring R) P := le_localizationSubring (c.isAwayLocalizationCover S R hS) pS.asIdeal P hPS
  have hT' : c.subring T ≤ localizationSubring (c.subring R) P := le_localizationSubring (c.isAwayLocalizationCover T R hT) pT.asIdeal P hPT
  have hU : c.subring (S.union T) ≤ localizationSubring (c.subring R) P := by
    rw [c.subring_union S T]
    exact sup_le hS' hT'
  refine ⟨⟨primeExtension (c.subring R) (c.subring (S.union T)) P hU, inferInstance⟩, ?_, ?_⟩
  · ext1
    simpa using comap_primeExtension (c.subring_le_of_le hS) (c.subring_le_of_le (show S.union T ≤ S from Finset.subset_union_left))
      pS.asIdeal P hPS hU
  · ext1
    simpa using comap_primeExtension (c.subring_le_of_le hT) (c.subring_le_of_le (show S.union T ≤ T from Finset.subset_union_right))
      pT.asIdeal P hPT hU
theorem specDiagramLocallyDirected : SpecDiagramLocallyDirected.{u} := by
  intro K _ r c
  constructor
  intro i j k fi fj xi xj hx
  have key : ∀ {a b : NonemptyFinSubset r} (f : a ⟶ b) (x : (c.specDiagram ⋙ Scheme.forget).obj a),
      (ConcreteCategory.hom ((c.specDiagram ⋙ Scheme.forget).map f)) x =
        PrimeSpectrum.comap (Subring.inclusion (c.subring_le_of_le f.le)) x := by
    intro a b f x
    rfl
  rw [key, key] at hx
  obtain ⟨q, hqS, hqT⟩ := c.exists_prime_union_lift fi.le fj.le xi xj hx
  have hi : i.union j ≤ i := fun x hx => Finset.mem_union_left _ hx
  have hj : i.union j ≤ j := fun x hx => Finset.mem_union_right _ hx
  exact ⟨i.union j, homOfLE hi, homOfLE hj, q, (key _ q).trans hqS, (key _ q).trans hqT⟩
end Foliation.Compat.FiniteGeneration
