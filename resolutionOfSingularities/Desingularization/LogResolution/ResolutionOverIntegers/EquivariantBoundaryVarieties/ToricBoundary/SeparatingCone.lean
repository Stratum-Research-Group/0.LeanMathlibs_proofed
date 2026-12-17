import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FlatToricBoundary
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceSaturation

variable {r : ℕ}

structure IsFaceOfSaturated (Q : AddSubmonoid (Fin r → ℤ)) (F : Set (Fin r → ℤ)) : Prop where
  zero : (0 : Fin r → ℤ) ∈ F
  sub : ∀ a ∈ F, a ∈ Q
  add : ∀ a ∈ F, ∀ b ∈ F, a + b ∈ F
  face : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F → a ∈ F
  sat : ∀ a : Fin r → ℤ, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q

def faceGroup (F : Set (Fin r → ℤ)) : Set (Fin r → ℤ) := {x | ∃ f1 ∈ F, ∃ f2 ∈ F, x + f2 = f1}

structure IsSeparatingCone (Q : AddSubmonoid (Fin r → ℤ)) (F : Set (Fin r → ℤ)) (C : Set (Fin r → ℤ)) : Prop where
  zero : (0 : Fin r → ℤ) ∈ C
  add : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C
  hQ : ∀ q ∈ Q, q ∈ C
  hF : ∀ f ∈ F, -f ∈ C
  anti : ∀ x ∈ C, -x ∈ C → x ∈ faceGroup F
  iso : ∀ x : Fin r → ℤ, ∀ n : ℕ, 0 < n → n • x ∈ C → x ∈ C

def monoidSubFace (Q : AddSubmonoid (Fin r → ℤ)) (F : Set (Fin r → ℤ)) : Set (Fin r → ℤ) := {y | ∃ f ∈ F, y + f ∈ Q}

def extendCone (C : Set (Fin r → ℤ)) (x : Fin r → ℤ) : Set (Fin r → ℤ) :=
  {y | ∃ n : ℕ, 0 < n ∧ ∃ a : ℕ, n • y - a • x ∈ C}

variable {Q : AddSubmonoid (Fin r → ℤ)} {F : Set (Fin r → ℤ)}

theorem IsSeparatingCone.nsmul_mem {C : Set (Fin r → ℤ)} (hC : IsSeparatingCone Q F C) {x : Fin r → ℤ} (hx : x ∈ C) :
    ∀ n : ℕ, n • x ∈ C := by
  intro n
  induction n with
  | zero => simpa using hC.zero
  | succ n ih => rw [succ_nsmul]; exact hC.add _ ih _ hx

theorem isSeparatingCone_monoidSubFace (hF : IsFaceOfSaturated Q F) : IsSeparatingCone Q F (monoidSubFace Q F) where
  zero := ⟨0, hF.zero, by simpa using Q.zero_mem⟩
  add := by
    rintro x ⟨f, hf, hx⟩ y ⟨g, hg, hy⟩
    refine ⟨f + g, hF.add _ hf _ hg, ?_⟩
    have := Q.add_mem hx hy
    convert this using 1; abel
  hQ := fun q hq => ⟨0, hF.zero, by simpa using hq⟩
  hF := fun f hf => ⟨f, hf, by simpa using Q.zero_mem⟩
  anti := by
    rintro x ⟨f1, hf1, h1⟩ ⟨f2, hf2, h2⟩
    have hs : (x + f1) + (-x + f2) ∈ F := by
      have : (x + f1) + (-x + f2) = f1 + f2 := by abel
      rw [this]; exact hF.add _ hf1 _ hf2
    exact ⟨x + f1, hF.face _ h1 _ h2 hs, f1, hf1, rfl⟩
  iso := by
    rintro x n hn ⟨f, hf, h⟩
    refine ⟨f, hf, hF.sat _ n hn ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h2 : m • f ∈ Q := Q.nsmul_mem (hF.sub _ hf) _
    have := Q.add_mem h h2
    convert this using 1
    simp only [smul_add, add_nsmul, one_nsmul]; abel

theorem isSeparatingCone_extendCone {C : Set (Fin r → ℤ)} (hC : IsSeparatingCone Q F C) {x : Fin r → ℤ} (hx : -x ∉ C) :
    IsSeparatingCone Q F (extendCone C x) where
  zero := ⟨1, one_pos, 0, by simpa using hC.zero⟩
  add := by
    rintro y ⟨n, hn, a, ha⟩ w ⟨m, hm, b, hb⟩
    refine ⟨n * m, Nat.mul_pos hn hm, m * a + n * b, ?_⟩
    have := hC.add _ (hC.nsmul_mem ha m) _ (hC.nsmul_mem hb n)
    convert this using 1
    simp only [smul_sub, smul_add, add_smul, mul_smul]
    rw [smul_comm m n y]; abel
  hQ := fun q hq => ⟨1, one_pos, 0, by simpa using hC.hQ q hq⟩
  hF := fun f hf => ⟨1, one_pos, 0, by simpa using hC.hF f hf⟩
  anti := by
    rintro y ⟨n, hn, a, ha⟩ ⟨m, hm, b, hb⟩
    have hsum := hC.add _ (hC.nsmul_mem ha m) _ (hC.nsmul_mem hb n)
    have he : m • (n • y - a • x) + n • (m • -y - b • x) = (m * a + n * b) • (-x) := by
      simp only [smul_sub, smul_add, add_smul, mul_smul, smul_neg]
      rw [← mul_smul m n y, ← mul_smul n m y, mul_comm m n]; abel
    rw [he] at hsum
    by_cases hk : 0 < m * a + n * b
    · exact absurd (hC.iso _ _ hk hsum) hx
    · have h0 := Nat.eq_zero_of_not_pos hk
      have ha0 : a = 0 := by
        rcases mul_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right h0) with h | h
        · omega
        · exact h
      have hb0 : b = 0 := by
        rcases mul_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_left h0) with h | h
        · omega
        · exact h
      subst ha0; subst hb0
      simp only [zero_smul, sub_zero] at ha hb
      exact hC.anti _ (hC.iso _ _ hn ha) (hC.iso _ _ hm (by simpa [smul_neg] using hb))
  iso := by
    rintro y k hk ⟨n, hn, a, ha⟩
    exact ⟨n * k, Nat.mul_pos hn hk, a, by rwa [mul_smul]⟩

theorem subset_extendCone {C : Set (Fin r → ℤ)} (x : Fin r → ℤ) : C ⊆ extendCone C x :=
  fun w hw => ⟨1, one_pos, 0, by simpa using hw⟩

theorem mem_extendCone {C : Set (Fin r → ℤ)} (hC : IsSeparatingCone Q F C) (x : Fin r → ℤ) : x ∈ extendCone C x :=
  ⟨1, one_pos, 1, by simpa using hC.zero⟩

theorem mem_or_neg_mem_of_maximal {C : Set (Fin r → ℤ)} (hC : Maximal (fun D => IsSeparatingCone Q F D) C) :
    ∀ y, y ∈ C ∨ -y ∈ C := by
  intro y
  by_contra h
  push Not at h
  have hE := isSeparatingCone_extendCone hC.1 h.2
  exact h.1 (hC.2 hE (subset_extendCone y) (mem_extendCone hC.1 y))

theorem exists_total_isSeparatingCone_superset {C : Set (Fin r → ℤ)} (hC : IsSeparatingCone Q F C) :
    ∃ D, C ⊆ D ∧ IsSeparatingCone Q F D ∧ ∀ y, y ∈ D ∨ -y ∈ D := by
  suffices H : ∀ c ⊆ {D | IsSeparatingCone Q F D}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {D | IsSeparatingCone Q F D}, ∀ s ∈ c, s ⊆ ub by
    obtain ⟨D, hCD, hD⟩ := zorn_subset_nonempty {D | IsSeparatingCone Q F D} H C hC
    exact ⟨D, hCD, hD.1, mem_or_neg_mem_of_maximal hD⟩
  intro c hc hch hne
  refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
  obtain ⟨D0, hD0⟩ := hne
  refine ⟨⟨D0, hD0, (hc hD0).zero⟩, ?_, fun q hq => ⟨D0, hD0, (hc hD0).hQ q hq⟩,
    fun f hf => ⟨D0, hD0, (hc hD0).hF f hf⟩, ?_, ?_⟩
  · rintro x ⟨D1, h1, hx⟩ y ⟨D2, h2, hy⟩
    rcases hch.total h1 h2 with h | h
    · exact ⟨D2, h2, (hc h2).add _ (h hx) _ hy⟩
    · exact ⟨D1, h1, (hc h1).add _ hx _ (h hy)⟩
  · rintro x ⟨D1, h1, hx⟩ ⟨D2, h2, hy⟩
    rcases hch.total h1 h2 with h | h
    · exact (hc h2).anti _ (h hx) hy
    · exact (hc h1).anti _ hx (h hy)
  · rintro x n hn ⟨D1, h1, hx⟩
    exact ⟨D1, h1, (hc h1).iso _ _ hn hx⟩

theorem exists_total_isSeparatingCone (hF : IsFaceOfSaturated Q F) : ∃ C, IsSeparatingCone Q F C ∧ ∀ y, y ∈ C ∨ -y ∈ C := by
  obtain ⟨D, -, hD, ht⟩ := exists_total_isSeparatingCone_superset (isSeparatingCone_monoidSubFace hF)
  exact ⟨D, hD, ht⟩

theorem exists_total_isSeparatingCone_mem (hF : IsFaceOfSaturated Q F) {x : Fin r → ℤ} (hx : -x ∉ monoidSubFace Q F) :
    ∃ C, IsSeparatingCone Q F C ∧ (∀ y, y ∈ C ∨ -y ∈ C) ∧ x ∈ C := by
  obtain ⟨D, hsub, hD, ht⟩ := exists_total_isSeparatingCone_superset (isSeparatingCone_extendCone (isSeparatingCone_monoidSubFace hF) hx)
  exact ⟨D, hD, ht, hsub (mem_extendCone (isSeparatingCone_monoidSubFace hF) x)⟩

theorem exists_least_mem_of_total {C : Set (Fin r → ℤ)} (hC : IsSeparatingCone Q F C) (htot : ∀ y, y ∈ C ∨ -y ∈ C)
    (A : Finset (Fin r → ℤ)) (hA : A.Nonempty) : ∃ a0 ∈ A, ∀ q ∈ A, q - a0 ∈ C := by
  classical
  induction A using Finset.induction_on with
  | empty => simp at hA
  | insert b A hb ih =>
    rcases A.eq_empty_or_nonempty with h | h
    · subst h
      refine ⟨b, by simp, ?_⟩
      intro q hq
      have hqb : q = b := by simpa using hq
      rw [hqb, sub_self]; exact hC.zero
    · obtain ⟨a0, ha0, hmin⟩ := ih h
      rcases htot (b - a0) with hb' | hb'
      · refine ⟨a0, Finset.mem_insert_of_mem ha0, ?_⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hb'
        · exact hmin q hq
      · refine ⟨b, Finset.mem_insert_self _ _, ?_⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · rw [sub_self]; exact hC.zero
        · have := hC.add _ (hmin q hq) _ hb'
          convert this using 1; abel

theorem eq_and_eq_of_add_dvd_add_least {C : Set (Fin r → ℤ)} (hC : IsSeparatingCone Q F C) (hF : IsFaceOfSaturated Q F) {A B : Finset (Fin r → ℤ)}
    (hA : ∀ q ∈ A, ∀ q' ∈ A, q - q' ∈ faceGroup F → q = q') (hB : ∀ q ∈ B, ∀ q' ∈ B, q - q' ∈ faceGroup F → q = q')
    {a0 b0 : Fin r → ℤ} (ha0 : a0 ∈ A) (hb0 : b0 ∈ B) (hmA : ∀ q ∈ A, q - a0 ∈ C)
    (hmB : ∀ q ∈ B, q - b0 ∈ C) {q q' : Fin r → ℤ} (hq : q ∈ A) (hq' : q' ∈ B)
    (hdiv : ∃ b ∈ Q, ∃ f ∈ F, q + q' + b = a0 + b0 + f) : q = a0 ∧ q' = b0 := by
  obtain ⟨b, hb, f, hf, he⟩ := hdiv
  have hw : (q - a0) + (q' - b0) ∈ C := hC.add _ (hmA q hq) _ (hmB q' hq')
  have hnw : -((q - a0) + (q' - b0)) ∈ C := by
    have := hC.add _ (hC.hQ _ hb) _ (hC.hF _ hf)
    convert this using 1
    linear_combination (-1 : Fin r → ℤ) * he
  obtain ⟨f1, hf1, f2, hf2, hwe⟩ := hC.anti _ hw hnw
  have h1 : -(q - a0) ∈ C := by
    have := hC.add _ (hC.add _ (hmB q' hq') _ (hC.hQ _ (hF.sub _ hf2))) _ (hC.hF _ hf1)
    convert this using 1
    linear_combination (-1 : Fin r → ℤ) * hwe
  have h2 : -(q' - b0) ∈ C := by
    have := hC.add _ (hC.add _ (hmA q hq) _ (hC.hQ _ (hF.sub _ hf2))) _ (hC.hF _ hf1)
    convert this using 1
    linear_combination (-1 : Fin r → ℤ) * hwe
  exact ⟨hA q hq a0 ha0 (hC.anti _ (hmA q hq) h1), hB q' hq' b0 hb0 (hC.anti _ (hmB q' hq') h2)⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceSaturation
